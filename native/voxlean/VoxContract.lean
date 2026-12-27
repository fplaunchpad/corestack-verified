/-
Writes a Vox contract for a Lean function on natural numbers from its theorems.

  vox_contract f [r₁, ..., rₙ] fits h using t₁, ..., tₖ

`rᵢ` is the largest value of argument i that Vox may pass. `h` proves that the result
is below 2^62 for such arguments, so that it fits in an OCaml int. Every theorem becomes
a lemma in Vox. A statement can use variables, numbers, `f`, and ≤, <, = between them.
There is no arithmetic in it, because OCaml's wraps around and Lean's does not.
-/
import Lean
open Lean Meta Elab Command

namespace VoxContract

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Adds a theorem, and fails if the kernel rejects it. -/
def addChecked (name : Name) (levelParams : List Name) (type value : Expr) : CoreM Unit :=
  withOptions (Elab.async.set · false) do
    addDecl (.thmDecl { name, levelParams, type, value })

def checkAxioms (n : Name) : CommandElabM Unit := do
  for a in ← liftCoreM (collectAxioms n) do
    unless allowed.contains a do throwError "{n} depends on the axiom {a}"

/-- Lean compiles a recursive function `g` from `g._unsafe_rec`, which calls itself. The
kernel checks that `g` satisfies the equation of that code. -/
def checkRecursion (g rec : Name) : MetaM Unit := do
  let env ← getEnv
  let some (.defnInfo c) := env.find? rec | throwError "{rec} is not a definition"
  let some (.defnInfo d) := env.find? g | throwError "{g} is opaque or partial"
  unless c.levelParams == d.levelParams do throwError "{rec} is not the code of {g}"
  let some eqn ← getUnfoldEqnFor? g (nonRec := true) | throwError "{g} has no equation"
  let code := c.value.replace fun
    | .const n us => (Compiler.isUnsafeRecName? n).map (mkConst · us)
    | _ => none
  let e ← getConstInfo eqn
  unless e.levelParams == d.levelParams do throwError "{rec} is not the code of {g}"
  let us := d.levelParams.map mkLevelParam
  let type ← forallTelescope e.type fun xs _ => do
    let l := mkAppN (mkConst g us) xs
    mkForallFVars xs (← mkEq l (code.beta xs))
  try addChecked (`voxContract.code ++ g) d.levelParams type (mkConst eqn us)
  catch _ => throwError "{rec} is not the code of {g}"

/-- For an inductive type `T`, Lean compiles `T.ctorIdx` to code that reads the tag of the
value. True if `n` and `impl` are these two. The kernel checks the index of every constructor. -/
def isCtorIndex (n impl : Name) : MetaM Bool := do
  let env ← getEnv
  let .str T "ctorIdx" := n | return false
  let some (.inductInfo t) := env.find? T | return false
  let some (.defnInfo c) := env.find? impl | return false
  unless impl == .str n "_impl" && t.numCtors > 1 && !Compiler.LCNF.isRuntimeBuiltinType T do return false
  let tag ← forallTelescope c.type fun xs _ => do
    let some x := xs.back? | return false
    let ty ← inferType x
    unless ty.isAppOf T do return false
    return c.value == (← mkLambdaFVars xs (mkApp2 (mkConst ``getObjTagNat [← getLevel ty]) ty x))
  unless tag do return false
  for k in t.ctors do
    let some (.ctorInfo k) := env.find? k | return false
    let us := k.levelParams.map mkLevelParam
    let type ← forallTelescope k.type fun xs ty => do
      let index := mkAppN (mkConst n us) (ty.getAppArgs.push (mkAppN (mkConst k.name us) xs))
      mkForallFVars xs (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) index (mkRawNatLit k.cidx))
    let value ← forallTelescope k.type fun xs _ => do
      mkLambdaFVars xs (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit k.cidx))
    try addChecked (`voxContract.index ++ k.name) k.levelParams type value catch _ => return false
  return true

/-- Refuses every declaration outside Lean's own library with which compiled code can
differ from the definition that theorems are about. All of them are looked at, also
those that `f` does not mention, because `csimp` and `export` change the code of other
functions. A `local` csimp theorem cannot be seen from here, but it does no harm if it is
true, so every theorem has to be proved.
Returns the names that have to be checked again: all theorems, and those about the code of
recursive functions. -/
def checkCode : CommandElabM (Array Name) := do
  let mut codes := #[]
  let env ← getEnv
  let ours (n : Name) := match env.getModuleIdxFor? n with
    | some i => !([`Init, `Std, `Lean, `VoxContract].contains env.header.moduleNames[i.toNat]!.getRoot)
    | none => true
  for (_, e) in (Compiler.CSimp.ext.getState env).map.toList do
    if ours e.thmName then throwError "{e.thmName} replaces compiled code (csimp)"
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if [`Init, `Std, `Lean, `VoxContract].contains mod.getRoot then continue
    for n in data.constNames do
      let some c := env.find? n | throwError "no {n}"
      if let some impl := Compiler.getImplementedBy? env n then
        unless ← liftTermElabM (isCtorIndex n impl) do
          throwError "the compiled code of {n} is not its definition"
      if isExtern env n then throwError "the compiled code of {n} is not its definition"
      if (getExportNameFor? env n).isSome then
        throwError "{n} can replace a function of the run-time system (export)"
      if (Elab.PartialFixpoint.eqnInfoExt.find? env n).isSome then
        throwError "{n} may not end (partial_fixpoint)"
      if hasInitAttr env n || isIOUnitInitFn env n then
        throwError "{n} is set when the program starts"
      if let some g := Compiler.isUnsafeRecName? n then
        liftTermElabM (checkRecursion g n)
        checkAxioms (`voxContract.code ++ g)
        codes := codes.push (`voxContract.code ++ g)
        continue
      if let .str g@(.str ..) "_impl" := n then
        -- `isCtorIndex` checks this pair when the loop is at `g`.
        if g.getString! == "ctorIdx" && Compiler.getImplementedBy? env g == some n then continue
      if c.isUnsafe || c.isPartial then
        throwError "{n} is unsafe or partial"
      match c with
      | .opaqueInfo _ => throwError "{n} is opaque or partial"
      | .axiomInfo _ => throwError "{n} is an axiom"
      | .thmInfo _ =>
        checkAxioms n
        unless (toString n).toName == n && !(toString n).any Char.isWhitespace do
          throwError "{n}: this name cannot be checked again"
        codes := codes.push n
      | _ => pure ()
  return codes

def ident (n : Name) : MetaM String := do
  let .str .anonymous s := n | throwError "{n}: only names without a dot"
  unless s.front.isLower && s.all (fun c => c.isLower || c.isDigit || c == '_') do
    throwError "{n}: only small letters, digits and _"
  if s ∈ ["and","as","assert","begin","class","constraint","do","done","downto","else","end","exception","external","false","for","fun","function","functor","if","in","include","inherit","initializer","lazy","let","match","method","module","mutable","new","nonrec","object","of","open","or","private","rec","sig","struct","then","to","true","try","type","val","virtual","when","while","with","mod","land","lor","lxor","lsl","lsr","asr"] then
    throwError "{n} has a meaning in OCaml"
  if s == "u" || "trust_".isPrefixOf s || "raw_".isPrefixOf s || (s.front == 'x' && (s.drop 1).all Char.isDigit) then
    throwError "{n} is a name that the contract uses"
  return s

inductive Term where
  | var (i : Nat)
  | num (n : Nat)
  /-- The function, applied to variables. -/
  | app (args : Array Nat)
  deriving Inhabited

inductive Rel where | le | lt | eq
  deriving Inhabited

structure Statement where
  lhs : Term
  rel : Rel
  rhs : Term
  deriving Inhabited

/-- What the statement means in Lean. -/
def Term.toExpr (f : Name) (xs : Array Expr) : Term → Expr
  | .var i => xs[i]!
  | .num n => mkRawNatLit n
  | .app is => mkAppN (mkConst f) (is.map (xs[·]!))

def Statement.toExpr (f : Name) (xs : Array Expr) (s : Statement) : Expr :=
  let l := s.lhs.toExpr f xs; let r := s.rhs.toExpr f xs
  match s.rel with
  | .le => mkApp2 (mkConst ``Nat.le) l r
  | .lt => mkApp2 (mkConst ``Nat.lt) l r
  | .eq => mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) l r

/-- What the statement is in Vox. -/
def Term.toVox (f : String) : Term → String
  | .var i => s!"x{i}"
  | .num n => toString n
  | .app is => s!"({f} {" ".intercalate (is.toList.map (s!"x{·}"))})"

def Statement.toVox (f : String) (s : Statement) : String :=
  s!"{s.lhs.toVox f} {match s.rel with | .le => "<=" | .lt => "<" | .eq => "="} {s.rhs.toVox f}"

def readTerm (f : Name) (arity : Nat) (xs : Array Expr) (e : Expr) : MetaM Term := do
  let e := e.consumeMData
  if let some i := xs.findIdx? (· == e) then return .var i
  if let some n := e.nat? then
    unless n < 2^62 do throwError "{n} does not fit in an OCaml int"
    return .num n
  if e.getAppFn.isConstOf f && e.getAppNumArgs == arity then
    return .app (← e.getAppArgs.mapM fun a => do
      let some i := xs.findIdx? (· == a.consumeMData) | throwError "argument {a} of {f} is not a variable"
      return i)
  throwError "no translation for {e}"

def readStatement (f : Name) (arity : Nat) (xs : Array Expr) (e : Expr) : MetaM Statement := do
  let t := readTerm f arity xs
  match_expr e.consumeMData with
  | LE.le _ _ a b => return ⟨← t a, .le, ← t b⟩
  | LT.lt _ _ a b => return ⟨← t a, .lt, ← t b⟩
  | Eq _ a b => return ⟨← t a, .eq, ← t b⟩
  | _ => throwError "no translation for {e}"

/-- For each variable, the argument of `f` that it is. If it is several, their ranges are equal. -/
def positions (f : Name) (rs : Array Nat) (n : Name) (vars : Nat) (ss : Array Statement) : MetaM (Array Nat) := do
  let mut pos : Array (Option Nat) := Array.replicate vars none
  for s in ss do
    for t in [s.lhs, s.rhs] do
      if let .app is := t then
        for (i, j) in is.zipIdx do
          if let some j' := pos[i]! then
            unless rs[j]! = rs[j']! do throwError "{n}: variable {i} has two ranges"
          else pos := pos.set! i (some j)
  (Array.range vars).mapM fun i => do
    let some j := pos[i]! | throwError "{n}: variable {i} is not an argument of {f}, so it has no range"
    return j

/-- The lemma for Vox. The statement that is written is also built in Lean, and the
kernel checks that the theorem proves it. Only the kernel's answer is relied on, not
the reading of the theorem. -/
def lemma (f : Name) (rs : Array Nat) (n : Name) : MetaM (String × String) := do
  let some (.thmInfo c) := (← getEnv).find? n | throwError "{n} is not a theorem"
  unless c.levelParams.isEmpty do throwError "{n} has universe parameters"
  forallTelescope c.type fun bs goal => do
    let mut xs := #[]; let mut hyps := #[]
    for b in bs do
      let ty ← inferType b
      if ty.isConstOf ``Nat then xs := xs.push b
      else if ← isProp ty then hyps := hyps.push b
      else throwError "{n}: no translation for an argument of type {ty}"
    if xs.isEmpty then throwError "{n} has no variables"
    let hs ← hyps.mapM fun h => do readStatement f rs.size xs (← inferType h)
    let goal ← readStatement f rs.size xs goal
    let pos ← positions f rs n xs.size (hs.push goal)
    let decls := (Array.range hs.size).map fun i =>
      (Name.mkSimple s!"h{i}", BinderInfo.default, fun (_ : Array Expr) => pure (hs[i]!.toExpr f xs))
    let (type, value) ← withLocalDecls decls fun ys => do
      let args := bs.map fun b => match hyps.findIdx? (· == b) with | some i => ys[i]! | none => b
      return (← mkForallFVars (xs ++ ys) (goal.toExpr f xs),
              ← mkLambdaFVars (xs ++ ys) (mkAppN (mkConst n) args))
    let stated := `voxContract ++ n
    try addChecked stated [] type value
    catch e => throwError "{n} does not prove the statement for Vox: {e.toMessageData}"
    let g ← ident f
    let name ← ident n
    let mut args := #[]
    for i in [0:xs.size] do
      let ty := if i + 1 = xs.size && !hs.isEmpty
        then s!"\{x{i} : {g}_{pos[i]!} | {" && ".intercalate (hs.toList.map (·.toVox g))}}" else s!"{g}_{pos[i]!}"
      args := args.push s!"(x{i} : {ty})"
    let type := s!"{" -> ".intercalate args.toList} -> \{u : unit | {goal.toVox g}}"
    let units := " -> ".intercalate (List.replicate xs.size "int" ++ ["unit"])
    let blanks := " ".intercalate (List.replicate xs.size "_")
    return (s!"external trust_{name} : ({units}) ->\n  ({type}) @ total @@ total = \"%identity\"\nlet ({name} @ total) = trust_{name} (fun {blanks} -> ())\n",
            s!"val {name} : {type} @@ total\n")

syntax "vox_contract " ident " [" num,* "] " &"fits " term " using " ident,* : command

elab_rules : command
  | `(vox_contract $f [$rs,*] fits $h using $ts,*) => do
    let f ← liftCoreM (realizeGlobalConstNoOverload f)
    let rs := rs.getElems.map (·.getNat)
    let ts ← ts.getElems.mapM fun t => liftCoreM (realizeGlobalConstNoOverload t)
    for r in rs do unless r < 2^62 do throwError "{r} does not fit in an OCaml int"
    let codes ← checkCode
    let some mod := (← getEnv).getModuleIdxFor? f | throwError "{f} is not imported"
    let .str .anonymous mod := (← getEnv).header.moduleNames[mod.toNat]! | throwError "only a module without a dot"
    -- The proof that results fit is checked by the kernel.
    let fits := `voxContract.fits ++ f
    liftTermElabM do
      let some (.defnInfo c) := (← getEnv).find? f | throwError "{f} is not a definition"
      let nat := mkConst ``Nat
      unless c.levelParams.isEmpty && c.type == rs.foldr (fun _ t => .forallE `x nat t .default) nat do
        throwError "{f} does not take {rs.size} natural numbers to a natural number"
      let decls := (Array.range rs.size).map fun i => ((.mkSimple s!"x{i}", fun _ => pure nat) : Name × (Array Expr → TermElabM Expr))
      let type ← withLocalDeclsD decls fun xs => do
        let mut t ← mkLt (mkAppN (mkConst f) xs) (mkNatLit (2^62))
        for (x, r) in (xs.zip rs).reverse do t := mkForall `h .default (← mkLe x (mkNatLit r)) t
        mkForallFVars xs t
      let v ← Term.elabTermEnsuringType h type
      Term.synthesizeSyntheticMVarsNoPostponing
      let v ← instantiateMVars v
      addChecked fits [] type v
    checkAxioms fits
    let (ml, mli) ← liftTermElabM do
      let name ← ident f
      let n := rs.size
      let vars := (List.range n).map (s!"x{·}")
      let types := String.join ((List.range n).map fun i => s!"type {name}_{i} = \{x : int | 0 <= x && x <= {rs[i]!}}\n")
      let type := " -> ".intercalate ((List.range n).map fun i => s!"(x{i} : {name}_{i})") ++ " -> {r : int | 0 <= r}"
      let ints := " -> ".intercalate (List.replicate (n+1) "int")
      let call := " ".intercalate (vars.map (s!"(Lean_types.Nat.of_int {·})"))
      let lemmas ← ts.mapM fun t => lemma f rs t
      let ml := s!"{types}let raw_{name} {" ".intercalate vars} = Lean_types.Nat.to_int ({mod}.{name} {call})\nexternal trust_{name} : ({ints}) ->\n  ({type}) @ total @@ total = \"%identity\"\nlet ({name} @ total) = trust_{name} raw_{name}\n"
      return (ml ++ String.join (lemmas.toList.map (·.1)),
              s!"{types}val {name} : {type} @@ total\n" ++ String.join (lemmas.toList.map (·.2)))
    for t in ts do checkAxioms (`voxContract ++ t)
    let write (file text : String) : IO Unit := do
      let h ← IO.FS.Handle.mk file .append
      h.putStr text
    write "contract.ml" s!"(* Written by VoxContract.lean from the module {mod}. Do not edit. *)\n[@@@ocaml.warning \"-228\"]\n{ml}"
    -- The casts are not in the interface, so that no other code can use them.
    write "contract.mli" s!"(* Written by VoxContract.lean from the module {mod}. Do not edit. *)\n{mli}"
    -- For the second check of the proofs.
    write "statements.txt" (String.join ((ts.toList.map fun t => s!"{`voxContract ++ t}\n") ++ (codes.push fits).toList.map (s!"{·}\n")))

end VoxContract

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

def checkAxioms (n : Name) : CommandElabM Unit := do
  for a in ← liftCoreM (collectAxioms n) do
    unless allowed.contains a do throwError "{n} depends on the axiom {a}"

/-- The compiled code has to be the definition that the theorems are about. -/
partial def checkCode (seen : IO.Ref NameSet) (n : Name) : CommandElabM Unit := do
  if (← seen.get).contains n then return
  seen.modify (·.insert n)
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | throwError "{n} is not in an imported module"
  if (env.header.moduleNames[i.toNat]!.getRoot) ∈ [`Init, `Std, `Lean] then return
  let some c := env.find? n | throwError "no {n}"
  if (Compiler.getImplementedBy? env n).isSome || isExtern env n || c.isUnsafe || c.isPartial then
    throwError "the compiled code of {n} is not its definition"
  if let some v := c.value? then
    for d in v.getUsedConstants do checkCode seen d

def ident (n : Name) : MetaM String := do
  let .str .anonymous s := n | throwError "{n}: only names without a dot"
  unless s.front.isLower && s.all (fun c => c.isLower || c.isDigit || c == '_') do
    throwError "{n}: only small letters, digits and _"
  if s ∈ ["and","as","assert","begin","class","constraint","do","done","downto","else","end","exception","external","false","for","fun","function","functor","if","in","include","inherit","initializer","lazy","let","match","method","module","mutable","new","nonrec","object","of","open","or","private","rec","sig","struct","then","to","true","try","type","val","virtual","when","while","with","mod","land","lor","lxor","lsl","lsr","asr","raw","trust"] then
    throwError "{n} has a meaning in OCaml"
  return s

/-- A term, and the range of each variable that it passes to `f`. -/
partial def term (f : Name) (rs : Array Nat) (xs : Array Expr) (lim : IO.Ref (Array (Option Nat)))
    (e : Expr) : MetaM String := do
  let e := e.consumeMData
  if let some i := xs.findIdx? (· == e) then return s!"x{i}"
  if let some n := e.nat? then
    unless n < 2^62 do throwError "{n} does not fit in an OCaml int"
    return toString n
  if e.getAppFn.isConstOf f && e.getAppNumArgs == rs.size then
    let as ← (e.getAppArgs.zip rs).mapM fun (a, r) => do
      let some i := xs.findIdx? (· == a.consumeMData) | throwError "argument {a} of {f} is not a variable"
      if let some r' := (← lim.get)[i]! then
        unless r = r' do throwError "{a} has two ranges"
      lim.modify (·.set! i (some r))
      return s!"x{i}"
    return s!"({← ident f} {" ".intercalate as.toList})"
  throwError "no translation for {e}"

def prop (f : Name) (rs : Array Nat) (xs : Array Expr) (lim : IO.Ref (Array (Option Nat)))
    (e : Expr) : MetaM String := do
  let t := term f rs xs lim
  let rel (op : String) (ty a b : Expr) := do
    unless ← isDefEq ty (mkConst ``Nat) do throwError "{e} is not about natural numbers"
    return s!"{← t a} {op} {← t b}"
  match_expr e.consumeMData with
  | LE.le ty i a b => unless ← isDefEq i (mkConst ``instLENat) do throwError "unknown ≤"
                      rel "<=" ty a b
  | LT.lt ty i a b => unless ← isDefEq i (mkConst ``instLTNat) do throwError "unknown <"
                      rel "<" ty a b
  | Eq ty a b => rel "=" ty a b
  | _ => throwError "no translation for {e}"

def lemma (f : Name) (rs : Array Nat) (n : Name) : MetaM String := do
  let some (.thmInfo c) := (← getEnv).find? n | throwError "{n} is not a theorem"
  forallTelescope c.type fun bs goal => do
    let mut xs := #[]; let mut hs := #[]
    for b in bs do
      let ty ← inferType b
      if ty.isConstOf ``Nat then xs := xs.push b
      else if ← isProp ty then hs := hs.push ty
      else throwError "{n}: no translation for an argument of type {ty}"
    if xs.isEmpty then throwError "{n} has no variables"
    let lim ← IO.mkRef (Array.replicate xs.size none)
    let conds' ← hs.mapM (prop f rs xs lim)
    let goal ← prop f rs xs lim goal
    let mut args := #[]
    for i in [0:xs.size] do
      let some r := (← lim.get)[i]! | throwError "{n}: variable {i} is not an argument of {f}, so it has no range"
      let ty := if i + 1 = xs.size && !conds'.isEmpty
        then s!"\{x{i} : upto_{r} | {" && ".intercalate conds'.toList}}" else s!"upto_{r}"
      args := args.push s!"(x{i} : {ty})"
    let name ← ident n
    let units := " -> ".intercalate (List.replicate xs.size "int" ++ ["unit"])
    let blanks := " ".intercalate (List.replicate xs.size "_")
    return s!"external trust_{name} : ({units}) ->\n  ({" -> ".intercalate args.toList} -> \{u : unit | {goal}}) @ total @@ total = \"%identity\"\nlet ({name} @ total) = trust_{name} (fun {blanks} -> ())\n"

syntax "vox_contract " ident " [" num,* "] " &"fits " term " using " ident,* : command

elab_rules : command
  | `(vox_contract $f [$rs,*] fits $h using $ts,*) => do
    let f ← liftCoreM (realizeGlobalConstNoOverload f)
    let rs := rs.getElems.map (·.getNat)
    let ts ← ts.getElems.mapM fun t => liftCoreM (realizeGlobalConstNoOverload t)
    for r in rs do unless r < 2^62 do throwError "{r} does not fit in an OCaml int"
    checkCode (← IO.mkRef {}) f
    let some mod := (← getEnv).getModuleIdxFor? f | throwError "{f} is not imported"
    let .str .anonymous mod := (← getEnv).header.moduleNames[mod.toNat]! | throwError "only a module without a dot"
    -- The proof that results fit is checked by the kernel.
    let fits := `voxContractFits ++ f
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
      addDecl (.thmDecl { name := fits, levelParams := [], type, value := v })
    checkAxioms fits
    for t in ts do checkAxioms t
    let out ← liftTermElabM do
      let name ← ident f
      let n := rs.size
      let vars := (List.range n).map (s!"x{·}")
      let args := (List.range n).map fun i => s!"(x{i} : upto_{rs[i]!})"
      let ints := " -> ".intercalate (List.replicate (n+1) "int")
      let call := " ".intercalate (vars.map (s!"(Lean_types.Nat.of_int {·})"))
      let types := String.join (rs.toList.eraseDups.map fun r => s!"type upto_{r} = \{x : int | 0 <= x && x <= {r}}\n")
      let head := s!"(* Written by VoxContract.lean from the module {mod}. Do not edit. *)\n{types}let raw {" ".intercalate vars} = Lean_types.Nat.to_int ({mod}.{name} {call})\nexternal trust : ({ints}) ->\n  ({" -> ".intercalate args} -> \{r : int | 0 <= r}) @ total @@ total = \"%identity\"\nlet ({name} @ total) = trust raw\n"
      return head ++ String.join (← ts.mapM fun t => lemma f rs t).toList
    IO.println out

end VoxContract

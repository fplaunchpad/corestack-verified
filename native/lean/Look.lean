import Lean
/-! Looks at the compiled files of a proof from outside: lean --run Look.lean MODULE ... : MODULE ... : THEOREM ...
First all our modules, then those of them that a translator has written, then the theorems that are asked for. look.py calls it.
None of our files is imported, so what they do to the language has no effect here. Their constants are read as data and given to the kernel of Lean
again, on top of the modules of Mathlib that they import. For each theorem a line says whether it is one and which axioms stand behind it, and the end is
1 when something else is found. Then comes what the theorems say, as Lean has read it: their types, and each constant of ours that these rest on, step by
step, with its value, and the names of all others that a translator has written, without those that Lean makes from another name of ours. It comes once for
a reader, with each name in full, and once with nothing left out and with the values of all others, of which only a checksum is of use. Only constants are
here, so no sign, no short name and no rule for printing that a file makes can change this text, and 1 < x is printed as the function that it stands for. -/
open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms behind a constant. A name that is not known counts as one. -/
partial def behind (env : Kernel.Environment) (n : Name) (s : NameSet × List Name) : NameSet × List Name :=
  if s.1.contains n then s else
  let s := (s.1.insert n, s.2)
  match env.find? n with
  | none => (s.1, n :: s.2)
  | some (.axiomInfo _) => (s.1, n :: s.2)
  | some c => c.getUsedConstantsAsSet.foldl (fun s n => behind env n s) s

/-- The value of a constant that counts for what it means. A proof does not. -/
def meant (c : ConstantInfo) : Option Expr := if c.isTheorem then none else c.value? (allowOpaque := true)

/-- The constants of ours that `n` rests on, and `n`. A type comes with all its constructors. -/
partial def under (ours : Std.HashMap Name ConstantInfo) (s : NameSet) (n : Name) : NameSet :=
  if s.contains n then s else
  match ours[n]? with
  | none => s
  | some c =>
    let more := match c with
      | .inductInfo i => i.ctors ++ i.all | .ctorInfo i => [i.induct] | .recInfo i => i.all | _ => []
    let used := c.type.getUsedConstants ++ ((meant c).map (·.getUsedConstants)).getD #[] ++ more.toArray
    used.foldl (under ours) (s.insert n)

/-- Whether a name goes on from that of another constant of ours, as those do that Lean makes for each definition and type. -/
partial def made (ours : Std.HashMap Name ConstantInfo) (n : Name) : Bool := !n.isAnonymous && (ours.contains n.getPrefix || made ours n.getPrefix)

/-- An expression as text. -/
def told (env : Environment) (all : Bool) (e : Expr) : IO String := do
  let o : Options := (({} : Options).setBool `pp.fullNames true).setBool `pp.all all
  let o := ((o.setBool `pp.funBinderTypes true).setBool `pp.piBinderTypes true).setBool `pp.deepTerms true
  let o := ((o.setBool `pp.fieldNotation false).setBool `pp.structureInstances false).setBool `pp.numericTypes true
  let o := (o.set `format.width (160 : Nat)).set `pp.maxSteps (10000000 : Nat)
  let (f, _) ← (PrettyPrinter.ppExpr e).run'.toIO { fileName := "", fileMap := default, options := o, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
  return (f.pretty 160).replace "\n" "\n  "

/-- What a constant is. -/
def sort : ConstantInfo → String
  | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quotient"
  | .inductInfo _ => "type" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- A constant as text. -/
def line (env : Environment) (all : Bool) (c : ConstantInfo) : IO String := do
  let levels := if c.levelParams.isEmpty then "" else s!" {c.levelParams}"
  let value ← match meant c with | some v => pure s!" :=\n  {← told env all v}" | none => pure ""
  return s!"{sort c} {c.name}{levels} : {← told env all c.type}{value}"

def main (words : List String) : IO UInt32 := do
  let [ours, written, asked] := (words.splitOn ":").map (·.map String.toName) | throw <| .userError "three lists of names"
  initSearchPath (← getBuildDir)
  let mut outside : Array Import := #[]
  let mut found : Std.HashMap Name ConstantInfo := {}
  let mut others : Array Name := #[]
  for m in ours do
    let (data, _) ← readModuleData (← findOLean m)
    for i in data.imports do
      if !ours.contains i.module && !outside.any (·.module == i.module) then outside := outside.push i
    for c in data.constants do
      if found.contains c.name then throw <| .userError s!"{c.name} is defined twice"
      found := found.insert c.name c
      if written.contains m then others := others.push c.name
  let first ← importModules outside {} (trustLevel := 0)
  for (n, _) in found.toList do
    if first.contains n then throw <| .userError s!"{n} is a name of Mathlib"
  let whole ← first.replay found
  let env := whole.toKernelEnv
  let mut good := true
  for n in asked do
    let axioms := (behind env n ({}, [])).2
    let right := match env.find? n with | some (.thmInfo _) => found.contains n | _ => false
    if right && axioms.all allowed.contains then IO.println s!"proved: {n} by {axioms}"
    else good := false; IO.println s!"NOT PROVED: {n} by {axioms}"
  let rests := asked.foldl (under found) {}
  let sorted (l : Array Name) := l.qsort (fun a b => a.toString < b.toString)
  others := sorted (others.filter (!rests.contains ·))
  for all in [false, true] do
    IO.println (if all then "with nothing left out:" else "for a reader:")
    let names := asked.toArray ++ sorted (rests.toArray.filter (!asked.contains ·)) ++ (if all then others else #[])
    for n in names do if let some c := found[n]? then IO.println (← line whole all c)
    if !all then IO.println s!"written by the translator, and in no statement: {(others.filter (!made found ·)).toList}"
  return if good then 0 else 1

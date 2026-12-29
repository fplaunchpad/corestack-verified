import Lean
/-! Looks at the compiled files of a proof from outside: lean --run Look.lean MODULE ... with our modules in their order, among them Asked, which has the
statements, and Results, which has the theorems. No file of the proof is imported here, so what those files do to the language has no effect on this
program. It reads their constants as data, gives each one to the kernel of Lean again, on top of the modules of Mathlib that they import, and then asks
for each statement `Asked.x`: is `Results.x` a theorem whose type is `Asked.x` itself, and which axioms stand behind it? Prints a line for each, and
ends with 1 when something else is found. -/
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

def main (ours : List String) : IO UInt32 := do
  initSearchPath (← getBuildDir)
  let ours := ours.map String.toName
  let mut outside : Array Import := #[]
  let mut found : Std.HashMap Name ConstantInfo := {}
  let mut asked : Array Name := #[]
  for m in ours do
    let (data, _) ← readModuleData (← findOLean m)
    for i in data.imports do
      if !ours.contains i.module && !outside.any (·.module == i.module) then outside := outside.push i
    for c in data.constants do
      if found.contains c.name then throw <| .userError s!"{c.name} is defined twice"
      found := found.insert c.name c
      if m == `Asked && c.type == .sort .zero then asked := asked.push c.name
  let first ← importModules outside {} (trustLevel := 0)
  for (n, _) in found.toList do
    if first.contains n then throw <| .userError s!"{n} is a name of Mathlib"
  let env := (← first.replay found).toKernelEnv
  let mut good := true
  for n in asked do
    let r := n.replacePrefix `Asked `Results
    let axioms := (behind env r ({}, [])).2
    let right := match env.find? n, env.find? r with
      | some (.defnInfo _), some (.thmInfo t) => t.levelParams.isEmpty && t.type == .const n []
      | _, _ => false
    if right && axioms.all allowed.contains then IO.println s!"proved: {n} by {axioms}"
    else good := false; IO.println s!"NOT PROVED: {n} by {axioms}"
  return if good then 0 else 1

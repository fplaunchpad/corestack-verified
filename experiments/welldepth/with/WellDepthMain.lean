import WellDepth
open WellDepth

/-- One line of output for each line that is not blank. A line that cannot be
    read gives `-`, a message on standard error, and exit code 1. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: welldepth FILE"; return 2
  let mut code := 0
  let mut n := 0
  for line in ← IO.FS.lines path do
    n := n + 1
    if line.all Char.isWhitespace then continue
    match parseWatershed line with
    | some w => IO.println (showReading (change w))
    | none =>
      IO.eprintln s!"{path}:{n}: cannot read this line"
      IO.println "-"
      code := 1
  return code

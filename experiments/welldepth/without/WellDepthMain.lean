import WellDepth

open WellDepth

/-- Prints one line for each line that is not blank. Warnings go to standard error. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: welldepth FILE")
  let out ← IO.getStdout
  let mut number := 0
  for line in (← IO.FS.readFile path).splitOn "\n" do
    number := number + 1
    if (fields line).isEmpty then continue
    match parseWatershed line with
    | none =>
      IO.eprintln s!"line {number}: cannot be read"
      out.putStrLn "-"
    | some w =>
      if let some msg := warning? w then IO.eprintln s!"line {number}: {msg}"
      out.putStrLn (showAnswer (wellDepth w))

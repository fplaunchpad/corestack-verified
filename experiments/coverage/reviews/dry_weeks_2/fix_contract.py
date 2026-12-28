"""The contract of build.sh with every name in full and nothing opened: fix_contract.py TREE"""
import sys,pathlib
f=pathlib.Path(sys.argv[1])/'native/dry_weeks/build.sh'; t=f.read_text(); a=t.index("open Question_spec\nopen Text_spec\nmodule View"); b=t.index("END\nvoxc=")
f.write_text(t[:a]+'''let rec (given @ total) (s : string) (p : {p : Program.place | Program.is_place (Vox_string_view.contents s) p.Program.from} @ unique) :
    {r : Question_spec.text list | r === Text_spec.answers (Text_spec.lines_from (Vox_string_view.contents s) p.Program.from)} =
  match Program.next s p with Program.Done -> [] | Program.Line (t, later) -> let more = given s later in t :: more
[@@decreases Stdlib.( - ) (Vox_string_view.length s) p.Program.from]
let (contract @ total) (s : string) :
    {r : Question_spec.text list | let b = Vox_string_view.contents s in let l = Text_spec.lines_from b 0 in r === Text_spec.output b && Text_laws.cut_into b l && Whole_laws.all_right l r} =
  let r = given s (Program.first s) in
  ghost_ (let e = Whole_laws.everything s in let b = Vox_string_view.contents s in Whole_laws.all_says_def b (Text_spec.lines_from b 0) e; Text_spec.output_def b); r
let (no_other @ total) (l : Question_spec.text list) (x : {x : Question_spec.text list | Whole_laws.all_right l x}) (y : {y : Question_spec.text list | Whole_laws.all_right l y}) : {u : unit | x === y} = Same_laws.only_one l x y
'''+t[b:])

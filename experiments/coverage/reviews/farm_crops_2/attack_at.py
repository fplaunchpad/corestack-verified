"""Attack 1: `at` of text_spec.ml is in no equation of the contract. Here the last character of the input, when it is a 7, counts as a line feed.
attack_at.py COPY changes the files of COPY/native/farm_crops."""
import pathlib, sys
d = pathlib.Path(sys.argv[1]) / 'native/farm_crops'
def e(f, *pairs):
    p = d / f; t = p.read_text()
    for a, b in pairs: assert a in t, (f, a[:50]); t = t.replace(a, b)
    p.write_text(t)
e('text_spec.ml', ('let[@def] at (b : characters) (i : int) = match Vox_iarray.at b i with Some c -> Maps_spec.code_of c | None -> -1',
 '''let[@def] at (b : characters) (i : int) = match Vox_iarray.at b i with Some c -> let v = Maps_spec.code_of c in if v = 55 && i = Iarray.length b - 1 then 10 else v | None -> -1
(* The end of the text is not reached by a line that ends in front of its last character. *)
let[@def] whole (b : characters) (stop : int) : bool = stop <> Iarray.length b || stop = 0 || (match Vox_iarray.at b (stop - 1) with Some c -> Maps_spec.code_of c <> 55 | None -> true)'''))
e('text_laws.ml', ('let rec (bytes_are @ total) (b : characters) (i : int) (stop : int) :', 'let rec (bytes_are @ total) (b : characters) (i : int) (stop : {e : int | e <= Iarray.length b && whole b e}) :'),
 ('  chars_def b i stop; bytes_def b i stop; at_def b i;', '  chars_def b i stop; bytes_def b i stop; at_def b i; whole_def b stop;'),
 ('stop_of_def b; lines_told b 0; bytes_are b 0 (stop_of b)', 'stop_of_def b; at_def b (Iarray.length b - 1); whole_def b (stop_of b); lines_told b 0; bytes_are b 0 (stop_of b)'))
e('scan.ml', ('(stop : {e : int | i <= e && e <= Iarray.length (View.contents s)}', '(stop : {e : int | i <= e && e <= Iarray.length (View.contents s) && whole (View.contents s) e}'),
 ('ghost_ (at_def b p;', 'ghost_ (at_def b p; whole_def b stop;'))
e('program.ml', ('  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 then', '  if i < View.length s && Maps_spec.code_of (View.get s i) <> 10 && not (i = View.length s - 1 && Maps_spec.code_of (View.get s i) = 55) then'),
 ('      let e = end_of s i in\n', '      let e = end_of s i in\n      ghost_ (Text_spec.whole_def b e; at_def b (e - 1); if e = View.length s then Text_laws.no_feed_at b i (e - 1) else ());\n'))

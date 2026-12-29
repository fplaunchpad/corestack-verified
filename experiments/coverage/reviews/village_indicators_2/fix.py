"""fix.py COPY   two repairs of build.sh in COPY/native/village_indicators: run.ml has a checksum, and accepted questions of section 4 are shown for S = 0 too."""
import sys, pathlib, hashlib
d = pathlib.Path(sys.argv[1]) / 'native/village_indicators'; f = d / 'build.sh'; t = f.read_text()
def put(old, new):
    global t
    assert t.count(old) == 1, old; t = t.replace(old, new)
# 1. The runner is not proved, and a fault that needs a large file or a certain name is found by no test.
here = pathlib.Path(__file__).parent / 'base/native/village_indicators/run.ml'; s = hashlib.sha256(here.read_bytes()).hexdigest()
put("# trusted.py does not look at the array library of Vox", f'''# The runner is not proved, and its tests show no fault that needs a larger file or another name than theirs. So its text is fixed: whoever changes it reads it again.
runner=$(shasum -a 256 village_indicators/run.ml); [ "${{runner%% *}}" = {s} ] || {{ echo "run.ml has changed: $runner"; exit 1; }}
# trusted.py does not look at the array library of Vox''')
# 2. S = 0: no sector is allowed, so each line has M there.
put("let[@def] words_5 (gaps : t)", '''let[@def] none_line (u : unit) : line = { key = 1Z; fields = [ Num 1Z; Blank ]; odd = false }
let[@def] rec none_lines (n : t) : line list = if n <= 0Z then [] else none_line () :: none_lines (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let[@def] rec none_words (n : t) : word list = if n <= 0Z then [] else Some 1Z :: Some 1Z :: Some (m ()) :: none_words (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (none_read @ total) (s : t) (n : {n : t | 0Z <= n}) : {u : unit | let l = none_lines n in lines_of 2Z n (none_words n) === Lines_of (l, []) && how_many l = n && lines_short l && lines_right (Kinds s) l} =
  let l = none_lines n in let r = none_words (n - 1Z) in let a : word list = [ Some 1Z; Some (m ()) ] in let b : word list = [ Some (m ()) ] in
  none_lines_def n; none_words_def n; lines_of_def 2Z n (none_words n); how_many_def l; lines_short_def l; lines_right_def (Kinds s) l; none_line_def ();
  if n = 0Z then () else begin
    none_read s (n - 1Z); line_of_def 2Z (none_words n); split_def 2Z (Some 1Z :: Some (m ()) :: r); split_def 1Z (Some (m ()) :: r); split_def 0Z r;
    number_def (Some 1Z); number_def (Some (m ())); is_odd_def (Some 1Z); is_odd_def (Some (m ())); some_odd_def a; some_odd_def b; some_odd_def []; values_of_def a; values_of_def b; values_of_def []; value_of_def (Some 1Z); value_of_def (Some (m ()));
    let x = Num 1Z in values_short_def [ x; Blank ]; values_short_def [ Blank ]; values_short_def []; value_short_def x; value_short_def Blank;
    values_right_def (Kinds s) 0Z [ x; Blank ]; values_right_def (Kinds s) 1Z [ Blank ]; values_right_def (Kinds s) 2Z []; value_right_def (Kinds s) 0Z x; value_right_def (Kinds s) 1Z Blank; from_to_def 0Z 1Z 1Z end
[@@decreases n]
let[@def] words_4_none (s : t) (w : t) (n : t) : word list = Some 4Z :: Some s :: Some w :: Some 1Z :: Some n :: none_words n
let (met_4_none @ total) (s : {s : t | 0Z <= s && s <= 1_000Z}) (w : {w : t | 1Z <= w && w <= 100_000Z}) (n : {n : t | most n}) :
    {u : unit | let x = { s; w; odd_w = false; layer = Lines (none_lines n) } in read (words_4_none s w n) === Some (Features x) && refusal (Features x) = 0Z} =
  let y = Lines (none_lines n) in let x = { s; w; odd_w = false; layer = y } in let r : word list = Some 1Z :: Some n :: none_words n in
  none_read s n; layer_of_def 2Z r; last_layer_def 2Z r; layer_small_def y; layer_right_def (Kinds s) y; words_4_none_def s w n; read_def (words_4_none s w n); read_features_def (Some s :: Some w :: r); number_def (Some s); number_def (Some w); is_odd_def (Some w);
  refusal_def (Features x); from_to_def 0Z s 1_000Z; from_to_def 1Z w 100_000Z
let[@def] words_5 (gaps : t)''')
f.write_text(t)

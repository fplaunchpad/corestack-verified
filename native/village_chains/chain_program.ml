(* The whole program: one line of the output after the other. The places in the input and their first are those of program.ml in native/village_texts. *)
open Text_spec
open Program
open Chain_text
module View = Vox_string_view

(* What was to come is the line that is given out and then what is to come after it, and nothing is lost at the end. *)
let (next_line @ total) (s : string) (p : {p : place | is_place (View.contents s) p.from} @ unique) :
    {r : step | match r with
      | Done -> reply_lines (lines_from (View.contents s) p.from) === []
      | Line (t, later) -> reply_lines (lines_from (View.contents s) p.from) === t :: reply_lines (lines_from (View.contents s) later.from) && is_place (View.contents s) later.from && p.from < later.from} @ unique =
  let b = ghost_ (View.contents s) in
  let i = p.from in
  ghost_ (lines_from_def b i; reply_lines_def (lines_from b i));
  if i < View.length s then begin
    let e = end_of s i in
    let t = Writing.line (Chain_index.quick_chain (Scan.line_words s i e)) in
    ghost_ (reply_line_def (chars b i e); line_end_def b i; lines_from_def b (e + 1); lines_from_def b (Iarray.length b));
    if e < View.length s then Line (t, { from = e + 1 }) else Line (t, { from = e })
  end else Done

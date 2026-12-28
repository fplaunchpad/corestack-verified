(* The contract of [program.ml] leaves nothing open: a text has one output. *)
open Report_spec
open Format
open Program

let (one_answer @ total) (c : {c : case | answers c}) (d : {d : case | answers d && d.input === c.input}) : {u : unit | c.report === d.report} =
  let i = c.input in
  answers_def c; answers_def d; Plain_input.same_input i;
  match c.report, d.report with
  | Some r, Some t -> Plain_whole.only_report i r c.places; Plain_whole.only_report i t d.places; Laws.one_report i r t
  | _ -> ()

let rec (one_outcome @ total) (w : Spelled.words) (k : int) (n : int) (c : case list) (s : {s : int | outcome w k c s}) (d : case list) (t : {t : int | outcome w k d t}) :
    {u : unit | pages n c === pages n d && s = t} =
  outcome_def w k c s; outcome_def w k d t; pages_def n c; pages_def n d; Format_facts.start_place w k 13;
  match c, d with
  | x :: c, y :: d ->
    Format_facts.one_input w k x.input x.next y.input y.next; one_answer x y; one_outcome w x.next (n + 1) c s d t
  | x :: _, [] -> Format_facts.same_place w k x.input x.next
  | [], y :: _ -> Format_facts.same_place w k y.input y.next
  | [], [] -> ()

let (one_output @ total) (text : Digits.text) (r : {r : result | is_result text r.words r.wrong r.stop r.whole r.cases && r.pages === all_pages r.cases} @ ghost)
    (q : {q : result | is_result text q.words q.wrong q.stop q.whole q.cases && q.pages === all_pages q.cases} @ ghost) :
    {u : unit | r.pages === q.pages && r.whole = q.whole && r.stop = q.stop && r.wrong = q.wrong} @ ghost = ghost_ (
  all_pages_def r.cases; all_pages_def q.cases; is_result_def text r.words r.wrong r.stop r.whole r.cases; is_result_def text q.words q.wrong q.stop q.whole q.cases;
  Digits.only_words (Digits.numbers Digits.Between text) r.words r.wrong q.words q.wrong;
  one_outcome r.words 0 1 r.cases r.stop q.cases q.stop)

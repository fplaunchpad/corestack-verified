(* The whole program, from the characters of the input to the lines that it gives out. *)
open Word_spec
open Text_spec
open Text_laws
module View = Vox_string_view

(* {1 One line}  [t] is a line of the input and [out] the one that is given out for it. The words of [out] are numbers and marks only, it is written in the one
   way that [neat] allows, and its values are right for the words of [t] by rule_plain.ml. *)

(* The values of the words that are numbers or marks, and whether all are. *)
let[@def] rec kept (l : word list) : Bigint.t option list = match l with [] -> [] | w :: later -> (match w with Word v -> v :: kept later | Odd -> kept later)
let[@def] rec all_there (l : word list) : bool = match l with [] -> true | w :: later -> (match w with Word _ -> all_there later | Odd -> false)
let rec (kept_is @ total) (l : Bigint.t option list) : {u : unit | kept (whole l) === l && all_there (whole l)} = whole_def l; kept_def (whole l); all_there_def (whole l); match l with [] -> () | _ :: later -> kept_is later

let[@def] line_right (t : text) (out : text) : bool @ ghost = ghost_ (
  let l = said (cut t) in let a = said (cut (bare out)) in
  one_line out && neat 0 out && is_cut t (cut t) && is_cut (bare out) (cut (bare out)) && all_there a && Rule_plain.right l (kept a))

let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = ghost_ (
  let w = cut t in let l = said w in let r = Question_spec.reply l in let out = answer_line t in
  cut_is t; cut_is (bare out); answer_line_def t; line_right_def t out; said_is w; Rule_laws.reply_is_right l; Rule_laws.never_empty l r; written_told r; is_line_of_def r out; kept_is r)

(* {1 All lines} *)

(* As many lines are given out as there are, in the same order, and each is right. *)
let[@def] rec all_right (l : text list) (out : text list) : bool @ ghost = ghost_ (
  match l, out with [], [] -> true | t :: l, o :: out -> line_right t o && all_right l out | _ -> false)
let rec (all_told @ total) (l : text list) : {u : unit | all_right l (answers l)} =
  answers_def l; all_right_def l (answers l); match l with [] -> () | t :: rest -> ghost_ (line_told t); all_told rest

(* The program is asked for one line after the other until there is none, as run.ml does. *)
let rec (asked @ total) (s : string) (p : {p : Program.place | Program.is_place (View.contents s) p.Program.from} @ unique) :
    {r : text list | r === answers (lines_from (View.contents s) p.Program.from)} =
  match Program.next s p with
  | Program.Done -> []
  | Program.Line (t, later) -> let more = asked s later in t :: more
[@@decreases Stdlib.( - ) (View.length s) p.Program.from]

(* The contract. For every input: what the program gives out is the definition, and it is right by the second statement for the lines into which the input is
   cut. *)
let[@def] all_says (b : characters) (l : text list) (out : text list) : bool @ ghost = ghost_ (out === output b && cut_into b l && all_right l out)
let (everything @ total) (s : string) : {r : text list | all_says (View.contents s) (lines_from (View.contents s) 0) r} =
  let r = asked s (Program.first s) in
  ghost_ (let b = View.contents s in all_says_def b (lines_from b 0) r; output_def b; cut_told b; all_told (lines_from b 0)); r

(* The whole program, from the characters of the input to the lines that it gives out. *)
open Bigint
open Question_spec
open Text_spec
open Text_laws
open Plain
open Plain_answers
module View = Vox_string_view

(* {1 One line}  [t] is a line of the input and [out] the one that is given out for it. [l] are the words of [t], and [a] the numbers of [out].

   2 alone: the words are no question. One other number alone: a reason that holds while none before it in the order of the rule does. Otherwise no reason
   holds, and it is a 0 and the numbers of the answer. *)

(* The words that are whole numbers, and whether all are. *)
let[@def] rec kept (l : t option list) : t list = match l with [] -> [] | w :: later -> (match w with Some v -> v :: kept later | None -> kept later)
let[@def] rec all_there (l : t option list) : bool = match l with [] -> true | w :: later -> (match w with Some _ -> all_there later | None -> false)
let rec (kept_is @ total) (l : t list) : {u : unit | kept (whole l) === l && all_there (whole l)} = whole_def l; kept_def (whole l); all_there_def (whole l); match l with [] -> () | _ :: later -> kept_is later

let[@def] line_right (t : text) (out : text) : bool @ ghost = ghost_ (
  let l = said (cut t) in let a = kept (said (cut (bare out))) in
  one_line out && neat 0 out && is_cut t (cut t) && is_cut (bare out) (cut (bare out)) && all_there (said (cut (bare out)))
  && (if not (is_question l) then a === [ 2Z ] else if is_accepted l then answer_says l a else size a = 1Z && is_refused l (Plain.out a 0Z)))

let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = ghost_ (
  let w = cut t in let l = said w in let r = reply (words_of w) in let out = answer_line t in
  cut_is t; cut_is (bare out); answer_line_def t; line_right_def t out; said_is w; reply_def l; Place_laws.read_stands l;
  written_told r; is_line_of_def r out; kept_is r;
  match read l with
  | None -> ()
  | Some q ->
    Refusal_laws.refused_told l q; let why = refusal q in
    if why <> 0Z then begin size_def [ why ]; size_def []; out_def [ why ] 0Z end else Answer_laws.answer_told l q)

(* {1 All lines} *)

(* As many lines are given out as there are, in the same order, and each is right. *)
let[@def] rec all_right (l : text list) (out : text list) : bool @ ghost = ghost_ (
  match l, out with [], [] -> true | t :: l, o :: out -> line_right t o && all_right l out | _ -> false)
let rec (all_told @ total) (l : text list) : {u : unit | all_right l (answers l)} =
  answers_def l; all_right_def l (answers l); match l with [] -> () | t :: rest -> ghost_ (line_told t); all_told rest

(* The program is asked for one line after the other until there is none, as run.ml does. *)
let rec (replied @ total) (s : string) (p : {p : Program.place | Program.is_place (View.contents s) p.Program.from} @ unique) :
    {r : text list | r === answers (lines_from (View.contents s) p.Program.from)} =
  match Program.next s p with
  | Program.Done -> []
  | Program.Line (t, later) -> let more = replied s later in t :: more
[@@decreases Stdlib.( - ) (View.length s) p.Program.from]

(* The contract. For every input: what the program gives out is the definition, and it is right by the second statement for the lines into which the input is
   cut. *)
let[@def] all_says (b : characters) (l : text list) (out : text list) : bool @ ghost = ghost_ (out === output b && cut_into b l && all_right l out)
let (everything @ total) (s : string) : {r : text list | all_says (View.contents s) (lines_from (View.contents s) 0) r} =
  let r = replied s (Program.first s) in
  ghost_ (let b = View.contents s in all_says_def b (lines_from b 0) r; output_def b; cut_told b; all_told (lines_from b 0)); r

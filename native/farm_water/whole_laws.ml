(* The questions of sections 3 to 6, from the characters of the input to the lines that are given out. *)
open Bigint
open Question_spec
open Text_spec
open Text_laws
open Plain
module View = Vox_string_view

(* {1 One line}  [t] is a line of the input and [out] the one that is given out for it. [v] are the numbers of [t], and [a] those of [out].

   1 alone: some word is no whole number. 2 alone: the numbers are no question. One other number alone: a reason that holds while none before
   it in the order of the rule does. Otherwise no reason holds, and it is a 0 and the numbers of the answer. *)

let[@def] line_right (t : text) (out : text) : bool @ ghost = ghost_ (
  let v = values (cut t) in let a = values (cut (bare out)) in
  one_line out && neat 0 out && is_cut t (cut t) && is_cut (bare out) (cut (bare out)) && not (some_bad (cut (bare out)))
  && (if some_bad (cut t) then a === [ 1Z ]
      else if not (is_question v) then a === [ 2Z ]
      else if is_accepted v then answer_says v a
      else amount a = 1Z && is_refused v (number_at a 0Z)))

let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = ghost_ (
  let w = cut t in let r = reply (numbers_of w) in let out = answer_line t in
  cut_is t; cut_is (bare out); answer_line_def t; line_right_def t out; numbers_told w; reply_def (numbers_of w); written_told r; is_line_of_def r out;
  if some_bad w then () else begin
    let v = values w in
    Place_laws.read_stands v;
    match read v with
    | None -> ()
    | Some q ->
      Refusal_laws.refused_told v q; Place_laws.stands_def v q; let why = refusal q in
      amount_def [ why ]; amount_def []; number_at_def [ why ] 0Z;
      if why <> 0Z then Refusal_laws.not_accepted v why
      else begin
        answer_def q; answer_says_def v r; Place_laws.start r; Place_laws.step r 0Z;
        match q with
        | Correct (gaps, y, x, aets) -> Month_laws.correct_told v gaps y x aets
        | Adequacy (water, decide, annual, aet, pet, year, months) -> Index_laws.adequacy_told v water decide annual aet pet year months
        | Droughts (need, dry, n, years) -> Drought_laws.droughts_told v need dry n years
        | Types (need, kind, n, years) -> Drought_laws.types_told v need kind n years
      end
  end)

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

(* The contract. For every input: what the program gives out is the definition, and it is right by the second statement for the lines into
   which the input is cut. *)
let[@def] all_says (b : characters) (l : text list) (out : text list) : bool @ ghost = ghost_ (out === output b && cut_into b l && all_right l out)
let (everything @ total) (s : string) : {r : text list | all_says (View.contents s) (lines_from (View.contents s) 0) r} =
  let r = asked s (Program.first s) in
  ghost_ (let b = View.contents s in all_says_def b (lines_from b 0) r; output_def b; cut_told b; all_told (lines_from b 0)); r

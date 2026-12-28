(* The whole program, from the characters of the input to those of the output. *)
open Bigint
open Question_spec
open Text_spec
open Text_laws
open Plain
module View = Vox_string_view

(* {1 One line}  [t] is a line of the input and [out] the one that is given out for it. [v] are the numbers of [t], and [a] those of [out].

   2 alone: the numbers are no question. One other number alone: a reason that holds while none before it in the order of the rule does. Otherwise no
   reason holds, and it is a 0 and the numbers of the answer. *)

let[@def] line_right (t : text) (out : text) : bool @ ghost = ghost_ (
  let v = values (cut t) in let a = values (cut (bare out)) in
  one_line out && is_cut t (cut t) && is_cut (bare out) (cut (bare out)) && neat 0 out && not (some_bad (cut (bare out)))
  && (if not (is_question v) then a === [ 2Z ]
      else if is_accepted v then Plain_answers.answer_says v a
      else amount a = 1Z && is_refused v (number_at a 0Z)))

let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = ghost_ (
  let w = cut t in let r = reply (numbers_of w) in let out = answer_line t in
  cut_is t; cut_is (bare out); answer_line_def t; line_right_def t out; numbers_told w; reply_def (numbers_of w);
  written_told r; is_line_of_def r out;
  let v = values w in
  Read_laws.read_stands v;
  match read v with
  | None -> amount_def [ 2Z ]
  | Some q ->
    Refusal_laws.refused_told v q; Read_laws.stands_def v q; let why = refusal q in
    amount_def [ why ]; amount_def []; number_at_def [ why ] 0Z;
    if why <> 0Z then Unique_laws.not_both v why
    else begin
      answer_def q; refusal_def q; let a = 0Z :: answer q in Plain_answers.answer_says_def v a; number_at_def a 0Z; amount_def a; Read_laws.amount_up (answer q); Read_laws.start a; Read_laws.step a 0Z;
      match q with
      | Points _ -> land_of_def v; Land_laws.kinds_right v a 1Z
      | Farms _ -> Farm_laws.farms_right v a
      | Year (start, stop, shift) -> Year_laws.season_is start stop shift; Read_laws.step a 1Z; Read_laws.step a 2Z; Read_laws.step a 3Z; Read_laws.step a 4Z
      | Crops _ -> shift_right_def (number_at v 1Z); Crop_laws.crops_right v a
      | Series (first, last) -> day_right_def first; Year_laws.series_right first last a
    end)

(* {1 All lines} *)

(* As many lines are given out as there are, in the same order, and each is right. *)
let[@def] rec all_right (l : text list) (out : text list) : bool @ ghost = ghost_ (
  match l, out with [], [] -> true | t :: l, o :: out -> line_right t o && all_right l out | _ -> false)
let rec (all_told @ total) (l : text list) : {u : unit | all_right l (answers l)} =
  answers_def l; all_right_def l (answers l); match l with [] -> () | t :: rest -> ghost_ (line_told t); all_told rest

(* The program is asked for one piece after the other until there is none, as run.ml does. *)
let rec (asked @ total) (s : string) (p : {p : Program.place | Program.is_place (View.contents s) p}) : {r : text list | together r === Program.to_come (View.contents s) p} =
  ghost_ (Read_laws.amount_up p.todo; amount_def p.todo; together_def []);
  match Program.next s p with
  | Program.Done -> []
  | Program.Piece (t, later) -> ghost_ (Read_laws.amount_up later.todo); let more = asked s later in ghost_ (together_def (t :: more)); t :: more
[@@decreases (Stdlib.( - ) (View.length s) p.Program.from), (amount p.Program.todo)]

(* For every input the pieces joined are the lines of the definition one behind the other, and each of these is right by the second statement for the line
   of the input in its place. *)
let[@def] all_says (b : characters) (pieces : text list) : bool @ ghost = ghost_ (let l = lines_from b 0 in together pieces === together (output b) && cut_into b l && all_right l (output b))
let (everything @ total) (s : string) : {r : text list | all_says (View.contents s) r} =
  let p = Program.first s in let r = asked s p in
  ghost_ (let b = View.contents s in Program.to_come_def b p; all_says_def b r; output_def b; cut_told b; all_told (lines_from b 0)); r

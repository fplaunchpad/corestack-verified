(* The whole program, from the characters of the input to the lines that it gives out, and that no other lines are right. How an input is cut and a line is
   written is said and proved in native/village_texts. *)
open Question_spec
open Text_spec
open Text_laws
open Whole_laws
open Same_laws
open Chain_text
module View = Vox_string_view

(* [t] is a line of the input and [out] the one that is given out for it. The words of [out] are whole numbers, written in the one way that [neat] allows, and
   they are right for the words of [t] by chain_plain.ml. *)
let[@def] reply_right (t : text) (out : text) : bool @ ghost = ghost_ (
  one_line out && neat 0 out && is_cut t (cut t) && is_cut (bare out) (cut (bare out)) && all_there (said (cut (bare out))) && Chain_plain.right (said (cut t)) (kept (said (cut (bare out)))))

let (reply_told @ total) (t : text) : {u : unit | reply_right t (reply_line t)} = ghost_ (
  let w = cut t in let l = said w in let r = Chain_spec.chain_reply l in let out = reply_line t in
  cut_is t; cut_is (bare out); reply_line_def t; reply_right_def t out; said_is w; Chain_laws.reply_is_right l; Chain_laws.reply_there l; written_told r; is_line_of_def r out; kept_is r)

(* {1 All lines} *)

(* As many lines are given out as there are, in the same order, and each is right. *)
let[@def] rec replies_right (l : text list) (out : text list) : bool @ ghost = ghost_ (match l, out with [], [] -> true | t :: l, o :: out -> reply_right t o && replies_right l out | _ -> false)
let rec (replies_told @ total) (l : text list) : {u : unit | replies_right l (reply_lines l)} =
  reply_lines_def l; replies_right_def l (reply_lines l); match l with [] -> () | t :: rest -> ghost_ (reply_told t); replies_told rest

(* The program is asked for one line after the other until there is none, as run.ml does. *)
let rec (gone_through @ total) (s : string) (p : {p : Program.place | Program.is_place (View.contents s) p.Program.from} @ unique) : {r : text list | r === reply_lines (lines_from (View.contents s) p.Program.from)} =
  match Chain_program.next_line s p with
  | Program.Done -> []
  | Program.Line (t, later) -> let more = gone_through s later in t :: more
[@@decreases Stdlib.( - ) (View.length s) p.Program.from]

(* The contract. For every input: what the program gives out is the definition, and it is right by the second statement for the lines into which the input is
   cut. *)
let[@def] chain_says (b : characters) (l : text list) (out : text list) : bool @ ghost = ghost_ (out === given_out b && cut_into b l && replies_right l out)
let (all_of_it @ total) (s : string) : {r : text list | chain_says (View.contents s) (lines_from (View.contents s) 0) r} =
  let r = gone_through s (Program.first s) in
  ghost_ (let b = View.contents s in chain_says_def b (lines_from b 0) r; given_out_def b; cut_told b; replies_told (lines_from b 0)); r

(* {1 One output} *)

let (one_reply @ total) (t : text) (x : {x : text | reply_right t x}) (y : {y : text | reply_right t y}) : {u : unit | x === y} = ghost_ (
  reply_right_def t x; reply_right_def t y; neat_is x; neat_is y; One_laws.one_right (said (cut t)) (kept (said (cut (bare x)))) (kept (said (cut (bare y)))))
let rec (one_output @ total) (l : text list) (x : {x : text list | replies_right l x}) (y : {y : text list | replies_right l y}) : {u : unit | x === y} =
  replies_right_def l x; replies_right_def l y; match l, x, y with t :: l, a :: x, b :: y -> ghost_ (one_reply t a b); one_output l x y | _ -> ()

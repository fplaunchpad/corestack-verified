(* The whole program: from the characters of a question to those of its answer. *)
open Pixel_code
open Asked_spec

(* {1 A long list of figures is written from its end, so that no stack is used up} *)

let[@def] rec turned (l : Pixel_spec.field list) (back : Pixel_spec.field list) : Pixel_spec.field list = match l with [] -> back | f :: later -> turned later (f :: back)
let[@def] rec put_before (back : Pixel_spec.field list) (o : int list) : int list = match back with [] -> o | f :: more -> put_before more (Answer_spec.field_text f o)
let rec (turned_told @ total) (l : Pixel_spec.field list) (back : Pixel_spec.field list) : {u : unit | put_before (turned l back) [] === put_before back (Answer_spec.lines l)} =
  turned_def l back; Answer_spec.lines_def l; match l with [] -> () | f :: later -> turned_told later (f :: back); put_before_def (f :: back) (Answer_spec.lines later)
let (text_of @ total) (l : Pixel_spec.field list) : {o : int list | o === Answer_spec.lines l} = ghost_ (turned_told l []; put_before_def [] (Answer_spec.lines l)); put_before (turned l []) []

(* {1 The answer}  [blank] is any array of 257 places, and only gives the program an array of this length. *)

let (answer @ total) (s : string) (blank : {a : Tally_code.table | Iarray.length a = 257}) : {o : int list | o === Answer_spec.output (View.contents s)} =
  ghost_ (let b = View.contents s in Answer_spec.output_def b; fields_def b; refusal_def b; Layout_laws.accepted_def b; Ring_code.accepted_def b);
  let kind = number_of s 0 in let n = count_of s in
  let why = if kind = 1 && 9 <= n then Group_code.refusal_of s else if kind = 2 && 11 <= n then Ring_code.refusal_of s else 1 in
  if why <> 0 then text_of [ Pixel_spec.Number (Bigint.of_int why) ]
  else if kind = 1 then (let l = Group_code.fields_of s blank in text_of (Pixel_spec.Number 0Z :: l))
  else begin
    let o = Ring_code.text_of s () in ghost_ (Answer_spec.lines_def (Pixel_spec.Number 0Z :: codes_from (View.contents s) 0)); Answer_spec.field_text (Pixel_spec.Number 0Z) o end

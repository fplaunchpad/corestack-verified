(* The whole program: from the characters of a question to those of its answer. *)
open File_spec
open Asked_spec
open Made_spec
module View = Vox_string_view

(* {1 A long list of figures is written from its end, so that no stack is used up} *)

let[@def] rec turned (l : Pixel_spec.field list) (back : Pixel_spec.field list) : Pixel_spec.field list = match l with [] -> back | f :: later -> turned later (f :: back)
let[@def] rec put_before (back : Pixel_spec.field list) (o : int list) : int list = match back with [] -> o | f :: more -> put_before more (Answer_spec.field_text f o)
let rec (turned_told @ total) (l : Pixel_spec.field list) (back : Pixel_spec.field list) : {u : unit | put_before (turned l back) [] === put_before back (Answer_spec.lines l)} =
  turned_def l back; Answer_spec.lines_def l; match l with [] -> () | f :: later -> turned_told later (f :: back); put_before_def (f :: back) (Answer_spec.lines later)
let (text_of @ total) (l : Pixel_spec.field list) : {o : int list | o === Answer_spec.lines l} = ghost_ (turned_told l []; put_before_def [] (Answer_spec.lines l)); put_before (turned l []) []

(* {1 The answer}  The file is the string [s], and nothing of it is copied. [blank] is any array of 257 places, and only gives the program an array of this length. *)

let (stored_number @ total) (s : string) (k : int) : {v : int | v = number (Stored (View.contents s)) k} =
  ghost_ (number_def (Stored (View.contents s)) k; count_def (Stored (View.contents s)); Number_spec.number_def (View.contents s) k); Pixel_code.number_of s k
let (answer @ total) (s : string) (blank : {a : Tally_code.table | Iarray.length a = 257}) : {o : int list | o === Answer_spec.output (View.contents s)} =
  let b = ghost_ (Stored (View.contents s)) in
  ghost_ (Answer_spec.output_def (View.contents s); fields_def b; refusal_def b; count_def b; extent_def b; let d = asks_def b in d 1 9; d 2 11; d 3 13; d 4 12);
  let (read @ total) (k : int) : {v : int | v = number b k} = stored_number s k in
  let kind = read 0 in let n = Pixel_code.count_of s in let bytes = View.length s in
  let why =
    if kind = 1 && 9 <= n then Group_code.refusal_of b read bytes n
    else if kind = 2 && 11 <= n then Ring_code.refusal_of b read bytes
    else if kind = 3 && 13 <= n && read 4 = 1 then Made_code.series_refusal_of b read bytes n
    else if kind = 4 && 12 <= n && read 1 = 2 then Made_code.both_refusal_of b read bytes n
    else 1 in
  if why <> 0 then text_of [ Pixel_spec.Number (Bigint.of_int why) ]
  else begin
    ghost_ (Layout_laws.accepted_def b; Ring_code.accepted_def b; Series_laws.accepted_series_def b; Both_laws.accepted_both_def b);
    if kind = 2 then begin let o = Ring_code.text_of b read () in ghost_ (Answer_spec.lines_def (Pixel_spec.Number 0Z :: codes_from b 0)); Answer_spec.field_text (Pixel_spec.Number 0Z) o end
    else begin let l = if kind = 1 then Group_code.fields_of b read blank else if kind = 3 then Made_code.series_fields_of b read n blank else Made_code.both_fields_of b read n blank in text_of (Pixel_spec.Number 0Z :: l) end end

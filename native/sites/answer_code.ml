(* The code from the file to the lines of the answer, for all questions but that of the directions. *)
open Number_spec
open Pixel_spec
open Pixel_code
open Answer_spec
module View = Vox_string_view

let rec (chars_of @ total) (s : string) (at : int) (n : int) : {l : int list | l === Codes_spec.chars (View.contents s) at n} =
  ghost_ (Codes_spec.chars_def (View.contents s) at n); if 0 < n then (let c = number_of s at in c :: chars_of s (at + 1) (n - 1)) else []
[@@decreases let n : int = n in if 0 < n then n else 0]
let (codes_from @ total) (s : string) : {l : field list | l === Codes_spec.codes (View.contents s)} =
  ghost_ (Codes_spec.codes_def (View.contents s));
  let drains = number_of s 1 in let m = number_of s 2 in let n = number_of s 3 in
  if count_of s < 4 || drains < 0 || 2 < drains || m < 0 || n < 0 then [ Number 1Z ]
  else if 10_000 < n then [ Number 30Z ]
  else if count_of s < m || View.length s <> 8 * (4 + m + n) then [ Number 2Z ]
  else Codes_spec.codes_of (chars_of s 4 m) (chars_of s (4 + m) n) drains
let (pixel_fields_of @ total) (s : string) : {l : field list | l === pixel_fields (View.contents s)} =
  let b = ghost_ (View.contents s) in ghost_ (pixel_fields_def b);
  match Question_code.read_from s with
  | None -> [ Number 1Z ]
  | Some q ->
    let why = Question_code.refusal_of s q in
    if why <> 0 then [ Number (Bigint.of_int why) ] else begin ghost_ (Question_code.accepted_def b q); let l = Question_code.all_figures_of s q 0 in Number 0Z :: l end
let (fields_of @ total) (s : string) : {l : field list | l === fields (View.contents s)} = ghost_ (fields_def (View.contents s)); if number_of s 0 = 6 then codes_from s else pixel_fields_of s

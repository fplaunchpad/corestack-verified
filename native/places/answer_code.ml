(* The code from the file to the lines of the answer, and from a line to its characters. *)
open Form_spec
open Shape_spec
open Answer_spec
module View = Vox_string_view

let (section_of @ total) (q : question) : {r : cell list list | r === section_answer q} =
  ghost_ (section_answer_def q);
  match q.section with
  | 3 -> Tehsil_code.answer_of q
  | 4 -> Site_code.answer_of q
  | 5 -> Within_code.works_answer_of q
  | 6 -> Within_code.facilities_answer_of q
  | 7 -> Middle_spec.answer q
  | 8 -> Nearest_code.answer_of q
  | _ -> Group_spec.answer q
let (answer_of @ total) (s : string) : {r : cell list list | r === answer (View.contents s)} =
  ghost_ (answer_def (View.contents s));
  match Read_code.read_of s with
  | None -> [ [ N 1Z ] ]
  | Some q ->
    ghost_ (answer_to_def q);
    if not (fits q) then [ [ N 1Z ] ]
    else let why = Refusal_code.reason_of q in if why <> 0 then [ [ N (big why) ] ] else begin let r = section_of q in [ N 0Z ] :: r end

(* {1 Writing} *)

let rec (digits_of @ total) (n : {n : int | 0 <= n}) (rest : int list) : {o : int list | o === digits (Bigint.of_int n) rest} =
  let q = Int.Refined.div n 10 in let d = 48 + (n - 10 * q) in
  ghost_ (digits_def (Bigint.of_int n) rest; last_digit_def (Bigint.of_int n); let _ : {u : unit | Bigint.modulo (Bigint.of_int n) 10Z = Bigint.of_int (n - 10 * q) && Bigint.div (Bigint.of_int n) 10Z = Bigint.of_int q} = () in ());
  if n < 10 then d :: rest else digits_of q (d :: rest)
[@@decreases let n : int = n in n]
let (written_of @ total) (v : Bigint.t) (rest : int list) : {o : int list | o === written v rest} =
  match Bigint.to_int_opt v with Some n when 0 <= n -> ghost_ (written_def v rest); digits_of n rest | _ -> written v rest
let (cell_of @ total) (c : cell) (rest : int list) : {o : int list | o === cell_text c rest} = ghost_ (cell_text_def c rest); match c with M -> 77 :: rest | N v -> written_of v rest
let rec (line_of @ total) (l : cell list) (rest : int list) : {o : int list | o === line_text l rest} =
  ghost_ (line_text_def l rest); match l with [] -> 10 :: rest | c :: later -> cell_of c (match later with [] -> 10 :: rest | _ -> 32 :: line_of later rest)

(* The text that the program gives for a file is right by the second statement, and it is the only one. *)
open Number_spec
open Asked_spec
open Plain
open Plain_answer

let (fields_told @ total) (b : bytes) : {u : unit | answer_says b (fields b)} =
  let a = fields b in fields_def b; answer_says_def b a; Refusal_laws.reason_told b; refusal_def b; Layout_laws.accepted_def b; Ring_code.accepted_def b; let r = Bigint.of_int (refusal b) in is_number_def (Pixel_spec.Number r) (why b); is_number_def (Pixel_spec.Number 0Z) (why b);
  if refusal b <> 0 then () else if number b 0 = 1 then Group_laws.figures_told b else Ring_laws.codes_told b 0
let (one_fields @ total) (b : bytes) (a : {a : Pixel_spec.field list | answer_says b a}) : {u : unit | a === fields b} =
  fields_def b; answer_says_def b a; Refusal_laws.reason_told b; refusal_def b; Layout_laws.accepted_def b; Ring_code.accepted_def b;
  match a with [] -> () | f :: rest -> Figure_laws.one_number (why b) f; if refusal b <> 0 then () else if number b 0 = 1 then Group_laws.one_figures b rest else Ring_laws.one_codes b 0 rest
let (everything @ total) (b : bytes) : {u : unit | right b (fields b) (Answer_spec.output b)} = Answer_spec.output_def b; right_def b (fields b) (Answer_spec.output b); fields_told b; Text_laws.lines_told (fields b)
(* Two texts that are right for a file are the same, character by character, refusals included. So are the figures that they show. *)
let (only_one @ total) (b : bytes) (a : Pixel_spec.field list) (o : {o : int list | right b a o}) (c : Pixel_spec.field list) (z : {z : int list | right b c z}) : {u : unit | o === z && a === c} =
  right_def b a o; right_def b c z; one_fields b a; one_fields b c; Text_laws.one_lines a o; Text_laws.one_lines c z

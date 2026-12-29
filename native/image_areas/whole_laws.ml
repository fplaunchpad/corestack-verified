(* The text that the program gives for a file is right by the second statement, and it is the only one. *)
open File_spec
open Asked_spec
open Made_spec
open Plain
open Plain_answer

let[@def] is_plain (v : int) : bool = v = 1 || v = 2 || v = 3 || v = 4
let (kind_told @ total) (b : file) (k : int) (v : {v : int | is_plain v}) : {u : unit | Bigint.equal (whole b k) (Bigint.of_int v) = (number b k = v)} = is_plain_def v; File_laws.number_is b k
(* Which of the questions a file is, and that it is refused for the same reason. *)
let (reason_told @ total) (b : file) :
    {u : unit | Bigint.equal (why b) (Bigint.of_int (refusal b)) && Plain_answer.kind_is b 1Z 9 = Made_spec.asks b 1 9 && Plain_answer.kind_is b 2Z 11 = Made_spec.asks b 2 11 && of_series b = (Made_spec.asks b 3 13 && number b 4 = 1) && of_both b = (Made_spec.asks b 4 12 && number b 1 = 2)} =
  why_def b; refusal_def b; let p = Plain_answer.kind_is_def b in p 1Z 9; p 2Z 11; p 3Z 13; p 4Z 12; let d = Made_spec.asks_def b in d 1 9; d 2 11; d 3 13; d 4 12; of_series_def b; of_both_def b;
  is_plain_def 1; is_plain_def 2; is_plain_def 3; is_plain_def 4; kind_told b 0 1; kind_told b 0 2; kind_told b 0 3; kind_told b 0 4; kind_told b 4 1; kind_told b 1 2;
  if Made_spec.asks b 1 9 then Refusal_laws.groups_told b
  else if Made_spec.asks b 2 11 then Refusal_laws.rings_told b
  else if Made_spec.asks b 3 13 && number b 4 = 1 then Series_laws.reason_told b
  else if Made_spec.asks b 4 12 && number b 1 = 2 then Both_laws.reason_told b else ()
(* What is known of a file that is not refused. *)
let (accepted_told @ total) (b : {b : file | refusal b = 0}) :
    {u : unit | let k = number b 0 in (k = 1 || k = 2 || k = 3 || k = 4) && (k <> 1 || Layout_laws.accepted b) && (k <> 2 || Ring_code.accepted b) && (k <> 3 || Series_laws.accepted_series b) && (k <> 4 || Both_laws.accepted_both b)
      && Made_spec.asks b 1 9 = (k = 1) && Made_spec.asks b 2 11 = (k = 2) && (Made_spec.asks b 3 13 && number b 4 = 1) = (k = 3)} =
  refusal_def b; let d = Made_spec.asks_def b in d 1 9; d 2 11; d 3 13; d 4 12; Layout_laws.accepted_def b; Ring_code.accepted_def b; Series_laws.accepted_series_def b; Both_laws.accepted_both_def b
let (fields_told @ total) (b : file) : {u : unit | answer_says b (fields b)} =
  let a = fields b in fields_def b; answer_says_def b a; reason_told b; let r = Bigint.of_int (refusal b) in is_number_def (Pixel_spec.Number r) (why b); is_number_def (Pixel_spec.Number 0Z) (why b);
  if refusal b <> 0 then ()
  else begin
    accepted_told b; match a with
    | [] -> ()
    | _ :: rest ->
      figures_right_def b rest; let k = number b 0 in if k = 1 then Group_laws.figures_told b else if k = 2 then Ring_laws.codes_told b 0 else if k = 3 then Series_laws.series_told b else Both_laws.both_told b end
let (one_fields @ total) (b : file) (a : {a : Pixel_spec.field list | answer_says b a}) : {u : unit | a === fields b} =
  fields_def b; answer_says_def b a; reason_told b;
  match a with
  | [] -> ()
  | f :: rest ->
    Figure_laws.one_number (why b) f;
    if refusal b <> 0 then ()
    else begin
      accepted_told b; figures_right_def b rest; let k = number b 0 in
      if k = 1 then Group_laws.one_figures b rest else if k = 2 then Ring_laws.one_codes b 0 rest else if k = 3 then Series_laws.one_series b rest else Both_laws.one_both b rest end
let (everything @ total) (b : Number_spec.bytes) : {u : unit | right b (fields (Stored b)) (Answer_spec.output b)} =
  let f = Stored b in Answer_spec.output_def b; right_def b (fields f) (Answer_spec.output b); fields_told f; Text_laws.lines_told (fields f)
(* Two texts that are right for a file are the same, character by character, refusals included. So are the figures that they show. *)
let (only_one @ total) (b : Number_spec.bytes) (a : Pixel_spec.field list) (o : {o : int list | right b a o}) (c : Pixel_spec.field list) (z : {z : int list | right b c z}) : {u : unit | o === z && a === c} =
  right_def b a o; right_def b c z; let f = Stored b in one_fields f a; one_fields f c; Text_laws.one_lines a o; Text_laws.one_lines c z

(* The two statements about the whole answer say the same. *)
open Form_spec
open Shapes_plain
open Whole_plain
module S = Shape_spec
module W = Answer_spec
module N = Refusal_spec
module B = Bytes_spec

(* {1 Characters} *)

let (nested @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (p : {p : Bigint.t | Bigint.( < ) 0Z p}) : {u : unit | Bigint.div (Bigint.div v 10Z) p = Bigint.div v (Bigint.mul 10Z p) && Bigint.div (Bigint.mul 10Z p) 10Z = p} =
  let a = Bigint.div v 10Z in let q = Bigint.div a p in let r = Bigint.sub a (Bigint.mul q p) in let t = Bigint.mul 10Z p in
  let _ : {u : unit | Bigint.( <= ) 0Z r && Bigint.( < ) r p && Bigint.( <= ) (Bigint.mul q t) v && Bigint.( < ) v (Bigint.add (Bigint.mul q t) t)} = () in Sphere_code.quotient_is v t q
let[@def] rec is_power (p : Bigint.t) : bool = p = 1Z || (Bigint.( < ) 1Z p && Bigint.mul 10Z (Bigint.div p 10Z) = p && is_power (Bigint.div p 10Z))
[@@decreases if Bigint.( < ) 0Z p then p else 0Z]
let rec (moved @ total) (p : {p : Bigint.t | is_power p}) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : int list) : {u : unit | from_place (Bigint.mul 10Z p) v rest === from_place p (Bigint.div v 10Z) (W.last_digit v :: rest)} =
  let t = Bigint.mul 10Z p in is_power_def p; from_place_def t v rest; let l = W.last_digit v :: rest in from_place_def p (Bigint.div v 10Z) l; nested v p; W.last_digit_def v;
  if p = 1Z then begin from_place_def 1Z v rest; from_place_def 0Z v rest; from_place_def 0Z (Bigint.div v 10Z) l end else moved (Bigint.div p 10Z) v rest
[@@decreases if Bigint.( < ) 0Z p then p else 0Z]
let rec (first_told @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (p : {p : Bigint.t | is_power p && Bigint.( < ) 0Z p}) : {u : unit | first_place v (Bigint.mul 10Z p) = Bigint.mul 10Z (first_place (Bigint.div v 10Z) p) && is_power (first_place v p)} =
  let t = Bigint.mul 10Z p in first_place_def v t; first_place_def (Bigint.div v 10Z) p; first_place_def v p; is_power_def t; nested v p; if Bigint.( <= ) t v then first_told v t else ()
[@@decreases if Bigint.( < ) 0Z p && Bigint.( <= ) p v then Bigint.sub v p else 0Z]
let rec (digits_told @ total) (v : {v : Bigint.t | Bigint.( <= ) 0Z v}) (rest : int list) : {u : unit | W.digits v rest === from_place (first_place v 1Z) v rest} =
  W.digits_def v rest; first_place_def v 1Z; is_power_def 1Z;
  if Bigint.( < ) v 10Z then begin from_place_def 1Z v rest; from_place_def 0Z v rest; W.last_digit_def v end
  else begin let q = Bigint.div v 10Z in digits_told q (W.last_digit v :: rest); first_told v 1Z; first_told q 1Z; moved (first_place q 1Z) v rest end
[@@decreases v]
let (cell_told @ total) (c : cell) (rest : int list) : {u : unit | one_text c rest === W.cell_text c rest} =
  one_text_def c rest; W.cell_text_def c rest; match c with S.M -> () | S.N v -> number_text_def v rest; W.written_def v rest; digits_told (if Bigint.( <= ) 0Z v then v else Bigint.neg v) rest
let rec (line_told @ total) (l : cell list) (rest : int list) : {u : unit | line_text l rest === W.line_text l rest} =
  line_text_def l rest; W.line_text_def l rest; match l with [] -> () | c :: more -> line_told more rest; cell_told c (match more with [] -> 10 :: rest | _ :: _ -> 32 :: line_text more rest)
let rec (text_told @ total) (a : cell list list) : {u : unit | text a === W.lines_text a} = text_def a; W.lines_text_def a; match a with [] -> () | l :: more -> text_told more; line_told l (text more)

(* {1 Lines} *)

let (alone_told @ total) (l : cell list) (v : Bigint.t) : {u : unit | alone l v = (l === [ S.N v ])} = alone_def l v; match l with [] -> () | c :: _ -> Site_laws.says_told c v
let (section_told @ total) (grow : Nearest_laws.grow) (q : {q : question | fits q && N.reason q = 0}) (a : cell list list) : {u : unit | section_answers q a = (a === W.section_answer q)} =
  section_answers_def q a; W.section_answer_def q; fits_def q; arguments_fit_def q; N.reason_def q; N.ranges_right_def q; N.arguments_right_def q; Refusal_laws.length_told q; N.limits_of_def q false; N.limits_of_def q true;
  let s = q.section in
  if s = 3 then Tehsil_laws.answers_told q (fun v -> Refusal_laws.from_1 q true q.two v) a
  else if s = 4 then begin Site_spec.answer_def q; Site_laws.answers_told q.a q.one (fun v -> Refusal_laws.from_1 q false q.one v) q.two a end
  else if s = 5 then Within_laws.works_answers_told q a
  else if s = 6 then Within_laws.facilities_told q a
  else if s = 7 then begin Middle_laws.size_is_one_def q.one; has_size_def q.one 1; (match q.one with [] -> () | _ :: more -> has_size_def more 0); Middle_laws.answers_told q a end
  else if s = 8 then begin Nearest_spec.answer_def q; Nearest_laws.answers_told grow q.a q.two q.one a end
  else begin Group_spec.answer_def q; Refusal_laws.groups_told q q.two; Group_laws.answers_told (q.a = 1) (q.b = 1) q.one q.c q.two a end
let (right_told @ total) (grow : Nearest_laws.grow) (q : question) (a : cell list list) : {u : unit | right q a = (a === W.answer_to q)} =
  right_def q a; W.answer_to_def q; Refusal_laws.question_told q; Region_laws.long_def a;
  match a with
  | [] -> ()
  | first :: rest ->
    alone_told first 1Z; alone_told first 0Z; nothing_more_def rest;
    if fits q then begin let why = N.reason q in Refusal_laws.reason_told q; S.big_def why; alone_told first (S.big why); if why = 0 then section_told grow q rest else () end else ()
(* A file that is the numbers of a question. *)
let (answer_right @ total) (grow : Nearest_laws.grow) (b : B.bytes) (q : {q : question | holds b q}) (a : cell list list) : {u : unit | right q a = (a === W.answer b)} =
  W.answer_def b; Read_laws.read_there b q; right_told grow q a
(* One that is not that of any. *)
let (no_question @ total) (b : B.bytes) (none : ((q : question) -> {u : unit | not (holds b q)})) : {u : unit | W.answer b === [ [ S.N 1Z ] ]} =
  W.answer_def b; Read_laws.read_back b; match Read_spec.read b with None -> () | Some q -> none q

(* {1 All characters of OUT}  run.ml writes the lines one after the other. *)

let[@def] rec append (l : int list) (rest : int list) : int list = match l with [] -> rest | c :: later -> c :: append later rest
let rec (digits_before @ total) (v : Bigint.t) (l : int list) (rest : int list) : {u : unit | W.digits v (append l rest) === append (W.digits v l) rest} =
  W.digits_def v (append l rest); W.digits_def v l; append_def (W.last_digit v :: l) rest; if Bigint.( < ) v 10Z then () else digits_before (Bigint.div v 10Z) (W.last_digit v :: l) rest
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let (cell_before @ total) (c : cell) (l : int list) (rest : int list) : {u : unit | W.cell_text c (append l rest) === append (W.cell_text c l) rest} =
  W.cell_text_def c (append l rest); W.cell_text_def c l; append_def (77 :: l) rest;
  match c with S.M -> () | S.N v -> W.written_def v (append l rest); W.written_def v l; let d = if Bigint.( < ) v 0Z then Bigint.neg v else v in digits_before d l rest; append_def (45 :: W.digits d l) rest
let rec (line_before @ total) (l : cell list) (rest : int list) : {u : unit | W.line_text l rest === append (W.line_text l []) rest} =
  W.line_text_def l rest; W.line_text_def l []; append_def [ 10 ] rest; append_def [] rest;
  match l with
  | [] -> ()
  | c :: later -> let t = W.line_text later [] in line_before later rest; append_def (32 :: t) rest; (match later with [] -> cell_before c [ 10 ] rest | _ :: _ -> cell_before c (32 :: t) rest)
let (line_joined @ total) (l : cell list) (o : {o : int list | o === W.line_text l []}) (more : cell list list) (t : {t : int list | t === text more}) : {u : unit | append o t === text (l :: more)} =
  text_def (l :: more); line_told l (text more); line_before l (text more)

(* {1 One answer} *)

let (only_one @ total) (grow : Nearest_laws.grow) (b : B.bytes) (q : {q : question | holds b q}) (a : {a : cell list list | right q a}) (r : {q : question | holds b q}) (z : {a : cell list list | right r a}) : {u : unit | a === z} =
  answer_right grow b q a; answer_right grow b r z

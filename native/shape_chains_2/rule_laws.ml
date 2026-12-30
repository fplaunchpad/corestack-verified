(* The answer of question_spec.ml is right for every line, and no other list of values is. The names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Asked_form
open Plain
open Rule_plain

let rec (size_up @ total) (a : t option list) : {u : unit | 0Z <= size a} = size_def a; match a with [] -> () | _ :: r -> size_up r
let (alone_is @ total) (a : t option list) (why : t) : {u : unit | alone a why === (a === Cell_spec.refuse why)} =
  Cell_spec.refuse_def why; alone_def a why; size_def a; size_def []; gives_def a 0Z why; out_def a 0Z; match a with [] -> () | _ :: r -> size_up r; size_def r; (match r with [] -> () | _ :: s -> size_up s)
let rec (names_said @ total) (l : Rivers_spec.line list) : {u : unit | Rivers_laws.all_said l === are_named l} = Rivers_laws.all_said_def l; are_named_def l; match l with [] -> () | _ :: r -> names_said r
let (question_right @ total) (q : {q : question | is_said q}) (a : t option list) : {u : unit | right_for q a === (a === Question_spec.answered q)} =
  right_for_def q a; Question_spec.answered_def q; Question_spec.refusal_def q; Question_spec.answer_def q; why_refused_def q; let why = why_refused q in alone_is a why;
  (match q with
   | Works s -> Works_laws.refusal_is s; refused_as_def (Works_plain.bad_words s) (Works_plain.too_much s) (Works_plain.out_of_range s) false
   | Body p -> Body_laws.body_refusal_is p; refused_as_def (Body_plain.body_words_bad p) (Body_plain.body_too_much p) (Body_plain.body_out_of_range p) (Body_plain.no_centre p)
   | Rivers b -> Rivers_laws.basin_refusal_is b; refused_as_def false (Rivers_plain.basin_too_much b) (Rivers_plain.basin_out_of_range b) (Rivers_plain.without_scales b));
  if why <> 0Z then () else match a with [] -> () | _ :: b -> figures_right_def q b; (match q with Works s -> Works_laws.works_are s b | Body p -> Body_laws.body_is p b | Rivers r -> is_said_def q; names_said r.lines; Rivers_laws.basin_is r b)
let (line_right @ total) (l : word list) (a : t option list) : {u : unit | right l a === (a === Question_spec.reply l)} =
  right_def l a; Question_spec.reply_def l; match Reading.question_in l with Nothing -> alone_is a 2Z | Question q -> question_right q a

let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} = line_right l (Question_spec.reply l)
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} = line_right l a; line_right l b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  line_right l a; Question_spec.reply_def l; Cell_spec.refuse_def 2Z; match Reading.question_in l with Nothing -> () | Question q -> Question_spec.answered_def q; Cell_spec.refuse_def (Question_spec.refusal q)

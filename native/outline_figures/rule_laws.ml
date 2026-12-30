(* The answer of question_spec.ml is right for every line, and no other list of values is. The names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Asked_form
open Plain
open Rule_plain

let rec (size_up @ total) (a : t option list) : {u : unit | 0Z <= size a} = size_def a; match a with [] -> () | _ :: r -> size_up r
let (alone_is @ total) (a : t option list) (why : t) : {u : unit | alone a why === (a === Cell_spec.refuse why)} =
  Cell_spec.refuse_def why; alone_def a why; size_def a; size_def []; gives_def a 0Z why; out_def a 0Z; match a with [] -> () | _ :: r -> size_up r; size_def r; (match r with [] -> () | _ :: s -> size_up s)
let (question_right @ total) (q : question) (a : t option list) : {u : unit | right_for q a === (a === Question_spec.answered q)} =
  right_for_def q a; Question_spec.answered_def q; Question_spec.refusal_def q; Question_spec.answer_def q; why_refused_def q; let why = why_refused q in alone_is a why;
  (match q with
   | Towns s -> Towns_laws.towns_refusal_is s; refused_as_def (Towns_plain.towns_words_bad s) (Towns_plain.towns_too_much s) (Towns_plain.towns_out_of_range s) false
   | Round b -> Round_laws.basin_refusal_is b; refused_as_def (Round_plain.basin_words_bad b) (Round_plain.basin_too_much b) (Round_plain.basin_out_of_range b) (Round_plain.without_scales b)
   | Named n -> Named_laws.named_refusal_is n; refused_as_def (Named_plain.named_words_bad n) (Named_plain.named_too_much n) (Named_plain.named_out_of_range n) false);
  if why <> 0Z then () else match a with [] -> () | _ :: b -> figures_right_def q b; (match q with Towns s -> Towns_laws.towns_are s b | Round r -> Round_laws.basin_is r b | Named n -> Named_laws.named_are n b)
let (line_right @ total) (l : word list) (a : t option list) : {u : unit | right l a === (a === Question_spec.reply l)} =
  right_def l a; Question_spec.reply_def l; match Reading.question_in l with Nothing -> alone_is a 2Z | Question q -> question_right q a

let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} = line_right l (Question_spec.reply l)
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} = line_right l a; line_right l b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  line_right l a; Question_spec.reply_def l; Cell_spec.refuse_def 2Z; match Reading.question_in l with Nothing -> () | Question q -> Question_spec.answered_def q; Cell_spec.refuse_def (Question_spec.refusal q)

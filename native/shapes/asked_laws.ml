(* Which question the numbers of a line ask, if any, and what the second statement says for them. *)
open Bigint
open Shape_spec
open Map_spec
open Meet_spec
open Census_spec
open Question_spec

(* Vox takes a question that can be missing in a statement only after a statement about a question itself. *)
let (itself @ total) (q : question) : {u : unit | q === q} = ()

(* The question that is written down as these numbers, if there is one. [asked_is] and [asked_only] settle it: it is a question that is written so, and
   there is no other one, and none at all where this says so. *)
let[@def] question_in (v : t list) : question option = Reading.read v
let (asked_is @ total) (v : t list) : {u : unit | match question_in v with None -> true | Some q -> Asked_spec.asked q === v && Asked_spec.in_unicode q} = question_in_def v; match Reading.read v with None -> () | Some _ -> ()
let (asked_only @ total) (q : {q : question | Asked_spec.in_unicode q}) : {u : unit | question_in (Asked_spec.asked q) === Some q} = question_in_def (Asked_spec.asked q); Reading.read_back q

(* What is given out for the numbers of a line: 2 when they are no question. *)
let[@def] said_for (v : t list) : t list = match question_in v with None -> [ 2Z ] | Some q -> Plain_lists.said q
let (reply_told @ total) (l : t list option) : {u : unit | Reading.reply l === (match l with None -> [ 1Z ] | Some v -> said_for v) && (match Reading.reply l with [] -> false | _ -> true)} =
  Reading.reply_def l; match l with None -> () | Some v -> said_for_def v; question_in_def v; (match Reading.read v with None -> () | Some q -> Groups_laws.question_told q)

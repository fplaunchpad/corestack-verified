(* The answer of question_spec.ml is right for every line, and no other list of values is. The names are those that native/watershed_texts asks for. *)
open Bigint
open Word_spec
open Frac_spec
open Plain
open Common_plain
open Crop_form
open Plain_crop
open Date_laws
open Kind_laws
open Rule_plain

(* What the figures of a question that is not refused stand on. *)
let rec (centres_told @ total) (q : crop) (l : {l : one_centre list | Crop_spec.all_long (dates_on q q.first) l && Crop_spec.centres_there l}) : {u : unit | centres_good q l} =
  Crop_spec.all_long_def (dates_on q q.first) l; Crop_spec.centres_there_def l; centres_good_def q l; match l with [] -> () | _ :: r -> centres_told q r
let (good_is @ total) (q : {q : crop | Crop_spec.is_even q && Crop_spec.refusal q = 0Z}) : {u : unit | is_good q && centres_good q q.centres} =
  let c = chain_of q in chain_of_def q; Crop_spec.refusal_def q; Crop_spec.is_even_def q; Refusal_laws.dates_counted q; Refusal_laws.images_refused q; is_good_def q; In_fits.Near_laws.scale_is q.by; In_fits.Near_laws.scale_is q.far_by; centres_told q q.centres

let (answer_right @ total) (q : crop) : {u : unit | right_for q (Question_spec.answer q)} =
  let a = Question_spec.answer q in Question_spec.answer_def q; right_for_def q a; Refusal_laws.even_is q; Refusal_laws.refusal_is q; ends_right_def (not (no_question q)) (checks q) (says q a) a; Common_laws.alone_told 2Z;
  if not (Crop_spec.is_even q) then ()
  else begin let why = Crop_spec.refusal q in Common_laws.alone_told why; if why <> 0Z then () else begin good_is q; figures_told q; Common_laws.begins_told (Crop_spec.figures q) end end
let (answer_one @ total) (q : crop) (a : {a : t option list | right_for q a}) (b : {b : t option list | right_for q b}) : {u : unit | a === b} =
  right_for_def q a; right_for_def q b; Refusal_laws.even_is q; Refusal_laws.refusal_is q;
  Common_laws.ends_one (not (no_question q)) (checks q) a b (says q a) (says q b) (fun _ -> good_is q; Window_laws.first_same a b; (match a, b with v :: r, w :: s -> gives_def a 0Z 0Z; gives_def b 0Z 0Z; out_def a 0Z; out_def b 0Z; figures_one q r s | _ -> ()))

let (reply_is_right @ total) (l : word list) : {u : unit | right l (Question_spec.reply l)} =
  let a = Question_spec.reply l in Question_spec.reply_def l; right_def l a; match crop_in l with None -> Common_laws.alone_told 2Z | Some q -> answer_right q
let (one_answer @ total) (l : word list) (a : {a : t option list | right l a}) (b : {b : t option list | right l b}) : {u : unit | a === b} =
  right_def l a; right_def l b; match crop_in l with None -> Common_laws.alone_one 2Z a b | Some q -> answer_one q a b
(* A right answer has a value at least. *)
let (never_empty @ total) (l : word list) (a : {a : t option list | right l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_def l a; match crop_in l with None -> alone_def a 2Z; size_def a | Some q -> right_for_def q a; Common_laws.ends_some (not (no_question q)) (checks q) (says q a) a

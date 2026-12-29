(* Both statements give the same for every question, and which question the numbers of a line ask. *)
open Bigint
open Basic_spec
open Question_spec
open Plain_said

let (question_self @ total) (q : question) : {u : unit | q === q} = ()
let (refused_same @ total) (q : {q : question | Asked_spec.is_question q}) : {u : unit | Plain.first_reason (reasons q) === refusal q} =
  reasons_def q; refusal_def q; Asked_spec.is_question_def q;
  match q with
  | Cells g -> Left_laws.grid_refused g
  | Crops (over, crops, cells) -> Land_laws.crops_refused over crops cells
  | Tables j -> Twice_laws.joining_refused j
  | Pixel (a, b, d, e) -> Small_laws.pixel_refused a b d e
  | Years (_, _, years, pixels) -> Years_laws.years_refused years pixels
  | Soil (wanted, l, m) -> Land_laws.soil_refused wanted l m
  | Greenness g -> Series_laws.green_refused g
  | Fires (years, least_days, l) -> Series_laws.fires_refused years least_days l
  | Profile text -> Profile_laws.profile_refused text
  | Dry c -> Small_laws.dry_refused c
  | Slope x -> Small_laws.slope_refused x
let (answered_same @ total) (q : {q : question | Asked_spec.is_question q && refusal q === []}) : {u : unit | figures q === answer q} =
  figures_def q; answer_def q; refusal_def q; Asked_spec.is_question_def q;
  match q with
  | Cells g -> cells_refusal_def g; from_to_def 1Z g.side 1_000_000_000_000_000Z; Left_laws.grid_told g.by_parts g.fill g.side g.least_part g.land_
  | Crops (over, crops, cells) -> crops_refusal_def over crops cells; Land_laws.crops_told over crops cells
  | Tables j -> tables_refusal_def j; Join_laws.join_told j.outer j.latest j.first_table j.others
  | Pixel (a, b, d, e) -> Small_laws.pixel_told a b d e
  | Years (skip, tie, years, pixels) -> years_refusal_def years pixels; Years_laws.years_told skip tie pixels
  | Soil (wanted, l, m) -> soil_refusal_def wanted l m; Land_laws.soil_told wanted l m
  | Greenness g -> green_refusal_def g; Series_laws.green_told g.closed g.first_day g.last_day g.drop g.dates
  | Fires (years, least_days, l) -> fires_refusal_def years least_days l; from_to_def 1Z years 60Z; Series_laws.fires_told years least_days l
  | Profile text -> Cuts_laws.profile_told text
  | Dry c -> dry_refusal_def c; Small_laws.dry_told c
  | Slope x -> slope_refusal_def x; Small_laws.slope_told x
(* What is given out for a question: the reason, or 0 and the answer. *)
let (question_told @ total) (q : {q : question | Asked_spec.is_question q}) : {u : unit | said q === (match refusal q with [] -> 0Z :: answer q | why -> why)} =
  said_def q; refused_same q; match refusal q with [] -> answered_same q | _ -> ()

(* {1 The question of a line} *)

(* The question that is written down as these numbers, if there is one. [asked_is] and [asked_only] settle it: it is a question that is written so, and
   there is no other one, and none at all where this says so. *)
let[@def] question_in (v : t list) : question option = Reading.read v
let (asked_is @ total) (v : t list) : {u : unit | match question_in v with None -> true | Some q -> Asked_spec.asked q === v && Asked_spec.is_question q} = question_in_def v; match Reading.read v with None -> () | Some _ -> ()
let (asked_only @ total) (q : {q : question | Asked_spec.is_question q}) : {u : unit | question_in (Asked_spec.asked q) === Some q} = question_in_def (Asked_spec.asked q); Reading.read_back q

(* What is given out for the numbers of a line: 2 when they are no question. *)
let[@def] said_for (v : t list) : t list = match question_in v with None -> [ 2Z ] | Some q -> said q
let (reply_told @ total) (l : t list option) : {u : unit | Reading.reply l === (match l with None -> [ 1Z ] | Some v -> said_for v) && (match Reading.reply l with [] -> false | _ -> true)} =
  Reading.reply_def l; match l with None -> () | Some v -> said_for_def v; question_in_def v; (match Reading.read v with None -> () | Some q -> question_told q)

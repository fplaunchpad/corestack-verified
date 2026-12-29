(* Section 17: the answer of entry_spec.ml is right for every entry, and no other list of values is. *)
open Bigint
open Word_spec
open Plain
open Entry_plain
open Place_laws

let (alone_one @ total) (why : t) (a : {a : t option list | alone a why}) (b : {b : t option list | alone b why}) : {u : unit | a === b} =
  alone_def a why; alone_def b why; same_before_def a b 0Z; one_more a b 0Z why; same_list a b
(* The four cases of [settled] have one answer each, and so has the fifth when its figures have. *)
let (settled_one @ total) (question : bool) (argument : bool) (length : bool) (range : bool) (a : t option list) (b : t option list) (in_a : bool)
    (in_b : {in_b : bool | settled question argument length range in_a a && settled question argument length range in_b b})
    (figures : {u : unit | question && not argument && not length && not range && gives a 0Z 0Z && in_a && gives b 0Z 0Z && in_b} -> {u : unit | a === b}) : {u : unit | a === b} =
  settled_def question argument length range in_a a; settled_def question argument length range in_b b;
  if not question then alone_one 2Z a b else if argument then alone_one 11Z a b else if length then alone_one 12Z a b else if range then alone_one 13Z a b else figures ()
(* A right answer has a value at least. *)
let (not_empty @ total) (question : bool) (argument : bool) (length : bool) (range : bool) (says : bool) : {u : unit | not (settled question argument length range says []) && not (alone [] 2Z)} =
  let none (i : t) : {u : unit | not (gives [] i 0Z)} = gives_def [] i 0Z; out_def [] i in none 0Z; size_def []; settled_def question argument length range says []; alone_def [] 2Z; alone_def [] 11Z; alone_def [] 12Z; alone_def [] 13Z

let (entry_told @ total) (l : word list) : {u : unit | right_entry (number_at l 1Z) l (Entry_spec.entry_reply l)} =
  let e = number_at l 1Z in let a = Entry_spec.entry_reply l in Entry_spec.entry_reply_def l; right_entry_def e l a; answer_is a; word_is l 1Z; word_at_def l 1Z;
  match l with
  | [] -> ()
  | _ :: r -> word_at_def r 0Z;
    if e = 297Z then begin Rain_laws.rain_told l; Rain_spec.rain_reply_def l end
    else if e = 298Z then begin Apart_laws.apart_told l; Apart_spec.apart_reply_def l end
    else if e = 300Z then begin Advice_laws.advice_told l; Advice_spec.advice_reply_def l end
    else if e = 304Z then begin Crops_laws.crops_told l; Crops_spec.crops_reply_def l end
    else if e = 305Z then begin Bodies_laws.bodies_told l; Bodies_spec.bodies_reply_def l end
    else if e = 306Z then begin Surface_laws.surface_told l; Surface_spec.surface_reply_def l end
    else if e = 307Z then begin Ground_laws.ground_told l; Ground_spec.ground_reply_def l end
    else if e = 308Z then begin Seasons_laws.seasons_told l; Seasons_spec.seasons_reply_def l end
    else if e = 311Z then begin Stress_laws.stress_told l; Stress_spec.stress_reply_def l end
    else if e = 312Z then begin Weighted_laws.weighted_told l; Weighted_spec.weighted_reply_def l end
    else if e = 313Z then begin Landform_laws.landform_told l; Landform_spec.landform_reply_def l end
    else if e = 316Z then begin Risk_laws.risk_told l; Risk_spec.risk_reply_def l end
    else ()
let (entry_one @ total) (e : t) (l : word list) (a : {a : t option list | right_entry e l a}) (b : {b : t option list | right_entry e l b}) : {u : unit | a === b} =
  right_entry_def e l a; right_entry_def e l b;
  if e = 297Z then settled_one (Grid_plain.grid_question l 9Z 0Z 1Z) (Rain_plain.rain_argument l) (Grid_plain.yearly_size l) (Rain_plain.rain_range l) a b (Rain_plain.rain_says l a) (Rain_plain.rain_says l b) (fun _ -> Rain_laws.rain_one l a b)
  else if e = 298Z then settled_one (Grid_plain.grid_question l 8Z 6Z 0Z) (Apart_plain.apart_argument l) (Grid_plain.once_size l) (Apart_plain.apart_range l) a b (Apart_plain.apart_says l a) (Apart_plain.apart_says l b) (fun _ -> Apart_laws.apart_one l a b)
  else if e = 300Z then settled_one (Grid_plain.grid_question l 8Z 7Z 0Z) (Advice_plain.advice_argument l) (Grid_plain.once_size l) (Advice_plain.advice_range l) a b (Advice_plain.advice_says l a) (Advice_plain.advice_says l b) (fun _ -> Advice_laws.advice_one l a b)
  else if e = 304Z then settled_one (Grid_plain.grid_question l 9Z 1Z 3Z) (Crops_plain.crops_argument l) (Grid_plain.yearly_size l) (Crops_plain.crops_range l) a b (Crops_plain.crops_says l a) (Crops_plain.crops_says l b) (fun _ -> Crops_laws.crops_one l a b)
  else if e = 305Z then settled_one (Grid_plain.grid_question l 7Z 1Z 1Z) (Bodies_plain.bodies_argument l) (Grid_plain.yearly_size l) (Bodies_plain.bodies_range l) a b (Bodies_plain.bodies_says l a) (Bodies_plain.bodies_says l b) (fun _ -> Bodies_laws.bodies_one l a b)
  else if e = 306Z then settled_one (Grid_plain.grid_question l 11Z 1Z 6Z) (Surface_plain.surface_argument l) (Grid_plain.yearly_size l) (Surface_plain.surface_range l) a b (Surface_plain.surface_says l a) (Surface_plain.surface_says l b) (fun _ -> Surface_laws.surface_one l a b)
  else if e = 307Z then settled_one (Grid_plain.grid_question l 9Z 0Z 1Z) (Ground_plain.ground_argument l) (Grid_plain.yearly_size l) (Ground_plain.ground_range l) a b (Ground_plain.ground_says l a) (Ground_plain.ground_says l b) (fun _ -> Ground_laws.ground_one l a b)
  else if e = 308Z then settled_one (Grid_plain.grid_question l 8Z 0Z 7Z) (Seasons_plain.seasons_argument l) (Grid_plain.yearly_size l) (Seasons_plain.seasons_range l 8Z (amount l)) a b (Seasons_plain.seasons_says l a) (Seasons_plain.seasons_says l b) (fun _ -> Seasons_laws.seasons_one l a b)
  else if e = 311Z then settled_one (Stress_plain.stress_question l) (Stress_plain.stress_argument l) (Stress_plain.stress_wrong_size l) (Stress_plain.stress_range l) a b (Stress_plain.stress_says l a) (Stress_plain.stress_says l b) (fun _ -> Stress_laws.stress_one l a b)
  else if e = 312Z then settled_one (Grid_plain.grid_question l 6Z 0Z 3Z) (Weighted_plain.weighted_argument l) (Grid_plain.yearly_size l) (Weighted_plain.weighted_range l) a b (Weighted_plain.weighted_says l a) (Weighted_plain.weighted_says l b) (fun _ -> Weighted_laws.weighted_one l a b)
  else if e = 313Z then settled_one (Grid_plain.grid_question l 6Z 7Z 0Z) (Landform_plain.landform_argument l) (Grid_plain.once_size l) (Landform_plain.landform_range l) a b (Landform_plain.landform_says l a) (Landform_plain.landform_says l b) (fun _ -> Landform_laws.landform_one l a b)
  else if e = 316Z then settled_one (Grid_plain.grid_question l 9Z 1Z 2Z) (Risk_plain.risk_argument l) (Grid_plain.yearly_size l) (Risk_plain.risk_range l) a b (Risk_plain.risk_says l a) (Risk_plain.risk_says l b) (fun _ -> Risk_laws.risk_one l a b)
  else alone_one 2Z a b
let (entry_not_empty @ total) (e : t) (l : word list) (a : {a : t option list | right_entry e l a}) : {u : unit | match a with [] -> false | _ :: _ -> true} =
  right_entry_def e l a;
  match a with _ :: _ -> () | [] ->
    not_empty true true true true true;
    not_empty (Grid_plain.grid_question l 9Z 0Z 1Z) (Rain_plain.rain_argument l) (Grid_plain.yearly_size l) (Rain_plain.rain_range l) (Rain_plain.rain_says l a);
    not_empty (Grid_plain.grid_question l 8Z 6Z 0Z) (Apart_plain.apart_argument l) (Grid_plain.once_size l) (Apart_plain.apart_range l) (Apart_plain.apart_says l a);
    not_empty (Grid_plain.grid_question l 8Z 7Z 0Z) (Advice_plain.advice_argument l) (Grid_plain.once_size l) (Advice_plain.advice_range l) (Advice_plain.advice_says l a);
    not_empty (Grid_plain.grid_question l 9Z 1Z 3Z) (Crops_plain.crops_argument l) (Grid_plain.yearly_size l) (Crops_plain.crops_range l) (Crops_plain.crops_says l a);
    not_empty (Grid_plain.grid_question l 7Z 1Z 1Z) (Bodies_plain.bodies_argument l) (Grid_plain.yearly_size l) (Bodies_plain.bodies_range l) (Bodies_plain.bodies_says l a);
    not_empty (Grid_plain.grid_question l 11Z 1Z 6Z) (Surface_plain.surface_argument l) (Grid_plain.yearly_size l) (Surface_plain.surface_range l) (Surface_plain.surface_says l a);
    not_empty (Grid_plain.grid_question l 9Z 0Z 1Z) (Ground_plain.ground_argument l) (Grid_plain.yearly_size l) (Ground_plain.ground_range l) (Ground_plain.ground_says l a);
    not_empty (Grid_plain.grid_question l 8Z 0Z 7Z) (Seasons_plain.seasons_argument l) (Grid_plain.yearly_size l) (Seasons_plain.seasons_range l 8Z (amount l)) (Seasons_plain.seasons_says l a);
    not_empty (Stress_plain.stress_question l) (Stress_plain.stress_argument l) (Stress_plain.stress_wrong_size l) (Stress_plain.stress_range l) (Stress_plain.stress_says l a);
    not_empty (Grid_plain.grid_question l 6Z 0Z 3Z) (Weighted_plain.weighted_argument l) (Grid_plain.yearly_size l) (Weighted_plain.weighted_range l) (Weighted_plain.weighted_says l a);
    not_empty (Grid_plain.grid_question l 6Z 7Z 0Z) (Landform_plain.landform_argument l) (Grid_plain.once_size l) (Landform_plain.landform_range l) (Landform_plain.landform_says l a);
    not_empty (Grid_plain.grid_question l 9Z 1Z 2Z) (Risk_plain.risk_argument l) (Grid_plain.yearly_size l) (Risk_plain.risk_range l) (Risk_plain.risk_says l a)

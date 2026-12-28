(* The keys of all items are within the range of the tree of picks.ml. *)
open Bigint
open Crop_spec
open Question_spec
open Picks

let rec (shapes_fit @ total) (cut : bool) (drop : bool) (l : {l : shape list | farms_right l}) : {o : unit | all_fit (shape_items cut drop l)} =
  farms_right_def l; shape_items_def cut drop l; all_fit_def (shape_items cut drop l); no_key_def (); match l with [] -> () | r :: rest -> shape_item_def cut drop r; shapes_fit cut drop rest
let rec (year_within @ total) (shift : t) (start : t) (stop : t) (y : t) (last : {z : t | y <= z}) : {o : unit | let s = season_from shift start stop y last in y <= s.year && s.year <= last} =
  season_from_def shift start stop y last; if y < last then year_within shift start stop (y + 1Z) last else ()
[@@decreases last - y]
let rec (predictions_fit @ total) (first : first) (shift : t) (l : {l : prediction list | fields_right l}) : {o : unit | all_fit (prediction_items first shift l)} =
  fields_right_def l; prediction_items_def first shift l; all_fit_def (prediction_items first shift l); no_key_def ();
  match l with [] -> () | p :: rest ->
    usable_def p; let s = season_of shift p.from p.upto in season_of_def shift p.from p.upto; year_within shift p.from p.upto 1899Z 2099Z; prediction_item_def first shift p s; predictions_fit first shift rest

(* Both statements say the same median. *)
open Bigint
open Frac_spec
open Order_laws
open Plain_middle

let (front_is @ total) (v : frac) (w : frac) : {u : unit | in_front_of v w === before v w} = in_front_of_def v w; smaller_value_def v w; same_value_def v w; before_def v w
let rec (counts_are @ total) (w : frac) (l : frac list) : {u : unit | in_front w l = before_many w l && at_back w l = behind_many w l && size_of l = many l} =
  in_front_def w l; at_back_def w l; size_of_def l; before_many_def w l; behind_many_def w l; many_def l;
  match l with [] -> () | v :: r -> counts_are w r; front_is v w; front_is w v; Plain.flag_def (in_front_of v w); Plain.flag_def (in_front_of w v)
let (place_is @ total) (l : frac list) (j : t) (w : frac) : {u : unit | has_place l j w === ranked l j w} = has_place_def l j w; ranked_def l j w; counts_are w l
(* When one fraction of the list has the place, the search finds one. *)
let rec (search @ total) (all : frac list) (j : t) (l : {l : frac list | all_up l}) (y : {y : frac | has_place all j y && holds y l}) : {u : unit | let w = at_place all j l in has_place all j w && is_up w} =
  at_place_def all j l; holds_def y l; all_up_def l; match l with [] -> () | v :: r -> if has_place all j v then () else search all j r y
let (at_place_is @ total) (l : {l : frac list | all_up l}) (j : {j : t | 1Z <= j && j <= many l}) : {u : unit | at_place l j l === number (in_order l) j} =
  let y = number (in_order l) j in place_is_rank l j; place_is l j y; search l j l y; let w = at_place l j l in place_is l j w; one_ranked l j w y
let (halves @ total) (k : {k : t | 1Z <= k}) : {u : unit | let i = (k + 1Z) / 2Z in let j = k / 2Z + 1Z in (i = j) === (k mod 2Z = 1Z) && 1Z <= i && i <= k && (i = j || (i = k / 2Z && j <= k))} = ()
let (centre_is @ total) (l : {l : frac list | all_up l && (match l with [] -> false | _ :: _ -> true)}) : {u : unit | centre l === middle l} =
  centre_def l; middle_def l; many_up l; counts_are (whole 0Z) l; let k = many l in halves k; let s = in_order l in middle_in_def s k; let i = (k + 1Z) / 2Z in let j = k / 2Z + 1Z in
  at_place_is l i; if i = j then () else begin at_place_is l j; mean_of_def (number s i) (number s j) end
(* Two lists in which as many stand before and behind every fraction have one median. *)
let (middle_same @ total) (l : {l : frac list | all_up l && (match l with [] -> false | _ :: _ -> true)}) (m : {m : frac list | all_up m && many m = many l})
    (same : (y : frac) -> {u : unit | before_many y l = before_many y m && behind_many y l = behind_many y m}) : {u : unit | middle l === middle m} =
  middle_def l; middle_def m; let k = many l in many_up l; let s = in_order l in let r = in_order m in middle_in_def s k; middle_in_def r k; let h = k / 2Z in halves k;
  let one (j : {j : t | 1Z <= j && j <= many l}) : {u : unit | number (in_order l) j === number (in_order m) j} = (let x = number (in_order l) j in let y = number (in_order m) j in
    place_is_rank l j; place_is_rank m j; same y; ranked_def l j y; ranked_def m j y; one_ranked l j x y) in
  if k mod 2Z = 1Z then one (h + 1Z) else begin one h; one (h + 1Z) end

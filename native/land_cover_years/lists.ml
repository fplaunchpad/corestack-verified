(* Facts about lists of years. *)
open Years_spec
open Corrected

(* The years from year [t] on. *)
let[@def] rec from (l : int list) (t : int) : int list =
  if t <= 1 then l else match l with [] -> [] | _ :: later -> from later (t - 1)

let rec (size_range @ total) (l : int list) : {u : unit | 0 <= size l && size l <= 41 && (size l = 0) = (match l with [] -> true | _ -> false)} =
  size_def l; match l with [] -> () | _ :: later -> size_range later

(* The first of the years from [t] on is year [t], and the others are those from [t + 1] on. There
   is none exactly when [t] is above the number of years. *)
let rec (from_is @ total) (l : int list) (t : {t : int | 1 <= t && t <= 41}) :
    {u : unit | match from l t with
      | [] -> size l < t && year l t = 0
      | v :: later -> t <= size l && year l t = v && later === from l (t + 1)} =
  from_def l t; from_def l (t + 1); year_def l t; size_def l; size_range l;
  match l with [] -> () | _ :: later -> from_def later t; size_range later; if t = 1 then from_def later 1 else from_is later (t - 1)

let (from_start @ total) (l : int list) : {u : unit | from l 1 === l} = from_def l 1

(* Outside the years there is 0. *)
let rec (outside @ total) (l : int list) (t : int) : {u : unit | year l t = 0 || (0 < t && t <= size l) || 40 < size l} =
  year_def l t; size_def l; size_range l;
  match l with [] -> () | _ :: later -> size_range later; outside later (t - 1)

let rec (good_years @ total) (l : {l : int list | classes_good l}) (t : int) : {u : unit | is_class (year l t)} =
  year_def l t; classes_good_def l; is_class_def (year l t);
  match l with [] -> () | c :: later -> if t = 1 then () else good_years later (t - 1)

let rec (good_crops @ total) (l : {l : int list | crops_good l}) (t : int) : {u : unit | year l t = 0 || is_crop (year l t)} =
  year_def l t; crops_good_def l;
  match l with [] -> () | c :: later -> if t = 1 then () else good_crops later (t - 1)

let (six_years @ total) (l : {l : int list | 6 <= size l}) : {u : unit | match l with _ :: _ :: _ :: _ :: _ :: _ :: _ -> true | _ -> false} =
  let (next @ total) (l : int list) : {u : unit | match l with [] -> size l = 0 | _ :: later -> size l <= size later + 1} =
    size_def l; match l with [] -> () | _ :: later -> size_range later in
  next l;
  match l with [] -> () | _ :: l1 -> next l1;
  match l1 with [] -> () | _ :: l2 -> next l2;
  match l2 with [] -> () | _ :: l3 -> next l3;
  match l3 with [] -> () | _ :: l4 -> next l4;
  match l4 with [] -> () | _ :: l5 -> next l5

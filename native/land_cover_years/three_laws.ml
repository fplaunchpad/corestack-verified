(* Part B: the two wordings are the same, what is refused, and which kinds can appear. *)
open Years_spec
open Three_spec
open Lists

type years = {n : int | 3 <= n && n <= 40}

(* {1 Lists} *)

let rec (put_is @ total) (l : {l : int list | size l <= 40}) (t : {t : int | 1 <= t}) (v : int) (u : int) :
    {x : unit | size (put l t v) = size l && year (put l t v) u = (if u = t && t <= size l then v else year l u)} =
  put_def l t v; size_def l; size_def (put l t v); year_def l u; year_def (put l t v) u; size_range l;
  match l with
  | [] -> ()
  | _ :: later -> size_range later; if t = 1 then () else put_is later (t - 1) v (u - 1)

let rec (same_list @ total) (a : {l : int list | size l <= 40}) (b : {l : int list | size l = size a})
    (same : ((t : {t : int | 1 <= t && t <= size a}) -> {x : unit | year a t = year b t}) @ total) : {x : unit | a === b} =
  size_def a; size_def b; size_range a; size_range b;
  match a, b with
  | _ :: c, _ :: d ->
    size_range c; size_range d; year_def a 1; year_def b 1; same 1;
    same_list c d (fun t -> same (t + 1); year_def a (t + 1); year_def b (t + 1))
  | _ -> ()

let[@def transparent] good (c : int) = is_class c && c <> 13

let rec (good_3 @ total) (l : {l : int list | classes_3_good l}) (t : int) : {x : unit | good (year l t)} =
  year_def l t; classes_3_good_def l; is_class_def 0;
  match l with [] -> () | _ :: later -> if t = 1 then () else good_3 later (t - 1)

(* {1 Step 1} *)

let rec (filled_is @ total) (y : int list) (n : years) (t : {t : int | 1 <= t && t < n}) :
    {x : unit | filled y n t = (if t = 1 || year y t <> 0 then year y t else if year y (t - 1) = 0 || year y (t + 1) = 0 then 0 else if t = 2 then year y 3 else year y (t - 1))} =
  filled_def y n t; if t = 1 then () else filled_is y n (t - 1)
[@@decreases let t : int = t in t]

let (gap_is @ total) (y : int list) (n : years) (t : {t : int | 1 <= t && t <= n}) : {x : unit | no_gap y n t = Plain_three.gap_filled y n t} =
  no_gap_def y n t; Plain_three.gap_filled_def y n t; filled_def y n n; filled_is y n 1; filled_is y n 2; filled_is y n (n - 1);
  Agree.nth_is y t; Agree.nth_is y 2; Agree.nth_is y 3; Agree.nth_is y (n - 1); Agree.nth_is y (t + 1);
  if t < n then filled_is y n t else (); if 1 < t then Agree.nth_is y (t - 1) else ()

let rec (gaps_are @ total) (y : int list) (n : years) (t : {t : int | 1 <= t && t <= n + 1}) :
    {x : unit | without_gaps y n t === Plain_three.gaps_filled y n t && size (without_gaps y n t) = n - t + 1} =
  without_gaps_def y n t; Plain_three.gaps_filled_def y n t; size_def (without_gaps y n t);
  if t <= n then begin gap_is y n t; gaps_are y n (t + 1) end else ()
[@@decreases let n : int = n in let t : int = t in n - t + 1]

let rec (gaps_good @ total) (y : {l : int list | classes_3_good l}) (n : years) (t : {t : int | 1 <= t && t <= n + 1}) : {x : unit | classes_3_good (without_gaps y n t)} =
  without_gaps_def y n t; classes_3_good_def (without_gaps y n t);
  if t <= n then begin
    gap_is y n t; Plain_three.gap_filled_def y n t; Agree.nth_is y t; Agree.nth_is y 2; Agree.nth_is y 3; Agree.nth_is y (n - 1);
    good_3 y t; good_3 y 2; good_3 y 3; good_3 y (n - 1); good_3 y (t - 1); is_class_def 0; if 1 < t then Agree.nth_is y (t - 1) else ();
    gaps_good y n (t + 1)
  end else ()
[@@decreases let n : int = n in let t : int = t in n - t + 1]

(* {1 Step 2} *)

let[@def] visit (g : args) (all : bool) (l : int list) (crop : int list) (n : int) (t : int) : int list =
  if odd g l n t && applies all l t then change g l crop n t else l

let (kind_group @ total) (l : {l : int list | classes_3_good l}) (t : {t : int | 1 <= t}) :
    {x : unit | Plain.group (year l t) = kind (year l t) && Plain.nth l (t - 1) = year l t} =
  good_3 l t; Agree.group_is (year l t); Agree.nth_is l t

let (to_crop_is @ total) (l : {l : int list | size l <= 40}) (crop : int list) (t : {t : int | 1 <= t}) (u : int) :
    {x : unit | size (to_crop l crop t) = size l && year (to_crop l crop t) u = (if u = t && t <= size l && year crop t <> 0 then year crop t else year l u)} =
  to_crop_def l crop t; put_is l t (year crop t) u

let (odd_is @ total) (g : args) (l : {l : int list | classes_3_good l}) (n : years) (t : {t : int | 2 <= t && t < n}) :
    {x : unit | odd g l n t = Plain_three.is_odd g (Plain.group (Plain.nth l (t - 2))) (Plain.group (Plain.nth l (t - 1))) (Plain.group (Plain.nth l t))} =
  kind_group l (t - 1); kind_group l t; kind_group l (t + 1); odd_def g l n t; in_table_def g (kind (year l (t - 1))) (kind (year l t));
  Plain_three.is_odd_def g (kind (year l (t - 1))) (kind (year l t)) (kind (year l (t + 1)))

(* One visit, year by year. *)
let (visit_is @ total) (g : {g : args | args_good g}) (all : bool) (l : {l : int list | classes_3_good l}) (crop : int list) (n : {n : years | n = size l}) (t : int) (u : {u : int | 1 <= u && u <= n}) :
    {x : unit | size (visit g all l crop n t) = n && year (visit g all l crop n t) u = Plain_three.after g all l crop n t u} =
  args_good_def g; visit_def g all l crop n t; odd_def g l n t; Plain_three.after_def g all l crop n t u; Agree.nth_is l u;
  if t < 2 || n <= t then ()
  else begin
    odd_is g l n t; kind_group l (t - 1); kind_group l t; kind_group l (t + 1); applies_def all l t; change_def g l crop n t;
    in_table_def g (kind (year l (t - 1))) (kind (year l t));
    let a = kind (year l (t - 1)) in
    put_is l t 1 u; put_is l t 7 u; put_is l t a u; put_is l t (year l (t - 1)) u;
    to_crop_is l crop t u;
    let l1 = to_crop l crop (t - 1) in to_crop_is l crop (t - 1) u;
    let l2 = to_crop l1 crop t in to_crop_is l1 crop t u; to_crop_is l2 crop (t + 1) u;
    Plain_three.crop_or_def l crop u; Plain_three.crop_or_def l crop t; Agree.nth_is crop u; Agree.nth_is crop t; Agree.nth_is l t;
    (if 2 < t then Agree.nth_is l (t - 2) else ()); Agree.nth_is l (t + 2)
  end

let rec (after_at @ total) (g : args) (all : bool) (l : int list) (crop : int list) (n : years) (t : int) (from : {f : int | 1 <= f && f <= n + 1}) (u : {u : int | from <= u && u <= n + 1}) :
    {x : unit | size (Plain_three.all_after g all l crop n t from) = n - from + 1 && (n < u || year (Plain_three.all_after g all l crop n t from) (u - from + 1) = Plain_three.after g all l crop n t u)} =
  Plain_three.all_after_def g all l crop n t from; let o = Plain_three.all_after g all l crop n t from in size_def o; year_def o (u - from + 1);
  if n < from then () else if u = from then after_at g all l crop n t (from + 1) (n + 1) else after_at g all l crop n t (from + 1) u
[@@decreases let n : int = n in let from : int = from in n - from + 1]

(* [visit] is the list of all years after it. *)
let (visit_all @ total) (g : {g : args | args_good g}) (all : bool) (l : {l : int list | classes_3_good l}) (crop : int list) (n : {n : years | n = size l}) (t : int) :
    {x : unit | visit g all l crop n t === Plain_three.all_after g all l crop n t 1 && size (visit g all l crop n t) = n} =
  visit_is g all l crop n t 1; after_at g all l crop n t 1 1;
  same_list (visit g all l crop n t) (Plain_three.all_after g all l crop n t 1) (fun u -> visit_is g all l crop n t u; after_at g all l crop n t 1 u)

(* {1 Which classes can appear} *)

(* Some year of [y] has the kind [k]. *)
let[@def] rec has_kind (y : int list) (k : int) = match y with [] -> false | c :: later -> kind c = k || has_kind later k

(* Every class of [l] is a class of version 3, and its kind is one of [y], or barren when [barren]. *)
let[@def] rec from_kinds (y : int list) (barren : bool) (l : int list) =
  match l with [] -> true | c :: later -> is_class c && c <> 13 && (has_kind y (kind c) || (barren && c = 7)) && from_kinds y barren later

let[@def transparent] fits (y : int list) (barren : bool) (c : int) = is_class c && c <> 13 && (has_kind y (kind c) || (barren && c = 7))

let rec (fits_at @ total) (y : int list) (barren : bool) (l : {l : int list | from_kinds y barren l}) (t : {t : int | 1 <= t}) :
    {x : unit | classes_3_good l && (year l t = 0 || fits y barren (year l t)) && (size l < t || 40 < size l || fits y barren (year l t))} =
  from_kinds_def y barren l; classes_3_good_def l; year_def l t; size_def l; size_range l;
  match l with [] -> () | _ :: later -> size_range later; if t = 1 then fits_at y barren later 1 else fits_at y barren later (t - 1)


let rec (fits_all @ total) (y : int list) (barren : bool) (l : {l : int list | size l <= 40})
    (each : ((t : {t : int | 1 <= t && t <= size l}) -> {x : unit | fits y barren (year l t)}) @ total) : {x : unit | from_kinds y barren l} =
  from_kinds_def y barren l; size_def l; size_range l;
  match l with
  | [] -> ()
  | _ :: later -> size_range later; year_def l 1; each 1; fits_all y barren later (fun t -> each (t + 1); year_def l (t + 1))

(* A visit keeps it: every change takes the kind of another year, but for barren land in water. *)
let (visit_fits @ total) (y : int list) (g : {g : args | args_good g}) (all : bool) (l : {l : int list | from_kinds y (g.wet = 0) l})
    (crop : {c : int list | Corrected.crops_good c}) (n : {n : years | n = size l}) (t : int) :
    {x : unit | from_kinds y (g.wet = 0) (visit g all l crop n t)} =
  let b = g.wet = 0 in
  fits_at y b l 1; visit_is g all l crop n t 1; args_good_def g;
  fits_all y b (visit g all l crop n t) (fun u ->
    visit_is g all l crop n t u; fits_at y b l u; Plain_three.after_def g all l crop n t u; Agree.nth_is l u;
    if t < 2 || n <= t then () else begin
      fits_at y b l (t - 1); fits_at y b l t; kind_group l (t - 1); kind_group l t; kind_group l (t + 1);
      Plain_three.is_odd_def g (Plain.group (Plain.nth l (t - 2))) (Plain.group (Plain.nth l (t - 1))) (Plain.group (Plain.nth l t));
      Plain_three.crop_or_def l crop u; Plain_three.crop_or_def l crop t; Agree.nth_is crop u; Agree.nth_is crop t; good_crops crop u; good_crops crop t;
      let e = year crop u in let f = year crop t in
      kind_def e; is_crop_def e; is_water_def e; is_class_def e; kind_def f; is_crop_def f; is_water_def f; is_class_def f;
      let v = year l (t - 1) in let w = year l t in
      kind_def v; is_crop_def v; is_water_def v; is_class_def v; kind_def w; is_crop_def w; is_water_def w;
      is_class_def 7; kind_def 7; is_crop_def 7; is_water_def 7; is_class_def 1; kind_def 1; is_crop_def 1; is_water_def 1;
      is_class_def 6; kind_def 6; is_crop_def 6; is_water_def 6; is_class_def 12; kind_def 12; is_crop_def 12; is_water_def 12
    end)

(* {1 Step 3} *)

let (one_visit @ total) (g : args) (all : bool) (l : int list) (crop : int list) (n : int) (last : int) (t : {t : int | 1 <= t && t <= last}) :
    {x : unit | pass g all l crop n last t === pass g all (visit g all l crop n t) crop n last (t + 1)} =
  pass_def g all l crop n last t; visit_def g all l crop n t

(* The pass from year [t] on, when the years before it are done. *)
let rec (pass_is @ total) (y : int list) (g : {g : args | args_good g}) (all : bool) (first : int list) (l : int list) (crop : {c : int list | Corrected.crops_good c})
    (n : {n : years | n = size l && from_kinds y (g.wet = 0) l}) (last : {k : int | k < n})
    (t : {t : int | 2 <= t && t <= n && t <= last + 1 && l === Plain_three.visited g all first crop n (t - 1)}) :
    {x : unit | let o = pass g all l crop n last t in o === Plain_three.visited g all first crop n last && size o = n && from_kinds y (g.wet = 0) o} =
  pass_def g all l crop n last t;
  if t <= last then begin
    one_visit g all l crop n last t; fits_at y (g.wet = 0) l 1; visit_all g all l crop n t; visit_fits y g all l crop n t;
    Plain_three.visited_def g all first crop n t;
    pass_is y g all first (visit g all l crop n t) crop n last (t + 1)
  end else ()
[@@decreases let last : int = last in let t : int = t in if t <= last then last - t + 1 else 0]

let rec (few @ total) (g : args) (l : int list) (n : int) (t : {t : int | 1 <= t && t <= 40}) : {x : unit | 0 <= odd_years g l n t && odd_years g l n t <= t - 1} =
  odd_years_def g l n t; if t < 2 then () else few g l n (t - 1)
[@@decreases let t : int = t in t]

(* The number of odd years, counted from either end. *)
let rec (counted @ total) (g : args) (l : {l : int list | classes_3_good l}) (n : years) (t : {t : int | 2 <= t && t <= n}) :
    {x : unit | odd_years g l n (t - 1) + Plain_three.how_many g l n t = odd_years g l n (n - 1) && 0 <= odd_years g l n (t - 1) && odd_years g l n (t - 1) <= t - 2
      && 0 <= Plain_three.how_many g l n t && Plain_three.how_many g l n t <= n - t} =
  Plain_three.how_many_def g l n t; odd_years_def g l n (t - 1); odd_years_def g l n t;
  few g l n (t - 1);
  if t < n then begin odd_is g l n t; counted g l n (t + 1) end else ()
[@@decreases let n : int = n in let t : int = t in n - t]

let (passes_are @ total) (y : int list) (g : {g : args | args_good g}) (l : int list) (crop : {c : int list | Corrected.crops_good c})
    (n : {n : years | n = size l && from_kinds y (g.wet = 0) l}) :
    {x : unit | let o = three_passes g l crop n in o === Plain_three.corrected_3 g l crop n && size o = n && from_kinds y (g.wet = 0) o} =
  let all = g.third = 1 in let q = odd_years g l n (n - 1) in
  three_passes_def g l crop n; Plain_three.corrected_3_def g l crop n; fits_at y (g.wet = 0) l 1; counted g l n 2; odd_years_def g l n 1;
  Plain_three.visited_def g all l crop n 1; Plain_three.visited_def g false l crop n 1;
  if q = 1 then pass_is y g all l l crop n (n - 1) 2
  else if 2 <= q && q <= n - 4 then begin
    pass_is y g false l l crop n (n - 2) 2;
    let l2 = pass g false l crop n (n - 2) 2 in
    Plain_three.visited_def g all l2 crop n 1; pass_is y g all l2 l2 crop n (n - 1) 2
  end else ()

(* {1 Step 4 and the whole} *)

let (first_is @ total) (y : int list) (barren : bool) (l : {l : int list | from_kinds y barren l && 3 <= size l && size l <= 40}) (crop : {c : int list | Corrected.crops_good c && 3 <= size c}) :
    {x : unit | let o = first_year l crop in o === Plain_three.first_says l crop && size o = size l && from_kinds y barren o} =
  first_year_def l crop; Plain_three.first_says_def l crop; to_crop_def l crop 1; put_def l 1 6; put_def l 1 (year crop 1);
  put_is l 1 6 1; put_is l 1 (year crop 1) 1; from_kinds_def y barren l; from_kinds_def y barren (put l 1 6); from_kinds_def y barren (put l 1 (year crop 1));
  good_crops crop 1; year_def crop 1; size_def crop;
  let e = year crop 1 in kind_def e; is_crop_def e; is_water_def e; is_class_def e; is_class_def 6; kind_def 6; is_crop_def 6; is_water_def 6;
  year_def l 1; year_def l 2; year_def l 3; size_def l; fits_at y barren l 2; fits_at y barren l 3;
  let b = year l 2 in is_crop_def b; is_water_def b; kind_def b; is_crop_def (year l 3);
  match l with [] -> () | _ :: m -> year_def m 1; year_def m 2; size_def m; size_range m; match m with [] -> () | _ :: k -> year_def k 1; size_def k; size_range k

(* The kind of the filled years is one of the raw ones. *)
let rec (has_year @ total) (y : int list) (t : {t : int | 1 <= t}) : {x : unit | year y t = 0 || has_kind y (kind (year y t))} =
  year_def y t; has_kind_def y (kind (year y t)); match y with [] -> () | _ :: later -> if t = 1 then () else has_year later (t - 1)

let rec (has_any @ total) (y : int list) (t : {t : int | 1 <= t && t <= size y}) : {x : unit | has_kind y (kind (year y t))} =
  year_def y t; size_def y; has_kind_def y (kind (year y t)); match y with [] -> () | _ :: later -> size_range later; if t = 1 then () else has_any later (t - 1)

let rec (filled_fits @ total) (y : {l : int list | classes_3_good l}) (barren : bool) (n : {n : years | n = size y}) (t : {t : int | 1 <= t && t <= n + 1}) :
    {x : unit | from_kinds y barren (without_gaps y n t)} =
  without_gaps_def y n t; from_kinds_def y barren (without_gaps y n t);
  if t <= n then begin
    gap_is y n t; Plain_three.gap_filled_def y n t; Agree.nth_is y t; Agree.nth_is y 2; Agree.nth_is y 3; Agree.nth_is y (n - 1);
    good_3 y t; good_3 y 2; good_3 y 3; good_3 y (n - 1); good_3 y (t - 1); has_any y t; has_any y 2; has_any y 3; has_any y (n - 1);
    (if 1 < t then begin Agree.nth_is y (t - 1); has_any y (t - 1) end else ());
    filled_fits y barren n (t + 1)
  end else ()
[@@decreases let n : int = n in let t : int = t in n - t + 1]

let (whole @ total) (g : {g : args | args_good g}) (h : {h : history | history_3_good h}) :
    {x : unit | let o = version_3 g h in
      o === Plain_three.version_3_says g h.y h.crop (size h.y) && size o = size h.y && classes_3_good o && from_kinds h.y (g.wet = 0) o} =
  let n = size h.y in let b = g.wet = 0 in
  history_3_good_def h; version_3_def g h; Plain_three.version_3_says_def g h.y h.crop n;
  let l = without_gaps h.y n 1 in gaps_are h.y n 1; filled_fits h.y b n 1;
  passes_are h.y g l h.crop n; let l2 = three_passes g l h.crop n in first_is h.y b l2 h.crop; fits_at h.y b (first_year l2 h.crop) 1

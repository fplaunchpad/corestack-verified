(* What the contract of the areas of change means: which year, grid, period and class each figure is of. *)
open Outline_spec
open Shared_terrain
open Change_source

(* {1 What is accepted}  Years that follow each other, one grid, and files whose numbers all are what they say. *)
let (accepted_is @ total) (s : {s : source | accepted s}) :
    {u : unit | 0 <= s.a.year && s.b.year = s.a.year + 1 && s.c.year = s.a.year + 2 && s.a.year + 3 <= s.d.year
      && s.e.year = s.d.year + 1 && s.f.year = s.d.year + 2 && s.f.year <= 9999
      && Shared_meaning.grid_says s.a.corner (grid s) && Shared_meaning.region_says s.outline (region s)
      && same_grid s.a s.b && same_grid s.a s.c && same_grid s.a s.d && same_grid s.a s.e && same_grid s.a s.f} =
  accepted_def s; numbers_def s; periods_def s; one_grid_def s; grid_def s; region_def s; good_year_def s.a.year;
  good_year_def s.f.year; Shared_meaning.grid_is s.a.corner; Shared_meaning.region_is s.outline

(* {1 The themes in the names of the published tables} *)

type kind = Built | Water | Trees | Crop_once | Crop_twice | Crop_thrice | Barren | Shrub | Unknown

let[@def] kind_of (value : int) =
  if value = 1 then Built else if value = 2 || value = 3 || value = 4 then Water else if value = 6 || value = 13 then Trees
  else if value = 7 then Barren else if value = 8 || value = 9 then Crop_once else if value = 10 then Crop_twice
  else if value = 11 then Crop_thrice else if value = 12 then Shrub else Unknown

(* The place of a land in the order of its theme. The order decides when three years have three lands. *)
let[@def] order (theme : int) (l : kind) =
  match theme, l with
  | _, Unknown -> 0
  | _, Built -> 1
  | _, Water -> 2
  | (0 | 4 | 5), Trees -> 3
  | 0, (Crop_once | Crop_twice | Crop_thrice) -> 3
  | 0, (Barren | Shrub) -> 4
  | 1, (Crop_once | Crop_twice | Crop_thrice) -> 3
  | 1, Trees -> 4
  | (2 | 3), Trees -> 3
  | (2 | 3), (Crop_once | Crop_twice | Crop_thrice) -> 4
  | (1 | 2 | 3), Barren -> 5
  | (1 | 2 | 3), Shrub -> 6
  | (4 | 5), Barren -> 4
  | 4, Crop_once -> 5
  | 4, Crop_twice -> 6
  | 4, Crop_thrice -> 7
  | 4, Shrub -> 8
  | 5, (Crop_once | Crop_twice | Crop_thrice) -> 5
  | 5, Shrub -> 6
  | _ -> 0

(* The code of a land that became another one, from the names of the columns: bu_bu, w_bu, tr_bu and b_bu for urbanisation,
   and so on.
   0: the theme does not count it. *)
let[@def] became (theme : int) (before : kind) (after : kind) =
  match theme, before, after with
  | 0, Built, Built -> 1
  | 0, Water, Built -> 2
  | 0, (Trees | Crop_once | Crop_twice | Crop_thrice), Built -> 3
  | 0, (Barren | Shrub), Built -> 4
  | 1, (Crop_once | Crop_twice | Crop_thrice), (Crop_once | Crop_twice | Crop_thrice) -> 1
  | 1, (Crop_once | Crop_twice | Crop_thrice), Built -> 2
  | 1, (Crop_once | Crop_twice | Crop_thrice), Barren -> 3
  | 1, (Crop_once | Crop_twice | Crop_thrice), Shrub -> 4
  | 2, Trees, Trees -> 1
  | 2, Trees, Built -> 2
  | 2, Trees, (Crop_once | Crop_twice | Crop_thrice) -> 3
  | 2, Trees, Barren -> 4
  | 2, Trees, Shrub -> 5
  | 3, Trees, Trees -> 1
  | 3, Built, Trees -> 2
  | 3, (Crop_once | Crop_twice | Crop_thrice), Trees -> 3
  | 3, Barren, Trees -> 4
  | 3, Shrub, Trees -> 5
  | 4, Crop_twice, Crop_once -> 1
  | 4, Crop_thrice, Crop_once -> 2
  | 4, Crop_thrice, Crop_twice -> 3
  | 4, Crop_once, Crop_twice -> 4
  | 4, Crop_once, Crop_thrice -> 5
  | 4, Crop_twice, Crop_thrice -> 6
  | 4, Crop_once, Crop_once -> 7
  | 4, Crop_twice, Crop_twice -> 8
  | 4, Crop_thrice, Crop_thrice -> 9
  | 5, Shrub, Shrub -> 1
  | 5, Shrub, (Crop_once | Crop_twice | Crop_thrice) -> 2
  | 5, Shrub, Trees -> 3
  | 5, Shrub, Built -> 4
  | 5, Shrub, Water -> 5
  | 5, Shrub, Barren -> 6
  | _ -> 0

(* The group of a value is that of its land, and the code of two groups that of the two lands. *)
let (group_is @ total) (t : Change_spec.theme) (value : int) :
    {u : unit | Change_spec.group t value = order t (kind_of value)} =
  Change_spec.group_def t value; kind_of_def value; order_def t (kind_of value)

let (change_is @ total) (t : Change_spec.theme) (before : kind) (after : kind) :
    {u : unit | Change_spec.change t (order t before) (order t after) = became t before after} =
  Change_spec.change_def t (order t before) (order t after); became_def t before after; order_def t before; order_def t after

(* {1 A pixel}  The files [a], [b] and [c] are the time before and [d], [e] and [f] the time after. In each period the land of at
   least two years counts, or else the first in the order of the theme. *)
let[@def] period (t : int) (x : int) (y : int) (z : int) =
  Change_spec.usual (order t (kind_of x)) (order t (kind_of y)) (order t (kind_of z))

let (pixel_is @ total) (s : source) (t : Change_spec.theme) (p : {p : place | belongs (grid_of s.a.corner)
    (region_of s.outline) p.r p.c}) :
    {u : unit | let before = period t (value_of s.a p) (value_of s.b p) (value_of s.c p) in
      let after = period t (value_of s.d p) (value_of s.e p) (value_of s.f p) in
      let code = (code_at s t) p in let change = Change_spec.change t before after in
      if before = 0 || after = 0 then code = 14 else code = (if change = 0 then 10 else change)} =
  code_at_def s t p; grid_def s; region_def s;
  period_def t (value_of s.a p) (value_of s.b p) (value_of s.c p); period_def t (value_of s.d p) (value_of s.e p)
    (value_of s.f p);
  group_is t (value_of s.a p); group_is t (value_of s.b p); group_is t (value_of s.c p);
  group_is t (value_of s.d p); group_is t (value_of s.e p); group_is t (value_of s.f p);
  Change_spec.code_def t true (value_of s.a p) (value_of s.b p) (value_of s.c p) (value_of s.d p) (value_of s.e p)
    (value_of s.f p)

(* A land that is there in two years of both periods, whatever the third year has. *)
let (twice_is @ total) (s : source) (t : Change_spec.theme) (before : {l : kind | order t l <> 0})
    (after : {l : kind | order t l <> 0})
    (p : {p : place | belongs (grid_of s.a.corner) (region_of s.outline) p.r p.c
      && kind_of (value_of s.a p) === before && kind_of (value_of s.c p) === before
      && kind_of (value_of s.e p) === after && kind_of (value_of s.f p) === after}) :
    {u : unit | (code_at s t) p = (if became t before after = 0 then 10 else became t before after)} =
  pixel_is s t p; change_is t before after; order_def t before; order_def t after;
  period_def t (value_of s.a p) (value_of s.b p) (value_of s.c p); period_def t (value_of s.d p) (value_of s.e p)
    (value_of s.f p);
  Change_spec.usual_def (order t before) (order t (kind_of (value_of s.b p))) (order t before);
  Change_spec.usual_def (order t (kind_of (value_of s.d p))) (order t after) (order t after)

(* {1 The two columns that are not changes}  [other] is land that the theme does not count, [missing] land with a period
   without data. *)
let (columns_are @ total) (s : source) (y : {y : figures | right s (Figures y)}) (t : {t : int | 0 <= t && t <= 5}) :
    {u : unit | let ground = ground_at s.ground in
      let x = if t = 0 then y.urban else if t = 1 then y.farmland else if t = 2 then y.trees_lost
        else if t = 3 then y.trees_gained else if t = 4 then y.crops else y.shrub in
      x.other = everywhere (code_at s t) ground 10 && x.missing = everywhere (code_at s t) ground 14
      && x.total = everywhere (code_at s t) ground 15} =
  let ground = ground_at s.ground in
  let x = if t = 0 then y.urban else if t = 1 then y.farmland else if t = 2 then y.trees_lost
    else if t = 3 then y.trees_gained else if t = 4 then y.crops else y.shrub in
  right_def s (Figures y); figures_right_def s ground y; table_right_def s ground t x;
  area_of_def s ground t 10; area_of_def s ground t 14; area_of_def s ground t 15

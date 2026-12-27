(* Change of land cover between two periods of three years. Specification.

   Each pixel has a class of land in each of six years: three early ones and three late
   ones. Classes are those of [Join_spec.cover], 1 to 13. Class 5, cropland before its season is
   known, is no data here, and so is any other number.
   A theme groups the classes, takes one group for each period, and gives a code to the
   pair. The rules are those of CoRE Stack's local pipeline. *)

(* Themes: 0 urbanisation, 1 loss of farmland, 2 loss of trees, 3 gain of trees,
   4 crops a year, 5 change of shrub. *)
type theme = {t : int | 0 <= t && t <= 5}

(* {1 Groups}  1 built-up, 2 water. The other numbers depend on the theme. 0: no data. *)
let[@def] group (theme : int) (kind : int) =
  let trees : bool = kind = 6 || kind = 13 in
  let crops : bool = 8 <= kind && kind <= 11 in
  if kind = 1 then 1
  else if 2 <= kind && kind <= 4 then 2
  else if theme = 0 then
    (if trees || crops then 3 else if kind = 7 || kind = 12 then 4 else 0)
  else if theme = 1 then
    (if crops then 3 else if trees then 4 else if kind = 7 then 5 else if kind = 12 then 6 else 0)
  else if theme = 2 || theme = 3 then
    (if trees then 3 else if crops then 4 else if kind = 7 then 5 else if kind = 12 then 6 else 0)
  else if theme = 4 then
    (if trees then 3 else if kind = 7 then 4 else if kind = 8 || kind = 9 then 5
     else if kind = 10 then 6 else if kind = 11 then 7 else if kind = 12 then 8 else 0)
  else if theme = 5 then
    (if trees then 3 else if kind = 7 then 4 else if crops then 5 else if kind = 12 then 6 else 0)
  else 0

(* {1 One group for three years} *)

(* The smaller of two groups, where 0 is no data. *)
let[@def] lower (a : int) (b : int) =
  if a <= 0 then b else if b <= 0 then a else if a <= b then a else b

(* The group of at least two years. When there is none, the smallest number among the
   years with data: the order of the numbers decides. *)
let[@def] usual (a : int) (b : int) (c : int) =
  if 0 < a && (a = b || a = c) then a
  else if 0 < b && b = c then b
  else lower (lower a b) c

(* {1 Codes of change}  0: this theme does not count the pair. *)
let[@def] change (theme : int) (before : int) (after : int) =
  if theme = 0 then (if after = 1 && 1 <= before && before <= 4 then before else 0)
  else if theme = 1 then
    (if before <> 3 then 0
     else if after = 3 then 1 else if after = 1 then 2 else if after = 5 then 3
     else if after = 6 then 4 else 0)
  else if theme = 2 then
    (if before <> 3 then 0
     else if after = 3 then 1 else if after = 1 then 2 else if after = 4 then 3
     else if after = 5 then 4 else if after = 6 then 5 else 0)
  else if theme = 3 then
    (if after <> 3 then 0
     else if before = 3 then 1 else if before = 1 then 2 else if before = 4 then 3
     else if before = 5 then 4 else if before = 6 then 5 else 0)
  else if theme = 4 then
    (if before = 6 && after = 5 then 1 else if before = 7 && after = 5 then 2
     else if before = 7 && after = 6 then 3 else if before = 5 && after = 6 then 4
     else if before = 5 && after = 7 then 5 else if before = 6 && after = 7 then 6
     else if before = 5 && after = 5 then 7 else if before = 6 && after = 6 then 8
     else if before = 7 && after = 7 then 9 else 0)
  else if theme = 5 then
    (if before <> 6 then 0
     else if after = 6 then 1 else if after = 5 then 2 else if after = 3 then 3
     else if after = 1 then 4 else if after = 2 then 5 else if after = 4 then 6 else 0)
  else 0

(* {1 The code of a pixel, for [Zone]}  1 to 9 as above; 10 for a pair that the theme does
   not count; 14 when a period has no data in any year; 15 outside the watershed. *)
let[@def] code (theme : int) (inside : bool) (a : int) (b : int) (c : int) (d : int) (e : int) (f : int) =
  if inside then
    let before : int = usual (group theme a) (group theme b) (group theme c) in
    let after : int = usual (group theme d) (group theme e) (group theme f) in
    if before = 0 || after = 0 then 14
    else if change theme before after = 0 then 10
    else change theme before after
  else 15

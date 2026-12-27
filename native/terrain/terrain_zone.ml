(* The maps of a watershed, and the zone of the codes of one side. *)
open Zone
open Terrain_spec

(* {1 Maps}  Each as [Zone] has it: 14 for no data and 15 for outside the watershed.

   [forms] has the landforms from which the terrain is counted, with the area of a pixel for
   each row. [relief] has a landform for each pixel of the land cover maps [a], [b] and [c], which
   are three years with the latest last. The two can have different pixels: CoRE Stack counts
   landforms on its map of 30 m and land cover on that of 10 m. *)
type maps = {
  forms : rows; forms_ground : areas;
  relief : rows; a : rows; b : rows; c : rows; ground : areas }

(* The number of pixels in row [r]. *)
let[@def] width (z : rows) (r : int) =
  if 0 <= r && r < Iarray.length z then
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    Iarray.length v
  else 0

(* Pixel [i] of row [r], or 15 when there is none. *)
let[@def] at (z : rows) (r : int) (i : int) =
  if 0 <= r && r < Iarray.length z then
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    pixel v i
  else 15

(* The four maps of the land cover agree on whether the pixel is in the watershed. *)
let[@def] agree (m : maps) (r : int) (i : int) =
  (at m.relief r i = 15) = (at m.a r i = 15) && (at m.relief r i = 15) = (at m.b r i = 15)
  && (at m.relief r i = 15) = (at m.c r i = 15)

let[@def] rec row_agrees (m : maps) (r : int) (n : int) =
  if 0 < n then agree m r (n - 1) && row_agrees m r (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec rows_agree (m : maps) (n : int) =
  if 0 < n then
    width m.a (n - 1) = width m.relief (n - 1) && width m.b (n - 1) = width m.relief (n - 1)
    && width m.c (n - 1) = width m.relief (n - 1)
    && row_agrees m (n - 1) (width m.relief (n - 1)) && rows_agree m (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The four maps have the same shape and outline, and each row of pixels has an area. *)
let[@def] shaped (m : maps) =
  Iarray.length m.a = Iarray.length m.relief && Iarray.length m.b = Iarray.length m.relief
  && Iarray.length m.c = Iarray.length m.relief && Iarray.length m.ground = Iarray.length m.relief
  && Iarray.length m.forms_ground = Iarray.length m.forms
  && rows_agree m (Iarray.length m.relief)

(* {1 The zone of a side} *)

(* The code that pixel [i] of row [r] has to have. *)
let[@def] wanted (s : side) (t : tie) (m : maps) (r : int) (i : int) =
  code s t (at m.relief r i <> 15) (at m.relief r i) (at m.a r i) (at m.b r i) (at m.c r i)

let[@def] rec row_holds (s : side) (t : tie) (m : maps) (z : rows) (r : int) (n : int) =
  if 0 < n then at z r (n - 1) = wanted s t m r (n - 1) && row_holds s t m z r (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec rows_hold (s : side) (t : tie) (m : maps) (z : rows) (n : int) =
  if 0 < n then
    width z (n - 1) = width m.relief (n - 1) && row_holds s t m z (n - 1) (width m.relief (n - 1))
    && rows_hold s t m z (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* [z] is the zone of the codes of side [s]. *)
let[@def] holds (s : side) (t : tie) (m : maps) (z : rows) =
  Iarray.length z = Iarray.length m.relief && rows_hold s t m z (Iarray.length m.relief)

(* {1 What it says about each place} *)

let (width_range @ total) (z : rows) (r : int) : {u : unit | 0 <= width z r && width z r <= 40_000} =
  width_def z r;
  if 0 <= r && r < Iarray.length z then begin
    let v : row = Iarray.Refined.get z r in
    let _ : {n : int | n = Iarray.length v && 0 <= n && n <= 40_000} = Iarray.length v in
    ()
  end else ()

let (beyond @ total) (z : rows) (r : int) (i : {i : int | i < 0 || width z r <= i}) : {u : unit | at z r i = 15} =
  at_def z r i; width_def z r;
  if 0 <= r && r < Iarray.length z then pixel_def (Iarray.Refined.get z r) i else ()

let rec (row_place @ total) (s : side) (t : tie) (m : maps) (z : rows) (r : int)
    (n : {n : int | 0 <= n && row_holds s t m z r n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | at z r i = wanted s t m r i} =
  row_holds_def s t m z r n;
  if i = n - 1 then () else row_place s t m z r (n - 1) i
[@@decreases let n : int = n in n]

let rec (row_of @ total) (s : side) (t : tie) (m : maps) (z : rows) (n : {n : int | 0 <= n && rows_hold s t m z n})
    (r : {r : int | 0 <= r && r < n}) :
    {u : unit | width z r = width m.relief r && row_holds s t m z r (width m.relief r)} =
  rows_hold_def s t m z n;
  if r = n - 1 then () else row_of s t m z (n - 1) r
[@@decreases let n : int = n in n]

let rec (row_agreed @ total) (m : maps) (r : int) (n : {n : int | 0 <= n && row_agrees m r n})
    (i : {i : int | 0 <= i && i < n}) : {u : unit | agree m r i} =
  row_agrees_def m r n;
  if i = n - 1 then () else row_agreed m r (n - 1) i
[@@decreases let n : int = n in n]

let rec (agreed @ total) (m : maps) (n : {n : int | 0 <= n && rows_agree m n}) (r : {r : int | 0 <= r && r < n}) :
    {u : unit | width m.a r = width m.relief r && width m.b r = width m.relief r && width m.c r = width m.relief r
      && row_agrees m r (width m.relief r)} =
  rows_agree_def m n;
  if r = n - 1 then () else agreed m (n - 1) r
[@@decreases let n : int = n in n]

(* At every place, also beyond the maps, the zone has the code of the four values there. The four
   maps agree everywhere on what is outside. *)
let (every_place @ total) (s : side) (t : tie) (m : {m : maps | shaped m}) (z : {z : rows | holds s t m z})
    (r : int) (i : int) :
    {u : unit | at z r i = code s t (at m.relief r i <> 15) (at m.relief r i) (at m.a r i) (at m.b r i) (at m.c r i)
      && (at m.relief r i = 15) = (at m.a r i = 15) && (at m.relief r i = 15) = (at m.b r i = 15)
      && (at m.relief r i = 15) = (at m.c r i = 15) && (at z r i = 15) = (at m.relief r i = 15)} =
  let n = Iarray.length m.relief in
  holds_def s t m z; shaped_def m; wanted_def s t m r i; agree_def m r i;
  let l : {l : int | l = at m.relief r i} = at m.relief r i in
  Terrain_laws.code_range s t (l <> 15) l (at m.a r i) (at m.b r i) (at m.c r i);
  if 0 <= r && r < n then begin
    row_of s t m z n r; agreed m n r; width_range m.relief r;
    if 0 <= i && i < width m.relief r then begin
      row_place s t m z r (width m.relief r) i; row_agreed m r (width m.relief r) i
    end else begin beyond z r i; beyond m.relief r i; beyond m.a r i; beyond m.b r i; beyond m.c r i end
  end else begin
    width_def z r; width_def m.relief r; width_def m.a r; width_def m.b r; width_def m.c r;
    beyond z r i; beyond m.relief r i; beyond m.a r i; beyond m.b r i; beyond m.c r i
  end

(* {1 The two zones cover the same ground as the map of landforms} *)

let rec (row_ground @ total) (v : row) (w : row) (p : int) (n : {n : int | 0 <= n})
    (same : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | (pixel v i = 15) = (pixel w i = 15)}) @ total) :
    {u : unit | Laws.part_below v p 15 n = Laws.part_below w p 15 n} =
  Laws.part_below_def v p 15 n; Laws.part_below_def w p 15 n;
  if n = 0 then () else begin
    let m : {m : int | m = n - 1 && 0 <= m} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < m}) : {u : unit | (pixel v i = 15) = (pixel w i = 15)} = same i in
    row_ground v w p m fewer; same m; Laws.pixel_range v m; Laws.pixel_range w m
  end
[@@decreases let n : int = n in n]

let rec (same_ground @ total) (s : side) (t : tie) (m : {m : maps | shaped m})
    (z : {z : rows | holds s t m z}) (a : areas) (n : {n : int | 0 <= n && n <= Iarray.length z}) :
    {u : unit | Laws.below z a 15 n = Laws.below m.relief a 15 n} =
  Laws.below_def z a 15 n; Laws.below_def m.relief a 15 n; holds_def s t m z;
  if n = 0 then () else begin
    let r = n - 1 in
    same_ground s t m z a r;
    Laws.row_below_def z a 15 r; Laws.row_below_def m.relief a 15 r;
    row_of s t m z (Iarray.length z) r; width_def z r; width_def m.relief r;
    let v : row = Iarray.Refined.get z r in
    let w : row = Iarray.Refined.get m.relief r in
    let l : {l : int | l = Iarray.length v && 0 <= l} = Iarray.length v in
    let (same @ total) (i : {i : int | 0 <= i && i < l}) : {u : unit | (pixel v i = 15) = (pixel w i = 15)} =
      every_place s t m z r i; at_def z r i; at_def m.relief r i in
    row_ground v w (area_at a r) l same
  end
[@@decreases let n : int = n in n]

(* {1 Code} *)

(* The code of a pixel. Votes are not counted: the rule by cases gives the same class. *)
let[@inline] (kept @ total) (v : int) : {k : int | k = Terrain_laws.kept v} =
  ghost_ (Terrain_laws.kept_def v);
  if 1 <= v && v <= 13 then v else 0

let (usual_of @ total) (t : tie) (x : int) (y : int) (z : int) : {k : int | k = usual t x y z} =
  let a = kept x in
  let b = kept y in
  let c = kept z in
  let ab = if a = 0 then b else if b = 0 then a else if a <= b then a else b in
  ghost_ (Terrain_laws.usual_cases t x y z; Terrain_laws.by_cases_def t x y z;
          Terrain_laws.lower_def a b; Terrain_laws.lower_def ab c; Terrain_laws.last_def a b c);
  if a <> 0 && (a = b || a = c) then a
  else if b <> 0 && b = c then b
  else match t with
  | Lowest -> if ab = 0 then c else if c = 0 then ab else if ab <= c then ab else c
  | Latest -> if c <> 0 then c else if b <> 0 then b else a
  | Nothing ->
    if (a = 0 && b = 0) || (a = 0 && c = 0) || (b = 0 && c = 0) then
      (if c <> 0 then c else if b <> 0 then b else a)
    else 0

let kind_table : {t : Codes.table | t.first = 1 && t.answers === kinds && t.other = -1} =
  { Codes.first = 1; answers = kinds; other = -1 }
let group_table : {t : Codes.table | t.first = 1 && t.answers === members && t.other = 11} =
  { Codes.first = 1; answers = members; other = 11 }

let (terrain_of @ total) (l : int) : {t : int | t = terrain l} =
  ghost_ (terrain_def l);
  Codes.look_up kind_table l

let (code_of @ total) (s : side) (t : tie) (inside : bool) (l : int) (a : int) (b : int) (c : int) :
    {g : Zone.code | g = code s t inside l a b c} =
  ghost_ (code_def s t inside l a b c; Terrain_laws.code_range s t inside l a b c;
          is_class_def a; is_class_def b; is_class_def c);
  if inside then begin
    let k = terrain_of l in
    let here = match s with Plains -> 1 | Slopes -> 0 in
    let mapped = (1 <= a && a <= 13) || (1 <= b && b <= 13) || (1 <= c && c <= 13) in
    if k < 0 then 14
    else if k = here then begin
      if mapped then begin
        let u = usual_of t a b c in
        ghost_ (group_def u);
        Codes.look_up group_table u
      end else 12
    end
    else if k = 1 - here then (if mapped then 9 else 13)
    else 10
  end else 15

let[@inline] (value @ total) (z : rows) (r : int) (i : int) : {v : int | v = at z r i} =
  ghost_ (at_def z r i);
  if 0 <= r && r < Iarray.length z then begin
    let v : row = Iarray.Refined.get z r in
    ghost_ (pixel_def v i);
    if 0 <= i && i < Iarray.length v then Kernel.get v i else 15
  end else 15

let (width_of @ total) (z : rows) (r : int) : {n : int | n = width z r && 0 <= n && n <= 40_000} =
  ghost_ (width_def z r; width_range z r);
  if 0 <= r && r < Iarray.length z then Iarray.length (Iarray.Refined.get z r) else 0

let rec (check_row_agrees @ total) (m : maps) (r : int) (n : {n : int | 0 <= n}) : {b : bool | b = row_agrees m r n} =
  ghost_ (row_agrees_def m r n);
  if n = 0 then true
  else begin
    let i = n - 1 in
    ghost_ (agree_def m r i);
    let out = value m.relief r i = 15 in
    out = (value m.a r i = 15) && out = (value m.b r i = 15) && out = (value m.c r i = 15) && check_row_agrees m r i
  end
[@@decreases let n : int = n in n]

let rec (check_rows_agree @ total) (m : maps) (n : {n : int | 0 <= n}) : {b : bool | b = rows_agree m n} =
  ghost_ (rows_agree_def m n);
  if n = 0 then true
  else begin
    let r = n - 1 in
    let w = width_of m.relief r in
    width_of m.a r = w && width_of m.b r = w && width_of m.c r = w && check_row_agrees m r w && check_rows_agree m r
  end
[@@decreases let n : int = n in n]

let (check_shaped @ total) (m : maps) : {b : bool | b = shaped m} =
  ghost_ (shaped_def m);
  let n = Iarray.length m.relief in
  Iarray.length m.a = n && Iarray.length m.b = n && Iarray.length m.c = n && Iarray.length m.ground = n
  && Iarray.length m.forms_ground = Iarray.length m.forms && check_rows_agree m n

let[@inline] (wanted_of @ total) (s : side) (t : tie) (m : maps) (r : int) (i : int) :
    {g : Zone.code | g = wanted s t m r i} =
  ghost_ (wanted_def s t m r i);
  let l = value m.relief r i in
  code_of s t (l <> 15) l (value m.a r i) (value m.b r i) (value m.c r i)

let rec (check_row @ total) (s : side) (t : tie) (m : maps) (z : rows) (r : int) (n : {n : int | 0 <= n}) :
    {b : bool | b = row_holds s t m z r n} =
  ghost_ (row_holds_def s t m z r n);
  if n = 0 then true
  else begin
    let i = n - 1 in
    value z r i = wanted_of s t m r i && check_row s t m z r i
  end
[@@decreases let n : int = n in n]

let rec (check_rows @ total) (s : side) (t : tie) (m : maps) (z : rows) (n : {n : int | 0 <= n}) :
    {b : bool | b = rows_hold s t m z n} =
  ghost_ (rows_hold_def s t m z n);
  if n = 0 then true
  else begin
    let r = n - 1 in
    let w = width_of m.relief r in
    width_of z r = w && check_row s t m z r w && check_rows s t m z r
  end
[@@decreases let n : int = n in n]

let (check_holds @ total) (s : side) (t : tie) (m : maps) (z : rows) : {b : bool | b = holds s t m z} =
  ghost_ (holds_def s t m z);
  let n = Iarray.length m.relief in
  Iarray.length z = n && check_rows s t m z n

(* The library's [Input] fills the rows. Nothing is proved about how it copies, and so nothing is
   said about the result: [Terrain_labels] compares each place with its definition. *)
let fill (s : side) (t : tie) (m : maps) : rows =
  Input.rows (Iarray.length m.relief) (fun r ->
    Input.row (width_of m.relief r) (fun i -> value m.relief r i <> 15) (fun i -> wanted_of s t m r i))

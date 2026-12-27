(* Terrain and labels from the heights of the land without ground areas in the input: ../relief with the areas of the rows of
   both grids worked out from their corners. Definition, laws and code.

   What [Relief_source] says of heights, rings, slopes, landforms and numbers of pixels is used as it is.
   The width and height of a pixel of the heights in millimetres, by which slopes come from them, stay in the input. *)
open Values
open Shared_terrain
open Plane
module L = Landforms_spec
module T = Terrain_source
module R = Relief_source
module G = Grounded_terrain
module Spec = Relief_spec

(* {1 What goes in}  As in [Relief_source], without the ground areas. *)
type input = {
  outline : outline; a : file; b : file; c : file; elevation : R.elevation; pixels : corner; slopes : R.slopes; number : bool }

let[@def] with_grounds (i : input) (g : ground) (own : ground) : R.source =
  { outline = i.outline; a = i.a; b = i.b; c = i.c; elevation = i.elevation; pixels = i.pixels; slopes = i.slopes; ground = g;
    own_ground = own; number = i.number }
let[@def] bare (i : input) : R.source = with_grounds i (nothing ()) (nothing ())

(* {1 Areas and figures}  As in [Grounded_terrain], with the codes of [Relief_source]. *)

let[@def] form_sum (s : R.source) (r : Landforms.rule) (x : R.scale) (g : int) =
  everywhere (R.form_at s r x) (G.count_in s.number s.pixels) g
let[@def] side_sum (s : R.source) (r : Landforms.rule) (x : R.scale) (side : Terrain_spec.side) (tie : Terrain_spec.tie)
    (g : int) = everywhere (R.side_at s r x side tie) (G.count_in s.number s.a.corner) g

let[@def] rec kind_sum (s : R.source) (r : Landforms.rule) (x : R.scale) (k : int) (g : int) =
  if 0 < g then kind_sum s r x k (g - 1) + (if Terrain_spec.terrain (g - 1) = k then form_sum s r x (g - 1) else 0) else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

let[@def] terrain_is (h : R.how) (s : R.source) (x : R.scale) (f : Terrain_labels.figures) =
  let kind (k : int) : int = kind_sum s h.forms x k 15 in
  Iarray.length f.parts = 5 && item f.parts 0 = kind 0 && item f.parts 1 = kind 1 && item f.parts 2 = kind 2
  && item f.parts 3 = kind 3 && item f.parts 4 = kind 4
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4
  && f.total = G.form_sum (R.plain s) 15 && Terrain_labels.figured false h.centres.of_terrain true true true f

let[@def] side_is (h : R.how) (s : R.source) (x : R.scale) (side : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) =
  let area (g : int) : int = side_sum s h.forms x side h.labels.tie g in
  Iarray.length f.parts = 7 && item f.parts 0 = area 1 && item f.parts 1 = area 2 && item f.parts 2 = area 3
  && item f.parts 3 = area 4 && item f.parts 4 = area 5 && item f.parts 5 = area 6 && item f.parts 6 = area 7
  && f.whole = item f.parts 0 + item f.parts 1 + item f.parts 2 + item f.parts 3 + item f.parts 4 + item f.parts 5
    + item f.parts 6 + area 8 + area 11 + (if h.labels.own then 0 else area 9)
    + (if h.labels.empty then area 12 + (if h.labels.own then 0 else area 13) else 0)
  && f.total = G.cover_sum (R.plain s) 15
  && Terrain_labels.figured (match side with Plains -> false | Slopes -> true) centres (h.labels.least < G.extent (R.plain s))
       (Terrain_labels.asked h.labels (G.extent (R.plain s)) label list) sure f

(* {1 Answers} *)

type refusal =
  | Not of R.refusal          (* for a reason of [Relief_source] of its own *)
  | Cover of G.refusal        (* for one of [Grounded_terrain], ground areas too *)
type answer = Figures of R.figures | Refused of refusal

let[@def] refusal_right (h : R.how) (s : R.source) (r : refusal) =
  match r with
  | Not (Cover _) -> false
  | Not r -> R.right h s (R.Refused r)
  | Cover (Not r) -> not (R.of_a_map r) && G.refusal_right h.labels h.centres (R.plain s) (Not r)
  | Cover r -> G.refusal_right h.labels h.centres (R.plain s) r

let[@def] is_answer (h : R.how) (i : input) (a : answer) =
  let s = bare i in
  match a with
  | Refused r -> refusal_right h s r
  | Figures { labels = f; scale = x; counts = n } ->
    R.accepted h s && G.all_grounded (R.plain s) && G.few (R.plain s) && G.met (R.plain s) && R.all_above s && R.all_sized s
    && R.scale_right s h.forms x && R.counts_right s h.forms x n
    && terrain_is h s x f.terrain
    && side_is h s x Plains h.centres.of_plains h.centres.with_plains f.terrain.label f.terrain.safe f.plains
    && side_is h s x Slopes h.centres.of_slopes h.centres.with_slopes f.terrain.label f.terrain.safe f.slopes

(* {1 Rings, sums and slopes of two maps with the same numbers}  Used in the proofs only, as is all up to the program. *)

type outer = {k : L.ring | 0 <= k.outer && k.outer <= 1_000_000}

let (term_same @ total) (q : L.count) (a : (place -> int) @ total) (b : (place -> int) @ total)
    (same : ((p : place) -> {u : unit | a p = b p}) @ total) (p : place) : {u : unit | Spec.term_at q a p = Spec.term_at q b p} =
  same p; Spec.term_at_def q a p; Spec.term_at_def q b p

let rec (row_same @ total) (q : L.count) (a : (place -> int) @ total) (b : (place -> int) @ total) (k : L.ring) (p : place)
    (dy : int) (n : int) (same : ((p : place) -> {u : unit | a p = b p}) @ total) :
    {u : unit | Spec.row_at q a k p dy n = Spec.row_at q b k p dy n} =
  Spec.row_at_def q a k p dy n; Spec.row_at_def q b k p dy n;
  if -k.outer <= n then begin row_same q a b k p dy (n - 1) same; term_same q a b same { r = p.r + dy; c = p.c + n } end else ()
[@@decreases let n : int = n in if -k.outer <= n then Bigint.add (Bigint.add (Bigint.of_int n)
    (Bigint.of_int k.outer)) 1Z else 0Z]

let rec (rows_same @ total) (q : L.count) (a : (place -> int) @ total) (b : (place -> int) @ total) (k : L.ring) (p : place)
    (m : int) (same : ((p : place) -> {u : unit | a p = b p}) @ total) :
    {u : unit | Spec.rows_at q a k p m = Spec.rows_at q b k p m} =
  Spec.rows_at_def q a k p m; Spec.rows_at_def q b k p m;
  if -k.outer <= m then begin rows_same q a b k p (m - 1) same; row_same q a b k p m k.outer same end else ()
[@@decreases let m : int = m in if -k.outer <= m then Bigint.add (Bigint.add (Bigint.of_int m)
    (Bigint.of_int k.outer)) 1Z else 0Z]

let (position_same @ total) (a : (place -> int) @ total) (b : (place -> int) @ total) (k : L.ring) (p : place)
    (same : ((p : place) -> {u : unit | a p = b p}) @ total) : {u : unit | Spec.position_at a k p = Spec.position_at b k p} =
  let c = L.Cells in let h = L.Heights in
  Spec.position_at_def a k p; Spec.position_at_def b k p; same p; rows_same c a b k p k.outer same;
  rows_same h a b k p k.outer same; Spec.ring_at_def c a k p; Spec.ring_at_def c b k p; Spec.ring_at_def h a k p;
  Spec.ring_at_def h b k p

let (level_same @ total) (a : (place -> int) @ total) (b : (place -> int) @ total) (east : ground) (south : ground) (p : place)
    (same : ((p : place) -> {u : unit | a p = b p}) @ total) :
    {u : unit | Spec.slope_level a east south p = Spec.slope_level b east south p} =
  Spec.slope_level_def a east south p; Spec.slope_level_def b east south p; same { r = p.r; c = p.c + 1 };
  same { r = p.r; c = p.c - 1 }; same { r = p.r + 1; c = p.c }; same { r = p.r - 1; c = p.c }

let rec (power_row_same @ total) (e : int) (a : (place -> int) @ total) (b : (place -> int) @ total) (r : int) (from : int)
    (n : {n : int | 0 <= n}) (same : ((p : place) -> {u : unit | a p = b p}) @ total) :
    {u : unit | Spec.power_row e a r from n = Spec.power_row e b r from n} =
  Spec.power_row_def e a r from n; Spec.power_row_def e b r from n;
  if n = 0 then () else begin
    let p = { r; c = from + (n - 1) } in
    power_row_same e a b r from (n - 1) same; same p; Spec.power_at_def e a p; Spec.power_at_def e b p
  end
[@@decreases let n : int = n in n]

let rec (power_rows_same @ total) (e : int) (a : (place -> int) @ total) (b : (place -> int) @ total) (row : int)
    (n : {n : int | 0 <= n}) (col : int) (width : {n : int | 0 <= n})
    (same : ((p : place) -> {u : unit | a p = b p}) @ total) :
    {u : unit | Spec.power_rows e a row n col width = Spec.power_rows e b row n col width} =
  Spec.power_rows_def e a row n col width; Spec.power_rows_def e b row n col width;
  if n = 0 then () else begin
    power_rows_same e a b row (n - 1) col width same; power_row_same e a b (row + (n - 1)) col width same
  end
[@@decreases let n : int = n in n]

let (sums_same @ total) (a : (place -> int) @ total) (b : (place -> int) @ total) (x : L.sums)
    (same : ((p : place) -> {u : unit | a p = b p}) @ total) : {u : unit | Spec.sums_at a x = Spec.sums_at b x} =
  let all (e : int) : {u : unit | Spec.all_powers e a = Spec.all_powers e b} =
    Spec.all_powers_def e a; Spec.all_powers_def e b;
    power_rows_same e a b (-2_000_000_000_000) 4_000_000_000_000 (-2_000_000_000_000) 4_000_000_000_000 same in
  Spec.sums_at_def a x; Spec.sums_at_def b x; all 0; all 1; all 2

let rec (lines_same @ total) (a : (int -> int) @ total) (b : (int -> int) @ total) (from : int) (n : int) (low : int) (high : int)
    (same : ((r : int) -> {u : unit | a r = b r}) @ total) :
    {u : unit | Spec.lowest a from n low = Spec.lowest b from n low && Spec.highest a from n high = Spec.highest b from n high} =
  Spec.lowest_def a from n low; Spec.lowest_def b from n low; Spec.highest_def a from n high; Spec.highest_def b from n high;
  if n <= 0 then () else begin lines_same a b from (n - 1) low high same; same (from + (n - 1)) end
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The same with the arrays}  [s] has the arrays, and [b] is the same without. *)

type pair = { s : R.source; b : R.source; w : window; v : window }
type alike = {k : pair | k.s.outline === k.b.outline && k.s.a === k.b.a && k.s.b === k.b.b && k.s.c === k.b.c
  && k.s.elevation === k.b.elevation && k.s.pixels === k.b.pixels && k.s.slopes === k.b.slopes && k.s.number = k.b.number}

(* What [Grounded_terrain] says of outline, land cover and ground areas. *)
let (plains @ total) (k : alike) : {t : G.alike | t.s === R.plain k.s && t.b === R.plain k.b && t.w === k.w && t.v === k.v
    && t.s.ground === k.s.ground && t.s.own_ground === k.s.own_ground && t.b.a === k.b.a && T.own_corner t.b === k.b.pixels
    && t.b.outline === k.b.outline} =
  let none = Terrain_labels.none in
  R.plain_def k.s; R.plain_def k.b; R.with_map_def k.s 0 0 none; R.with_map_def k.b 0 0 none;
  let t : G.pair = { s = R.plain k.s; b = R.plain k.b; w = k.w; v = k.v } in T.own_corner_def t.b; t

let (grids_same @ total) (k : alike) :
    {u : unit | let s = k.s in let b = k.b in R.grid s === R.grid b && R.own_grid s === R.own_grid b
      && R.heights_grid s === R.heights_grid b && R.region s === R.region b && R.grid b === grid_of b.a.corner
      && R.own_grid b === grid_of b.pixels && R.region b === region_of b.outline} =
  R.grid_def k.s; R.grid_def k.b; R.own_grid_def k.s; R.own_grid_def k.b; R.heights_grid_def k.s; R.heights_grid_def k.b;
  R.region_def k.s; R.region_def k.b

let (lines_under @ total) (k : alike) (r : int) :
    {u : unit | (R.own_row k.s) r = (R.own_row k.b) r && (R.own_column k.s) r = (R.own_column k.b) r
      && (R.row_next k.s) r = (R.row_next k.b) r && (R.column_next k.s) r = (R.column_next k.b) r} =
  grids_same k; R.own_row_def k.s r; R.own_row_def k.b r; R.own_column_def k.s r; R.own_column_def k.b r;
  R.row_next_def k.s r; R.row_next_def k.b r; R.column_next_def k.s r; R.column_next_def k.b r

let (zone_same @ total) (k : alike) (p : place) : {u : unit | R.in_zone k.s p = R.in_zone k.b p} =
  let x = R.above k.s p in let y = R.above k.b p in
  let (same @ total) (q : place) : {u : unit | x q = y q} =
    grids_same k; R.above_def k.s p q; R.above_def k.b p q; lines_under k q.r; lines_under k q.c in
  grids_same k; R.in_zone_def k.s p; R.in_zone_def k.b p; some_same x y same

let (height_same @ total) (k : alike) (p : place) :
    {u : unit | R.height_at k.s p = R.height_at k.b p && (R.zone_height k.s) p = (R.zone_height k.b) p} =
  R.height_at_def k.s p; R.height_at_def k.b p; lines_under k p.r; lines_under k p.c; zone_same k p;
  R.zone_height_def k.s p; R.zone_height_def k.b p

let (place_same @ total) (k : alike) (clip : bool) (ring : L.ring) (p : place) :
    {u : unit | R.position k.s clip ring p = R.position k.b clip ring p} =
  let x = R.seen_at k.s clip in let y = R.seen_at k.b clip in
  let (same @ total) (q : place) : {u : unit | x q = y q} =
    height_same k q; R.seen_at_def k.s clip q; R.seen_at_def k.b clip q in
  R.position_def k.s clip ring p; R.position_def k.b clip ring p; zone_same k p; position_same x y ring p same

let (slope_same @ total) (k : alike) (p : place) : {u : unit | R.slope_at k.s p = R.slope_at k.b p} =
  let x = R.cell_at k.s in let y = R.cell_at k.b in
  let (same @ total) (q : place) : {u : unit | x q = y q} = R.cell_at_def k.s q; R.cell_at_def k.b q in
  let r = (R.row_next k.b) p.r in let c = (R.column_next k.b) p.c in
  R.slope_at_def k.s p; R.slope_at_def k.b p; lines_under k p.r; lines_under k p.c;
  match k.b.slopes with Levels _ -> () | Heights z -> level_same x y z.east z.south { r = r - 1; c = c - 1 } same

let (scale_same @ total) (k : alike) (r : Landforms.rule) (x : R.scale) :
    {u : unit | R.scale_right k.s r x = R.scale_right k.b r x} =
  let h = R.zone_height k.s in let h' = R.zone_height k.b in
  let (heights @ total) (p : place) : {u : unit | h p = h' p} = height_same k p in
  let t = R.position k.s r.clip r.small in let t' = R.position k.b r.clip r.small in
  let (small @ total) (p : place) : {u : unit | t p = t' p} = place_same k r.clip r.small p in
  let z = R.position k.s r.clip r.large in let z' = R.position k.b r.clip r.large in
  let (large @ total) (p : place) : {u : unit | z p = z' p} = place_same k r.clip r.large p in
  R.scale_right_def k.s r x; R.scale_right_def k.b r x; sums_same h h' x.relief heights; sums_same t t' x.small small;
  sums_same z z' x.large large

let (landform_same @ total) (k : alike) (r : Landforms.rule) (x : R.scale) (p : place) :
    {u : unit | (R.landform_at k.s r x) p = (R.landform_at k.b r x) p} =
  R.landform_at_def k.s r x p; R.landform_at_def k.b r x p; zone_same k p; place_same k r.clip r.small p;
  place_same k r.clip r.large p; slope_same k p

let (counts_same @ total) (k : alike) (r : Landforms.rule) (x : R.scale) (n : R.counts) :
    {u : unit | R.counts_right k.s r x n = R.counts_right k.b r x n} =
  let a = R.landform_at k.s r x in let b = R.landform_at k.b r x in let one = R.one in
  let is (g : int) : {u : unit | R.pixel_count k.s r x g = R.pixel_count k.b r x g} =
    let (same @ total) (p : place) : {u : unit | a p = b p && (a p = 15 || one p.r = one p.r)} = landform_same k r x p in
    R.pixel_count_def k.s r x g; R.pixel_count_def k.b r x g; area_same a b one one g same in
  R.counts_right_def k.s r x n; R.counts_right_def k.b r x n; is 1; is 2; is 3; is 4; is 5; is 6; is 7; is 8; is 9; is 10; is 11;
  is 13; is 14; is 15

let (codes_same @ total) (k : alike) (r : Landforms.rule) (x : R.scale) (d : Terrain_spec.side) (t : Terrain_spec.tie)
    (p : place) :
    {u : unit | let s = k.s in let b = k.b in (R.form_at s r x) p = (R.form_at b r x) p
      && (R.side_at s r x d t) p = (R.side_at b r x d t) p
      && (Outline_spec.belongs (R.own_grid b) (R.region b) p.r p.c || (R.form_at b r x) p = 15)
      && (Outline_spec.belongs (R.grid b) (R.region b) p.r p.c || (R.side_at b r x d t) p = 15)} =
  let s = k.s in let b = k.b in
  grids_same k; let g = R.grid b in let o = R.region b in
  let i = T.row_under (R.own_grid b) g p.r in let j = T.column_under (R.own_grid b) g p.c in
  landform_same k r x p; landform_same k r x { r = i; c = j };
  R.form_at_def s r x p; R.form_at_def b r x p; R.landform_under_def s r x p; R.landform_under_def b r x p;
  R.relief_at_def s r x p; R.relief_at_def b r x p; R.side_at_def s r x d t p; R.side_at_def b r x d t p;
  Zone.meaning_def (Outline_spec.belongs (R.own_grid b) o p.r p.c) ((R.landform_at b r x) p);
  Terrain_spec.code_def d t (Outline_spec.belongs g o p.r p.c) (R.relief_at b r x p) (code_of g o b.a p) (code_of g o b.b p)
    (code_of g o b.c p)

(* {1 The sums with the arrays} *)

let[@def] served (k : pair) =
  ready k.b.a.corner (R.region k.b) k.w k.s.ground && ready k.b.pixels (R.region k.b) k.v k.s.own_ground
type case = {k : alike | served k}

let (terrain_case @ total) (k : case) : {t : G.case | t.s === R.plain k.s && t.b === R.plain k.b && t.b.a === k.b.a
    && T.own_corner t.b === k.b.pixels && t.s.ground === k.s.ground && t.s.own_ground === k.s.own_ground
    && t.s.number = k.s.number && t.b.number = k.b.number} =
  let t = plains k in served_def k; grids_same k; T.region_def t.b; G.served_def t;
  let none = Terrain_labels.none in R.plain_def k.s; R.plain_def k.b; R.with_map_def k.s 0 0 none; R.with_map_def k.b 0 0 none; t

let (form_is @ total) (k : case) (r : Landforms.rule) (x : R.scale) (g : int) :
    {u : unit | R.form_area k.s r x g = form_sum k.b r x g} =
  let s = k.s in let b = k.b in let t = terrain_case k in
  let a = R.form_at s r x in let a' = R.form_at b r x in
  let y = T.weigh s.number s.own_ground in let y' = G.count_in b.number b.pixels in
  served_def k; grids_same k; R.form_area_def s r x g; form_sum_def b r x g;
  let (each @ total) (p : place) : {u : unit | a p = a' p && (a p = 15 || y p.r = y' p.r)} =
    codes_same k r x Plains Terrain_spec.Latest p; inside_same b.pixels (R.region b) k.v s.own_ground p; G.weighs_same t p.r in
  area_same a a' y y' g each

let (side_sum_is @ total) (k : case) (r : Landforms.rule) (x : R.scale) (d : Terrain_spec.side) (e : Terrain_spec.tie)
    (g : int) : {u : unit | R.side_area k.s r x d e g = side_sum k.b r x d e g} =
  let s = k.s in let b = k.b in let t = terrain_case k in
  let a = R.side_at s r x d e in let a' = R.side_at b r x d e in
  let y = T.weigh s.number s.ground in let y' = G.count_in b.number b.a.corner in
  served_def k; grids_same k; R.side_area_def s r x d e g; side_sum_def b r x d e g;
  let (each @ total) (p : place) : {u : unit | a p = a' p && (a p = 15 || y p.r = y' p.r)} =
    codes_same k r x d e p; inside_same b.a.corner (R.region b) k.w s.ground p; G.weighs_same t p.r in
  area_same a a' y y' g each

let rec (kinds_are @ total) (k : case) (r : Landforms.rule) (x : R.scale) (kind : int) (g : int) :
    {u : unit | R.kind_total k.s r x kind g = kind_sum k.b r x kind g} =
  R.kind_total_def k.s r x kind g; kind_sum_def k.b r x kind g;
  if g <= 0 then () else begin kinds_are k r x kind (g - 1); form_is k r x (g - 1) end
[@@decreases let g : int = g in if 0 < g then g else 0]

let (terrain_same @ total) (k : case) (h : R.how) (x : R.scale) (f : Terrain_labels.figures) :
    {u : unit | R.terrain_right h k.s x f = terrain_is h k.b x f} =
  let r = h.forms in
  R.terrain_right_def h k.s x f; terrain_is_def h k.b x f; G.forms_are (terrain_case k) 15;
  kinds_are k r x 0 15; kinds_are k r x 1 15; kinds_are k r x 2 15; kinds_are k r x 3 15; kinds_are k r x 4 15

let (side_same @ total) (k : case) (h : R.how) (x : R.scale) (d : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) :
    {u : unit | R.side_right h k.s x d centres list label sure f = side_is h k.b x d centres list label sure f} =
  let r = h.forms in let t = h.labels.tie in
  let is (g : int) : {u : unit | R.side_area k.s r x d t g = side_sum k.b r x d t g} = side_sum_is k r x d t g in
  R.side_right_def h k.s x d centres list label sure f; side_is_def h k.b x d centres list label sure f;
  G.covers_are (terrain_case k) 15; is 1; is 2; is 3; is 4; is 5; is 6; is 7; is 8; is 9; is 11; is 12; is 13

(* {1 What is accepted, and the reasons} *)

let (unsized_same @ total) (k : alike) (p : place) :
    {u : unit | (R.zone_unsized k.s) p = (R.zone_unsized k.b) p && (R.nowhere k.s) p = (R.nowhere k.b) p} =
  grids_same k; zone_same k p; lines_under k p.r; lines_under k p.c; R.zone_unsized_def k.s p; R.zone_unsized_def k.b p;
  R.unsized_def k.s p.r; R.unsized_def k.b p.r; R.nowhere_def k.s p; R.nowhere_def k.b p

let (all_same @ total) (k : alike) (h : R.how) :
    {u : unit | let s = k.s in let b = k.b in R.all_sized s = R.all_sized b && R.all_above s = R.all_above b
      && R.slope_grid s = R.slope_grid b && R.slope_bytes s = R.slope_bytes b && R.all_even s = R.all_even b
      && R.accepted h s = R.accepted h b} =
  let s = k.s in let b = k.b in let t = plains k in
  R.all_sized_def s; R.all_sized_def b; R.all_above_def s; R.all_above_def b; R.slope_grid_def s; R.slope_grid_def b;
  R.slope_bytes_def s; R.slope_bytes_def b; R.all_even_def s; R.all_even_def b; R.accepted_def h s; R.accepted_def h b;
  G.grids_same t; T.accepted_def h.centres t.s; T.accepted_def h.centres t.b; T.numbers_def t.s; T.numbers_def t.b;
  T.in_order_def t.s; T.in_order_def t.b; T.one_grid_def t.s; T.one_grid_def t.b; T.whole_files_def t.s; T.whole_files_def t.b;
  let x = R.zone_unsized s in let y = R.zone_unsized b in
  let (sized @ total) (p : place) : {u : unit | x p = y p} = unsized_same k p in some_same x y sized;
  let x = R.nowhere s in let y = R.nowhere b in
  let (above @ total) (p : place) : {u : unit | x p = y p} = unsized_same k p in some_same x y above

let (wide_same @ total) (k : alike) (r : Landforms.rule) (v : window) (w : window) :
    {u : unit | R.too_wide k.s r v w = R.too_wide k.b r v w && R.smallest k.s v = R.smallest k.b v} =
  let s = k.s in let b = k.b in
  let x = R.own_row s in let y = R.own_row b in
  let (rows @ total) (i : int) : {u : unit | x i = y i} = lines_under k i in
  let x' = R.own_column s in let y' = R.own_column b in
  let (columns @ total) (i : int) : {u : unit | x' i = y' i} = lines_under k i in
  grids_same k; R.too_wide_def s r v w; R.too_wide_def b r v w; R.span_def s v w; R.span_def b v w; R.smallest_def s v;
  R.smallest_def b v; lines_same x y w.row w.height v.row (v.row + v.height - 1) rows;
  lines_same x' y' w.col w.width v.col (v.col + v.width - 1) columns

let[@def] refusal_of (r : R.refusal) : refusal = match r with R.Cover r -> Cover (G.refusal_of r) | r -> Not r

let (refusal_carried @ total) (k : case) (h : R.how) (r : {r : R.refusal | R.right h k.s (R.Refused r)}) :
    {u : unit | refusal_right h k.b (refusal_of r)} =
  let s = k.s in let b = k.b in
  refusal_of_def r; refusal_right_def h b (refusal_of r); R.right_def h s (R.Refused r); R.right_def h b (R.Refused r);
  all_same k h; grids_same k;
  match r with
  | Cover r -> let t = terrain_case k in G.refusal_carried t h.labels h.centres r; G.refusal_of_def r
  | Nowhere p -> unsized_same k p
  | Unsized p -> unsized_same k p
  | Before v -> R.smallest_def s v; R.smallest_def b v
  | Wide (v, w) -> wide_same k h.forms v w
  | Elevation | Uneven _ | Slope_grid | Slope_bytes -> ()

(* The two arrays with an input, as in [Grounded_terrain]. *)
let (paired @ total) (i : input) (w : window) (v : window) (g : {g : ground | ready i.a.corner (region_of i.outline) w g})
    (own : {g : ground | ready i.pixels (region_of i.outline) v g}) :
    {k : case | k.s === with_grounds i g own && k.b === bare i} =
  let k : pair = { s = with_grounds i g own; b = bare i; w; v } in
  bare_def i; with_grounds_def i g own; with_grounds_def i (nothing ()) (nothing ()); R.region_def k.b; served_def k; k

(* Figures are right with the arrays exactly when they are right without them. *)
let (same_figures @ total) (h : R.how) (i : input) (w : window) (v : window)
    (g : {g : ground | ready i.a.corner (region_of i.outline) w g})
    (own : {g : ground | ready i.pixels (region_of i.outline) v g}) (x : R.figures) :
    {u : unit | R.right h (with_grounds i g own) (R.Figures x) = is_answer h i (Figures x)} =
  let k = paired i w v g own in let f = x.labels in
  R.right_def h k.s (R.Figures x); is_answer_def h i (Figures x); all_same k h; G.all_same (terrain_case k) h.centres;
  scale_same k h.forms x.scale; counts_same k h.forms x.scale x.counts; terrain_same k h x.scale f.terrain;
  side_same k h x.scale Plains h.centres.of_plains h.centres.with_plains f.terrain.label f.terrain.safe f.plains;
  side_same k h x.scale Slopes h.centres.of_slopes h.centres.with_slopes f.terrain.label f.terrain.safe f.slopes

(* {1 The program} *)

let labels (h : R.how) (i : input) : {a : answer | is_answer h i a} =
  let b = bare i in let t = R.plain b in
  let refuse (r : {r : refusal | refusal_right h b r}) : {a : answer | is_answer h i a} =
    let a : answer = Refused r in ghost_ (is_answer_def h i a); a in
  if not (T.numbers t) then begin
    let r : refusal = Cover (G.Not T.Numbers) in
    ghost_ (T.right_def h.labels h.centres t (T.Refused T.Numbers); G.of_areas_def T.Numbers; R.of_a_map_def T.Numbers;
      G.refusal_right_def h.labels h.centres t (G.Not T.Numbers); refusal_right_def h b r);
    refuse r
  end else match G.find_both h.labels h.centres t with
    | None_for r ->
      ghost_ (G.of_outline_def r; refusal_right_def h b (Cover r); match r with G.Not q -> R.of_a_map_def q | _ -> ());
      refuse (Cover r)
    | Both (w, g, v, own) ->
      let s = with_grounds i g own in
      let a = Relief_join.labels h s in
      ghost_ (
        bare_def i; with_grounds_def i (nothing ()) (nothing ());
        let none = Terrain_labels.none in R.plain_def b; R.with_map_def b 0 0 none; T.region_def t; T.own_corner_def t;
        match a with
        | Refused r -> refusal_carried (paired i w v g own) h r
        | Figures x -> same_figures h i w v g own x);
      match a with Refused r -> refuse (refusal_of r) | Figures x -> Figures x

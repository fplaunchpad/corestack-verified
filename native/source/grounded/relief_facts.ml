(* What the contracts of [Grounded_terrain] and [Grounded_relief] say of a pixel, of an area and of a refusal. All of it
   follows from the contracts alone. *)
open Outline_spec
open Shared_terrain
open Plane
open Plane_facts

module G = Grounded_terrain
module T = Terrain_source

(* The contracts read each part of the input, and nothing else. *)
let (terrain_input_is @ total) (i : G.input) (g : ground) (own : ground) :
    {u : unit | let s = G.with_grounds i g own in s.outline === i.outline && s.a === i.a && s.b === i.b && s.c === i.c
      && s.landforms === i.landforms && s.number = i.number && s.ground === g && s.own_ground === own
      && G.bare i === G.with_grounds i (nothing ()) (nothing ())} = G.with_grounds_def i g own; G.bare_def i
let (relief_input_is @ total) (i : Grounded_relief.input) (g : ground) (own : ground) :
    {u : unit | let s = Grounded_relief.with_grounds i g own in s.outline === i.outline && s.a === i.a && s.b === i.b
      && s.c === i.c && s.elevation === i.elevation && s.pixels === i.pixels && s.slopes === i.slopes && s.number = i.number
      && s.ground === g && s.own_ground === own
      && Grounded_relief.bare i === Grounded_relief.with_grounds i (nothing ()) (nothing ())} =
  Grounded_relief.with_grounds_def i g own; Grounded_relief.bare_def i

(* A pixel counts 1 by number, and its ground area by area. *)
let (counts @ total) (c : corner) (r : int) : {u : unit | (G.count_in true c) r = 1 && (G.count_in false c) r = (area_in c) r} =
  G.count_in_def true c r; G.count_in_def false c r

(* By area an area is a sum of ground areas. *)
let (by_ground @ total) (at : (place -> int) @ total) (c : corner) (g : int) :
    {u : unit | let x = G.count_in false c in let y = area_in c in everywhere at x g = everywhere at y g} =
  let x = G.count_in false c in let y = area_in c in
  let (same @ total) (p : place) : {u : unit | at p = at p && (at p = 15 || x p.r = y p.r)} = counts c p.r in
  area_same at at x y g same

(* A window of the grid with the corner [c] that holds the outline. *)
let[@def] holds (c : corner) (o : region) (w : window) = Outline_answer.window_right (grid_of c) o w

(* The code of a pixel is 15 when it is outside, and less when it is inside. *)
let (terrain_codes @ total) (s : T.source) (d : Terrain_spec.side) (t : Terrain_spec.tie) (p : place) :
    {u : unit | let i = belongs (grid_of s.a.corner) (T.region s) p.r p.c in
      let own = belongs (grid_of (T.own_corner s)) (T.region s) p.r p.c in
      (if i then (T.relief_at s) p < 15 else (T.relief_at s) p = 15 && (T.side_at s d t) p = 15)
      && (if own then (T.form_at s) p < 15 else (T.form_at s) p = 15)} =
  T.grid_def s; T.own_grid_def s; let g = T.grid s in let o = T.region s in
  T.relief_at_def s p; T.form_at_def s p; T.side_at_def s d t p; Zone.meaning_def (belongs g o p.r p.c) (T.landform_under s p);
  Zone.meaning_def (belongs (T.own_grid s) o p.r p.c) (T.landform s p);
  Terrain_spec.code_def d t (belongs g o p.r p.c) ((T.relief_at s) p) (code_of g o s.a p) (code_of g o s.b p) (code_of g o s.c p)

(* Each pixel of a watershed with figures has its area on the ellipsoid, on both grids. *)
let (both_have @ total) (s : {s : T.source | G.all_grounded s}) (w : {w : window | holds s.a.corner (T.region s) w})
    (v : {w : window | holds (T.own_corner s) (T.region s) w}) (p : place) :
    {u : unit | (not (belongs (grid_of s.a.corner) (T.region s) p.r p.c) || has_its_area s.a.corner p.r)
      && (not (belongs (grid_of (T.own_corner s)) (T.region s) p.r p.c) || has_its_area (T.own_corner s) p.r)} =
  let o = T.region s in let cover = T.relief_at s in let form = T.form_at s in
  G.all_grounded_def s; holds_def s.a.corner o w; holds_def (T.own_corner s) o v;
  Outline_answer.window_right_def (grid_of s.a.corner) o w; Outline_answer.window_right_def (grid_of (T.own_corner s)) o v;
  let (one @ total) (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | cover { r; c } = 15} =
    beyond (grid_of s.a.corner) o w r c; terrain_codes s Plains Latest { r; c } in
  let (two @ total) (r : int) (c : {c : int | out v.row v.height v.col v.width r c}) : {u : unit | form { r; c } = 15} =
    beyond (grid_of (T.own_corner s)) o v r c; terrain_codes s Plains Latest { r; c } in
  pixel_has cover s.a.corner w one p; pixel_has form (T.own_corner s) v two p; terrain_codes s Plains Latest p

(* By area, an area of a landform is that of its pixels on the landforms' grid, and one of a side that of its pixels on the grid
   of the land cover. *)
let (terrain_areas @ total) (s : {s : T.source | not s.number}) (w : {w : window | holds s.a.corner (T.region s) w})
    (v : {w : window | holds (T.own_corner s) (T.region s) w}) (d : Terrain_spec.side) (t : Terrain_spec.tie) (g : int) :
    {u : unit | let form = T.form_at s in let side = T.side_at s d t in let own = T.own_corner s in let c = s.a.corner in
      Bigint.( = ) (Bigint.of_int (G.form_sum s g)) (Sum.area form own g v.row v.height v.col v.width)
      && Bigint.( = ) (Bigint.of_int (G.side_sum s d t g)) (Sum.area side c g w.row w.height w.col w.width)} =
  let o = T.region s in let form = T.form_at s in let side = T.side_at s d t in let own = T.own_corner s in let c = s.a.corner in
  holds_def c o w; holds_def own o v; Outline_answer.window_right_def (grid_of c) o w;
    Outline_answer.window_right_def (grid_of own) o v;
  let (one @ total) (r : int) (k : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | side { r; c = k } = 15} =
    beyond (grid_of c) o w r k; terrain_codes s d t { r; c = k } in
  let (two @ total) (r : int) (k : {c : int | out v.row v.height v.col v.width r c}) : {u : unit | form { r; c = k } = 15} =
    beyond (grid_of own) o v r k; terrain_codes s d t { r; c = k } in
  G.form_sum_def s g; G.side_sum_def s d t g; by_ground form own g; by_ground side c g;
  area_counts form own g v two; area_counts side c g w one

(* What figures say: all that is asked for is there. *)
let (terrain_has @ total) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (i : G.input)
    (x : {x : T.figures | G.is_answer rule c i (Figures x)}) :
    {u : unit | let s = G.bare i in G.all_grounded s && T.accepted c s && s.number = i.number && T.reached s
      && G.extent s <= Terrain_labels.most_ground () && (G.extent s <= 0 || 0 < G.own_extent s)} =
  G.is_answer_def rule c i (Figures x); G.bare_def i; G.with_grounds_def i (nothing ()) (nothing ());
  G.few_def (G.bare i); G.met_def (G.bare i)

let (relief_has @ total) (h : Relief_source.how) (i : Grounded_relief.input)
    (x : {x : Relief_source.figures | Grounded_relief.is_answer h i (Figures x)}) :
    {u : unit | let s = Grounded_relief.bare i in let p = Relief_source.plain s in
      G.all_grounded p && Relief_source.accepted h s && Relief_source.all_above s && Relief_source.all_sized s
      && Relief_source.scale_right s h.forms x.scale && Relief_source.counts_right s h.forms x.scale x.counts
      && G.extent p <= Terrain_labels.most_ground () && (G.extent p <= 0 || 0 < G.own_extent p)} =
  let p = Relief_source.plain (Grounded_relief.bare i) in Grounded_relief.is_answer_def h i (Figures x); G.few_def p; G.met_def p

(* Relief counts the pixels of its own landforms with the same areas. *)
let (relief_areas @ total) (h : Relief_source.how) (i : Grounded_relief.input)
    (x : {x : Relief_source.figures | Grounded_relief.is_answer h i (Figures x) && not i.number})
    (w : {w : window | holds i.a.corner (region_of i.outline) w}) (v : {w : window | holds i.pixels (region_of i.outline) w})
    (d : Terrain_spec.side) (t : Terrain_spec.tie) (g : int) :
    {u : unit | let s = Grounded_relief.bare i in let r = h.forms in
      let form = Relief_source.form_at s r x.scale in let side = Relief_source.side_at s r x.scale d t in
      G.all_grounded (Relief_source.plain s)
      && Bigint.( = ) (Bigint.of_int (Grounded_relief.form_sum s r x.scale g))
           (Sum.area form i.pixels g v.row v.height v.col v.width)
      && Bigint.( = ) (Bigint.of_int (Grounded_relief.side_sum s r x.scale d t g))
           (Sum.area side i.a.corner g w.row w.height w.col w.width)} =
  let s = Grounded_relief.bare i in let r = h.forms in let o = region_of i.outline in let own = i.pixels in let c = i.a.corner in
  let form = Relief_source.form_at s r x.scale in let side = Relief_source.side_at s r x.scale d t in
  Grounded_relief.is_answer_def h i (Figures x); Grounded_relief.bare_def i;
  Grounded_relief.with_grounds_def i (nothing ()) (nothing ());
  holds_def c o w; holds_def own o v; Outline_answer.window_right_def (grid_of c) o w;
    Outline_answer.window_right_def (grid_of own) o v;
  let k : Grounded_relief.alike = { s; b = s; w; v } in Grounded_relief.grids_same k;
  let (one @ total) (y : int) (z : {c : int | out w.row w.height w.col w.width y c}) : {u : unit | side { r = y; c = z } = 15} =
    beyond (grid_of c) o w y z; Grounded_relief.codes_same k r x.scale d t { r = y; c = z } in
  let (two @ total) (y : int) (z : {c : int | out v.row v.height v.col v.width y c}) : {u : unit | form { r = y; c = z } = 15} =
    beyond (grid_of own) o v y z; Grounded_relief.codes_same k r x.scale d t { r = y; c = z } in
  Grounded_relief.form_sum_def s r x.scale g; Grounded_relief.side_sum_def s r x.scale d t g; by_ground form own g;
    by_ground side c g;
  area_counts form own g v two; area_counts side c g w one

let[@def] terrain_reason (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : T.source) (r : G.refusal) =
  match r with
  | Not (T.Ground _) -> false | Not (T.Own_ground _) -> false | Not r -> T.right rule c s (T.Refused r)
  | Large -> not (G.few s)
  | Unseen -> 0 < G.extent s && G.own_extent s <= 0
  | No_area (w, l) -> is_bare s.a.corner w l && Outline_answer.right (grid_of s.a.corner) (T.region s) (Outline w)
  | No_own_area (w, l) -> is_bare (T.own_corner s) w l && Outline_answer.right (grid_of (T.own_corner s)) (T.region s) (Outline w)

let (terrain_reasons @ total) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : T.source)
    (r : {r : G.refusal | G.refusal_right rule c s r}) : {u : unit | terrain_reason rule c s r} =
  G.refusal_right_def rule c s r; terrain_reason_def rule c s r; G.met_def s; T.numbers_def s;
  match r with
  | Not q -> G.of_areas_def q
  | No_area (w, l) -> bare_row s.a.corner (T.region s) w l
  | No_own_area (w, l) -> bare_row (T.own_corner s) (T.region s) w l
  | Large | Unseen -> ()

(* What a refusal says is so, for terrain and for relief. *)
let (terrain_reasons_hold @ total) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (i : G.input)
    (r : {r : G.refusal | G.is_answer rule c i (Refused r)}) : {u : unit | terrain_reason rule c (G.bare i) r} =
  G.is_answer_def rule c i (Refused r); terrain_reasons rule c (G.bare i) r

let (relief_reasons_hold @ total) (h : Relief_source.how) (i : Grounded_relief.input)
    (r : {r : Grounded_relief.refusal | Grounded_relief.is_answer h i (Refused r)}) :
    {u : unit | let s = Grounded_relief.bare i in match r with
      | Not (Relief_source.Cover _) -> false | Not q -> Relief_source.right h s (Relief_source.Refused q)
      | Cover q -> terrain_reason h.labels h.centres (Relief_source.plain s) q} =
  Grounded_relief.is_answer_def h i (Refused r); Grounded_relief.refusal_right_def h (Grounded_relief.bare i) r;
  match r with Not _ -> () | Cover q -> terrain_reasons h.labels h.centres (Relief_source.plain (Grounded_relief.bare i)) q

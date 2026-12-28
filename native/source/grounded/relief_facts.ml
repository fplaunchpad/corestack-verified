(* What the contracts of [Grounded_terrain] and [Grounded_relief] say of a pixel, of an area and of a refusal. All of it
   follows from the contracts alone. *)
open Outline_spec
open Shared_sums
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
      let x = area_in c in let y = area_in own in
      Bigint.( = ) (Bigint.of_int (T.form_area s y g)) (area_of_code form own g v.row v.height v.col v.width)
      && Bigint.( = ) (Bigint.of_int (T.side_area s x d t g)) (area_of_code side c g w.row w.height w.col w.width)} =
  let o = T.region s in let form = T.form_at s in let side = T.side_at s d t in let own = T.own_corner s in let c = s.a.corner in
  holds_def c o w; holds_def own o v; Outline_answer.window_right_def (grid_of c) o w;
    Outline_answer.window_right_def (grid_of own) o v;
  let (one @ total) (r : int) (k : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | side { r; c = k } = 15} =
    beyond (grid_of c) o w r k; terrain_codes s d t { r; c = k } in
  let (two @ total) (r : int) (k : {c : int | out v.row v.height v.col v.width r c}) : {u : unit | form { r; c = k } = 15} =
    beyond (grid_of own) o v r k; terrain_codes s d t { r; c = k } in
  let x = area_in c in let y = area_in own in
  T.form_area_def s y g; T.side_area_def s x d t g; amount_def false form y g; amount_def false side x g;
  area_counts form own g v two; area_counts side c g w one

(* What figures say: all that is asked for is there, and they are of the areas of the rows of both grids. *)
let (terrain_has @ total) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (i : G.input)
    (x : {x : T.figures | G.is_answer rule c i (Figures x)}) :
    {u : unit | let s = G.bare i in let ground = area_in i.a.corner in let own = area_in (T.own_corner s) in
      G.all_grounded s && T.accepted c s && s.number = i.number && T.reached s
      && T.size s ground <= Terrain_labels.most_ground () && (T.size s ground <= 0 || 0 < T.own_size s own)
      && T.figures_right rule c s ground own x} =
  let s = G.bare i in let ground = area_in i.a.corner in let own = area_in (T.own_corner s) in
  G.is_answer_def rule c i (Figures x); G.bare_def i; G.with_grounds_def i (nothing ()) (nothing ());
  T.figures_right_def rule c s ground own x; T.small_def s ground own; T.seen_def s ground own

let (relief_has @ total) (h : Relief_source.how) (i : Grounded_relief.input)
    (x : {x : Relief_source.figures | Grounded_relief.is_answer h i (Figures x)}) :
    {u : unit | let s = Grounded_relief.bare i in let p = Relief_source.plain s in
      let ground = area_in i.a.corner in let own = area_in i.pixels in G.all_grounded p && Relief_source.accepted h s
          && Relief_source.all_above s && Relief_source.all_sized s
      && Relief_source.scale_right s h.forms x.scale && Relief_source.counts_right s h.forms x.scale x.counts
      && T.size p ground <= Terrain_labels.most_ground () && (T.size p ground <= 0 || 0 < T.own_size p own)
      && Relief_source.figures_right h s ground own x} =
  let s = Grounded_relief.bare i in let p = Relief_source.plain s in
  let ground = area_in i.a.corner in let own = area_in i.pixels in
  relief_input_is i (nothing ()) (nothing ()); Grounded_relief.is_answer_def h i (Figures x);
  Relief_source.figures_right_def h s ground own x; T.small_def p ground own; T.seen_def p ground own

(* Outside the windows no pixel has a code of relief either. *)
let (relief_outside @ total) (s : Relief_source.source) (r : Landforms.rule) (x : Relief_source.scale) (d : Terrain_spec.side)
    (t : Terrain_spec.tie) (w : {w : window | Outline_answer.window_right (Relief_source.grid s) (Relief_source.region s) w})
    (v : {v : window | Outline_answer.window_right (Relief_source.own_grid s) (Relief_source.region s) v}) (row : int)
    (col : int) :
    {u : unit | (not (out w.row w.height w.col w.width row col) || (Relief_source.side_at s r x d t) { r = row; c = col } = 15)
      && (not (out v.row v.height v.col v.width row col) || (Relief_source.form_at s r x) { r = row; c = col } = 15)} =
  let open Relief_source in let p = { r = row; c = col } in let g = grid s in let o = region s in
  (if out w.row w.height w.col w.width row col then beyond g o w row col else ());
  (if out v.row v.height v.col v.width row col then beyond (own_grid s) o v row col else ());
  form_at_def s r x p; side_at_def s r x d t p; Zone.meaning_def false ((landform_at s r x) p);
  Terrain_spec.code_def d t false (relief_at s r x p) (code_of g o s.a p) (code_of g o s.b p) (code_of g o s.c p)

(* Relief counts the pixels of its own landforms with the same areas. *)
let (relief_areas @ total) (h : Relief_source.how) (i : Grounded_relief.input)
    (x : {x : Relief_source.figures | Grounded_relief.is_answer h i (Figures x) && not i.number})
    (w : {w : window | holds i.a.corner (region_of i.outline) w}) (v : {w : window | holds i.pixels (region_of i.outline) w})
    (d : Terrain_spec.side) (t : Terrain_spec.tie) (g : int) :
    {u : unit | let s = Grounded_relief.bare i in let r = h.forms in
      let form = Relief_source.form_at s r x.scale in let side = Relief_source.side_at s r x.scale d t in
      let ground = area_in i.a.corner in let own = area_in i.pixels in
      G.all_grounded (Relief_source.plain s)
      && Bigint.( = ) (Bigint.of_int (amount s.number form own g))
           (area_of_code form i.pixels g v.row v.height v.col v.width)
      && Bigint.( = ) (Bigint.of_int (amount s.number side ground g))
           (area_of_code side i.a.corner g w.row w.height w.col w.width)} =
  let s = Grounded_relief.bare i in let r = h.forms in let o = region_of i.outline in let own = i.pixels in let c = i.a.corner in
  let form = Relief_source.form_at s r x.scale in let side = Relief_source.side_at s r x.scale d t in
  Grounded_relief.is_answer_def h i (Figures x); Grounded_relief.bare_def i;
  Grounded_relief.with_grounds_def i (nothing ()) (nothing ());
  holds_def c o w; holds_def own o v; Outline_answer.window_right_def (grid_of c) o w;
    Outline_answer.window_right_def (grid_of own) o v;
  Relief_source.grid_def s; Relief_source.own_grid_def s; Relief_source.region_def s;
  let (one @ total) (y : int) (z : {c : int | out w.row w.height w.col w.width y c}) : {u : unit | side { r = y; c = z } = 15} =
    relief_outside s r x.scale d t w v y z in
  let (two @ total) (y : int) (z : {c : int | out v.row v.height v.col v.width y c}) : {u : unit | form { r = y; c = z } = 15} =
    relief_outside s r x.scale d t w v y z in
  let ground = area_in c in let area = area_in own in amount_def false form area g; amount_def false side ground g;
  area_counts form own g v two; area_counts side c g w one

let[@def] terrain_reason (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : T.source) (r : G.refusal) =
  match r with
  | Not (T.Ground _) -> false | Not (T.Own_ground _) -> false | Not r -> T.right rule c s (T.Refused r)
  | Large -> let ground = area_in s.a.corner in let own = area_in (T.own_corner s) in not (T.small s ground own)
  | Unseen -> let ground = area_in s.a.corner in let own = area_in (T.own_corner s) in
    0 < T.size s ground && T.own_size s own <= 0
  | No_area (w, l) -> is_bare s.a.corner w l && Outline_answer.right (grid_of s.a.corner) (T.region s) (Outline w)
  | No_own_area (w, l) -> is_bare (T.own_corner s) w l && Outline_answer.right (grid_of (T.own_corner s)) (T.region s) (Outline w)

let (terrain_reasons @ total) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : T.source)
    (r : {r : G.refusal | G.refusal_right rule c s r}) : {u : unit | terrain_reason rule c s r} =
  let ground = area_in s.a.corner in let own = area_in (T.own_corner s) in
  G.refusal_right_def rule c s r; terrain_reason_def rule c s r; T.seen_def s ground own; T.numbers_def s;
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

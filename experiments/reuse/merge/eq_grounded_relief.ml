(* The contract of grounded_relief.ml is what it was, for every input and every answer. *)
open Shared_terrain
open Relief_source
open Old_grounded_relief
open Plane
module T = Terrain_source
module W = Eq_weights

let (forms @ total) (s : source) (r : Landforms.rule) (x : scale) (g : int) :
    {u : unit | let ground = area_in s.a.corner in let own = area_in s.pixels in let at = form_at s r x in o_form_sum s r x g = amount s.number at own g} =
  let ground = area_in s.a.corner in let own = area_in s.pixels in let at = form_at s r x in let w = Old_grounded_terrain.o_count_in s.number s.pixels in
  let (is @ total) (r : int) : {u : unit | w r = (if s.number then 1 else own r)} = Old_grounded_terrain.o_count_in_def s.number s.pixels r in
  o_form_sum_def s r x g; W.weighed s.number at w own g is
let (sides @ total) (s : source) (r : Landforms.rule) (x : scale) (d : Terrain_spec.side) (t : Terrain_spec.tie) (g : int) :
    {u : unit | let ground = area_in s.a.corner in let own = area_in s.pixels in let at = side_at s r x d t in o_side_sum s r x d t g = amount s.number at ground g} =
  let ground = area_in s.a.corner in let own = area_in s.pixels in let at = side_at s r x d t in let w = Old_grounded_terrain.o_count_in s.number s.a.corner in
  let (is @ total) (r : int) : {u : unit | w r = (if s.number then 1 else ground r)} = Old_grounded_terrain.o_count_in_def s.number s.a.corner r in
  o_side_sum_def s r x d t g; W.weighed s.number at w ground g is
let rec (kinds @ total) (s : source) (r : Landforms.rule) (x : scale) (k : int) (g : int) :
    {u : unit | let ground = area_in s.a.corner in let own = area_in s.pixels in let at = form_at s r x in o_kind_sum s r x k g = T.kind_total s.number at own k g} =
  let ground = area_in s.a.corner in let own = area_in s.pixels in let at = form_at s r x in
  o_kind_sum_def s r x k g; T.kind_total_def s.number at own k g;
  if g <= 0 then () else begin kinds s r x k (g - 1); forms s r x (g - 1) end
[@@decreases let g : int = g in if 0 < g then g else 0]
let (plain_is @ total) (s : source) : {u : unit | let t = plain s in t.ground === s.ground && t.own_ground === s.own_ground
    && t.number = s.number && t.a === s.a && T.own_corner t === s.pixels} =
  plain_def s; with_map_def s 0 0 Terrain_labels.none; T.own_corner_def (plain s)
let (terrains @ total) (h : how) (s : source) (x : scale) (f : Terrain_labels.figures) :
    {u : unit | let ground = area_in s.a.corner in let own = area_in s.pixels in let at = form_at s h.forms x in let total = T.form_area (plain s) own 15 in
      o_terrain_is h s x f = T.terrain_right h.centres s.number at own total f} =
  let ground = area_in s.a.corner in let own = area_in s.pixels in let r = h.forms in let at = form_at s r x in let total = T.form_area (plain s) own 15 in
  o_terrain_is_def h s x f; T.terrain_right_def h.centres s.number at own total f; plain_is s; Eq_grounded_terrain.forms (plain s) 15;
  kinds s r x 0 15; kinds s r x 1 15; kinds s r x 2 15; kinds s r x 3 15; kinds s r x 4 15
let (both @ total) (h : how) (s : source) (x : scale) (d : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) :
    {u : unit | let ground = area_in s.a.corner in let own = area_in s.pixels in let p = plain s in let at = side_at s h.forms x d h.labels.tie in o_side_is h s x d centres list label sure f
      = T.side_right h.labels s.number at ground (T.cover_area p ground 15) (T.size p ground) d centres list label sure f} =
  let ground = area_in s.a.corner in let own = area_in s.pixels in let p = plain s in let t = h.labels.tie in let at = side_at s h.forms x d t in
  o_side_is_def h s x d centres list label sure f; plain_is s; Eq_grounded_terrain.covers p 15; Eq_grounded_terrain.sizes p;
  T.side_right_def h.labels s.number at ground (T.cover_area p ground 15) (T.size p ground) d centres list label sure f;
  let r = h.forms in
  sides s r x d t 1; sides s r x d t 2; sides s r x d t 3; sides s r x d t 4; sides s r x d t 5; sides s r x d t 6;
  sides s r x d t 7; sides s r x d t 8; sides s r x d t 9; sides s r x d t 11; sides s r x d t 12; sides s r x d t 13
let (figures @ total) (h : how) (s : source) (y : figures) :
    {u : unit | let ground = area_in s.a.corner in let own = area_in s.pixels in let p = plain s in let f = y.labels in let x = y.scale in figures_right h s ground own y
      = (T.small p ground own && T.seen p ground own && all_above s && all_sized s && scale_right s h.forms x
        && counts_right s h.forms x y.counts && o_terrain_is h s x f.terrain
        && o_side_is h s x Plains h.centres.of_plains h.centres.with_plains f.terrain.label f.terrain.safe f.plains
        && o_side_is h s x Slopes h.centres.of_slopes h.centres.with_slopes f.terrain.label f.terrain.safe f.slopes)} =
  let ground = area_in s.a.corner in let own = area_in s.pixels in let f = y.labels in let x = y.scale in
  figures_right_def h s ground own y; terrains h s x f.terrain;
  both h s x Plains h.centres.of_plains h.centres.with_plains f.terrain.label f.terrain.safe f.plains;
  both h s x Slopes h.centres.of_slopes h.centres.with_slopes f.terrain.label f.terrain.safe f.slopes

module G = Grounded_relief
let (refusals @ total) (h : how) (s : source) (r : G.refusal) : {u : unit | o_refusal_right h s r = G.refusal_right h s r} =
  o_refusal_right_def h s r; G.refusal_right_def h s r;
  match r with
  | Not q -> Eq_relief.same h s (Refused q)
  | Cover q -> Eq_grounded_terrain.refusals h.labels h.centres (plain s) q
let (same @ total) (h : how) (i : G.input) (a : G.answer) : {u : unit | o_is_answer h i a = G.is_answer h i a} =
  let s = G.bare i in
  o_is_answer_def h i a; G.is_answer_def h i a; plain_is s; Eq_grounded_terrain.sizes (plain s);
  match a with Figures y -> figures h s y | Refused r -> refusals h s r

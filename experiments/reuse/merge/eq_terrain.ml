(* The contract of terrain_source.ml is what it was, for every source and every answer. *)
open Shared_terrain
open Terrain_source
open Old_terrain

module W = Eq_weights

let (forms @ total) (s : source) (g : int) : {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in o_form_area s g = form_area s own g} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = form_at s in let w = o_weigh s.number s.own_ground in
  let (is @ total) (r : int) : {u : unit | w r = (if s.number then 1 else own r)} = o_weigh_def s.number s.own_ground r in
  o_form_area_def s g; form_area_def s own g; W.weighed s.number at w own g is
let (covers @ total) (s : source) (g : int) : {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in o_cover_area s g = cover_area s ground g} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = relief_at s in let w = o_weigh s.number s.ground in
  let (is @ total) (r : int) : {u : unit | w r = (if s.number then 1 else ground r)} = o_weigh_def s.number s.ground r in
  o_cover_area_def s g; cover_area_def s ground g; W.weighed s.number at w ground g is
let (sides @ total) (s : source) (d : Terrain_spec.side) (t : Terrain_spec.tie) (g : int) :
    {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = side_at s d t in o_side_area s d t g = amount s.number at ground g} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = side_at s d t in let w = o_weigh s.number s.ground in
  let (is @ total) (r : int) : {u : unit | w r = (if s.number then 1 else ground r)} = o_weigh_def s.number s.ground r in
  o_side_area_def s d t g; W.weighed s.number at w ground g is
let (sizes @ total) (s : source) : {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in o_size s = size s ground && o_own_size s = own_size s own
    && o_small s = small s ground own && o_seen s = seen s ground own} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in
  o_size_def s; o_own_size_def s; size_def s ground; own_size_def s own; o_small_def s; o_seen_def s;
  small_def s ground own; seen_def s ground own; forms s 15; covers s 15
let rec (kinds @ total) (s : source) (k : int) (g : int) :
    {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = form_at s in o_kind_total s k g = kind_total s.number at own k g} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = form_at s in
  o_kind_total_def s k g; kind_total_def s.number at own k g;
  if g <= 0 then () else begin kinds s k (g - 1); forms s (g - 1); form_area_def s own (g - 1) end
[@@decreases let g : int = g in if 0 < g then g else 0]
let (terrains @ total) (c : Terrain_spec.centres) (s : source) (f : Terrain_labels.figures) :
    {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = form_at s in o_terrain_right c s f = terrain_right c s.number at own (form_area s own 15) f} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = form_at s in
  o_terrain_right_def c s f; terrain_right_def c s.number at own (form_area s own 15) f; forms s 15;
  kinds s 0 15; kinds s 1 15; kinds s 2 15; kinds s 3 15; kinds s 4 15
let (both @ total) (rule : Terrain_spec.rule) (s : source) (d : Terrain_spec.side) (centres : Terrain_spec.points)
    (list : int iarray) (label : int) (sure : bool) (f : Terrain_labels.figures) :
    {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = side_at s d rule.tie in o_side_right rule s d centres list label sure f
      = side_right rule s.number at ground (cover_area s ground 15) (size s ground) d centres list label sure f} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in let at = side_at s d rule.tie in let t = rule.tie in
  o_side_right_def rule s d centres list label sure f;
  side_right_def rule s.number at ground (cover_area s ground 15) (size s ground) d centres list label sure f;
  covers s 15; sizes s; sides s d t 1; sides s d t 2; sides s d t 3; sides s d t 4; sides s d t 5; sides s d t 6;
  sides s d t 7; sides s d t 8; sides s d t 9; sides s d t 11; sides s d t 12; sides s d t 13
let (figures @ total) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source) (x : figures) :
    {u : unit | let ground = ground_at s.ground in let own = ground_at s.own_ground in figures_right rule c s ground own x = (reached s && o_small s && o_seen s && o_terrain_right c s x.terrain
      && o_side_right rule s Plains c.of_plains c.with_plains x.terrain.label x.terrain.safe x.plains
      && o_side_right rule s Slopes c.of_slopes c.with_slopes x.terrain.label x.terrain.safe x.slopes)} =
  let ground = ground_at s.ground in let own = ground_at s.own_ground in
  figures_right_def rule c s ground own x; sizes s; terrains c s x.terrain;
  both rule s Plains c.of_plains c.with_plains x.terrain.label x.terrain.safe x.plains;
  both rule s Slopes c.of_slopes c.with_slopes x.terrain.label x.terrain.safe x.slopes

let (same @ total) (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : source) (a : answer) :
    {u : unit | o_right rule c s a = right rule c s a} =
  o_right_def rule c s a; right_def rule c s a; sizes s; match a with Figures x -> figures rule c s x | Refused _ -> ()

(* Terrain and labels from the heights of the land without ground areas in the input: ../relief with the areas of the rows of
   both grids worked out from their corners. Definition, laws and code.

   What [Relief_source] says of heights, rings, slopes, landforms, numbers of pixels and figures is used as it is, with
   these areas.
   The width and height of a pixel of the heights in millimetres, by which slopes come from them, stay in the input. *)
open Values
open Shared_terrain
open Plane
module L = Landforms_spec
module T = Terrain_source
module R = Relief_source
module G = Grounded_terrain

(* {1 What goes in}  As in [Relief_source], without the ground areas. *)
type input = {
  outline : outline; a : file; b : file; c : file; elevation : R.elevation; pixels : corner; slopes : R.slopes; number : bool }

let[@def] with_grounds (i : input) (g : ground) (own : ground) : R.source =
  { outline = i.outline; a = i.a; b = i.b; c = i.c; elevation = i.elevation; pixels = i.pixels; slopes = i.slopes; ground = g;
    own_ground = own; number = i.number }
let[@def] bare (i : input) : R.source = with_grounds i (nothing ()) (nothing ())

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
  | Figures x -> let ground = area_in s.a.corner in let own = area_in s.pixels in
    R.accepted h s && G.all_grounded (R.plain s) && R.figures_right h s ground own x

(* {1 The program} *)

let labels (h : R.how) (i : input) : {a : answer | is_answer h i a} =
  let s = bare i in let t = R.plain s in
  let refuse (r : {r : refusal | refusal_right h s r}) : {a : answer | is_answer h i a} =
    let a : answer = Refused r in ghost_ (is_answer_def h i a); a in
  (* For a reason in which no ground area is. *)
  let early (r : {r : R.refusal | R.right h s (R.Refused r) && Relief_join.early r}) : {a : answer | is_answer h i a} =
    let x : refusal = match r with R.Cover q -> Cover (G.Not q) | r -> Not r in
    ghost_ (refusal_right_def h s x; Relief_join.early_def r; R.right_def h s (R.Refused r);
      match r with R.Cover q -> G.of_areas_def q; G.refusal_right_def h.labels h.centres t (G.Not q) | _ -> ());
    refuse x in
  match Relief_join.checked h s with
  | Some r -> early r
  | None ->
    ghost_ (R.accepted_def h s; T.accepted_def h.centres t; Relief_join.grids_of s);
    match G.find_both h.labels h.centres t with
    | None_for r ->
      ghost_ (G.of_outline_def r; refusal_right_def h s (Cover r); match r with G.Not q -> R.of_a_map_def q | _ -> ());
      refuse (Cover r)
    | Both (w, g, v, own) ->
      let at = area_in s.a.corner in let own_at = area_in s.pixels in
      ghost_ (G.covered t w g v own; ready_def s.a.corner (R.region s) w g; ready_def s.pixels (R.region s) v own; R.grid_def s;
        R.own_grid_def s);
      match Relief_join.landforms h s v w with
      | Stop r -> early r
      | Map (d, codes) ->
        let a = Relief_join.figures h s at own_at d codes g own in
        ghost_ (Relief_join.outcome_def h s at own_at a);
        match a with
        | Told x -> ghost_ (is_answer_def h i (Figures x)); Figures x
        | Large -> ghost_ (G.refusal_right_def h.labels h.centres t G.Large; refusal_right_def h s (Cover G.Large));
          refuse (Cover G.Large)
        | Unseen -> ghost_ (G.refusal_right_def h.labels h.centres t G.Unseen; refusal_right_def h s (Cover G.Unseen));
          refuse (Cover G.Unseen)

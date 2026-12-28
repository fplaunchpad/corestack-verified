(* Terrain and labels of land cover without ground areas in the input: ../terrain with the areas of the rows of both grids
   worked out from their corners. Definition, laws and code.

   What [Terrain_source] says of codes, landforms, numbers, years, grids and figures is used as it is, with these areas. *)
open Outline_spec
open Values
open Shared_terrain
open Plane
module T = Terrain_source

(* {1 What goes in}  As in [Terrain_source], without the ground areas. *)
type input = { outline : outline; a : file; b : file; c : file; landforms : T.landforms; number : bool }

let[@def] with_grounds (i : input) (g : ground) (own : ground) : T.source =
  { outline = i.outline; a = i.a; b = i.b; c = i.c; landforms = i.landforms; ground = g; own_ground = own; number = i.number }
let[@def] bare (i : input) : T.source = with_grounds i (nothing ()) (nothing ())

(* {1 Answers} *)

(* Each pixel of the watershed has a ground area, on both grids. *)
let[@def] all_grounded (s : T.source) = all_have (T.relief_at s) s.a.corner && all_have (T.form_at s) (T.own_corner s)

type refusal =
  | Not of T.refusal                       (* for a reason of [Terrain_source] in which no area is *)
  | Large
  | Unseen
  | No_area of window * Earth.lack         (* a row of the smallest window has pixels without an area, and why *)
  | No_own_area of window * Earth.lack     (* the same on the landforms' grid *)

let[@def] of_areas (r : T.refusal) = match r with Ground _ -> true | Own_ground _ -> true | Large -> true | Unseen -> true
    | _ -> false

let[@def] refusal_right (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : T.source) (r : refusal) =
  match r with
  | Not r -> not (of_areas r) && T.right rule c s (T.Refused r)
  | Large -> let ground = area_in s.a.corner in let own = area_in (T.own_corner s) in not (T.small s ground own)
  | Unseen -> let ground = area_in s.a.corner in let own = area_in (T.own_corner s) in not (T.seen s ground own)
  | No_area (w, l) -> T.numbers s && lacks_area s.a.corner (T.region s) w l
  | No_own_area (w, l) -> T.numbers s && lacks_area (T.own_corner s) (T.region s) w l

type answer = Figures of T.figures | Refused of refusal

let[@def] is_answer (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (i : input) (a : answer) =
  let s = bare i in
  match a with
  | Refused r -> refusal_right rule c s r
  | Figures x -> let ground = area_in s.a.corner in let own = area_in (T.own_corner s) in
    T.accepted c s && all_grounded s && T.figures_right rule c s ground own x

(* {1 The program} *)

(* The reasons for which an outline has no list. *)
let[@def] of_outline (r : refusal) =
  match r with Not (Outline _) -> true | Not (Own_outline _) -> true | No_area _ -> true | No_own_area _ -> true | _ -> false

(* The lists for both grids, or why there are none. *)
type areas = Both of window * Zone.areas * window * Zone.areas | None_for of refusal

let find_both (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : {s : T.source | T.numbers s}) :
    {a : areas | match a with
      | Both (w, g, v, own) -> ready s.a.corner (T.region s) w g && ready (T.own_corner s) (T.region s) v own
      | None_for r -> refusal_right rule c s r && of_outline r} =
  let o = T.region s in
  ghost_ (T.numbers_def s; T.grid_def s; T.own_grid_def s);
  let none (r : {r : refusal | refusal_right rule c s r && (match r with Not (T.Outline _) -> true | Not (T.Own_outline _) -> true
      | No_area _ -> true | No_own_area _ -> true | _ -> false)}) :
      {a : areas | match a with Both _ -> false | None_for r -> refusal_right rule c s r && of_outline r} =
    ghost_ (of_outline_def r); None_for r in
  match find s.a.corner o with
  | Outside a ->
    ghost_ (T.shows_def (T.grid s) o a; T.right_def rule c s (T.Refused (T.Outline a)); of_areas_def (T.Outline a);
      refusal_right_def rule c s (Not (T.Outline a)));
    none (Not (T.Outline a))
  | Bare (w, l) -> ghost_ (refusal_right_def rule c s (No_area (w, l))); none (No_area (w, l))
  | Found (w, g) ->
    match find (T.own_corner s) o with
    | Outside a ->
      ghost_ (T.shows_def (T.own_grid s) o a; T.right_def rule c s (T.Refused (T.Own_outline a)); of_areas_def (T.Own_outline a);
        refusal_right_def rule c s (Not (T.Own_outline a)));
      none (Not (T.Own_outline a))
    | Bare (v, l) -> ghost_ (refusal_right_def rule c s (No_own_area (v, l))); none (No_own_area (v, l))
    | Found (v, own) -> Both (w, g, v, own)

(* Each pixel of the watershed has an area then. *)
let (covered @ total) (s : T.source) (w : window) (g : {a : Zone.areas | ready s.a.corner (T.region s) w a}) (v : window)
    (own : {a : Zone.areas | ready (T.own_corner s) (T.region s) v a}) :
    {u : unit | all_grounded s && Outline_answer.window_right (T.grid s) (T.region s) w
      && Outline_answer.window_right (T.own_grid s) (T.region s) v && Iarray.length g = w.height && Iarray.length own = v.height
      && cells_are g (area_in s.a.corner) w.row w.height && cells_are own (area_in (T.own_corner s)) v.row v.height} =
  let c = s.a.corner in let d = T.own_corner s in let o = T.region s in let x = no_area c in let y = no_area d in
  T.grid_def s; T.own_grid_def s; ready_def c o w g; ready_def d o v own; ready_is c o w g 0; ready_is d o v own 0;
  let (has @ total) (r : {r : int | w.row <= r && r < w.row + w.height}) : {u : unit | x r = 0} = ready_is c o w g r in
  let (own_has @ total) (r : {r : int | v.row <= r && r < v.row + v.height}) : {u : unit | y r = 0} = ready_is d o v own r in
  Terrain_join.covers s w v x y has own_has; all_grounded_def s; all_have_def (T.relief_at s) c; all_have_def (T.form_at s) d

let labels (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (i : input) : {a : answer | is_answer rule c i a} =
  let s = bare i in
  let refuse (r : {r : refusal | refusal_right rule c s r}) : {a : answer | is_answer rule c i a} =
    let a : answer = Refused r in ghost_ (is_answer_def rule c i a); a in
  match Terrain_join.checked rule c s with
  | Some r -> ghost_ (of_areas_def r; refusal_right_def rule c s (Not r)); refuse (Not r)
  | None ->
    ghost_ (T.accepted_def c s);
    match find_both rule c s with
    | None_for r -> refuse r
    | Both (w, g, v, own) ->
      let at = area_in s.a.corner in let own_at = area_in (T.own_corner s) in
      ghost_ (covered s w g v own);
      let a = Terrain_join.figures rule c s at own_at w v g own in
      ghost_ (Terrain_join.outcome_def rule c s at own_at a);
      match a with
      | Figures x -> ghost_ (is_answer_def rule c i (Figures x)); Figures x
      | Refused r ->
        let r : refusal = match r with Large -> Large | Unseen -> Unseen | r -> Not r in
        ghost_ (refusal_right_def rule c s r; match r with Not q -> of_areas_def q; T.right_def rule c s (T.Refused q) | _ -> ());
        refuse r

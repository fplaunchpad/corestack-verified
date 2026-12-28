(* Areas of change of land cover without ground areas in the input: ../change with the area of each row worked out from the
   corner of the first raster. Definition, laws and code.

   What [Change_source] says of codes, numbers, years and grids is used as it is. *)
open Shared_terrain
open Change_source
open Plane

(* {1 What goes in}  As in [Change_source], without the ground areas. *)
type input = { outline : outline; a : file; b : file; c : file; d : file; e : file; f : file }

let[@def] with_ground (i : input) (g : ground) : source =
  { outline = i.outline; a = i.a; b = i.b; c = i.c; d = i.d; e = i.e; f = i.f; ground = g }

(* The source for the definitions of [Change_source] that use no area. It has none. *)
let[@def] bare (i : input) : source = with_ground i (nothing ())

(* {1 Answers} *)

type refusal =
  | Not of Change_source.refusal              (* for a reason of [Change_source], which is not a ground area *)
  | No_area of window * Earth.lack            (* a row of the smallest window has pixels without an area, and why *)
type answer = Figures of figures | Refused of refusal

let[@def] refusal_right (i : input) (r : refusal) =
  match r with
  | Not (Ground _) -> false
  | Not r -> Change_source.right (bare i) (Refused r)
  | No_area (w, l) -> accepted (bare i) && lacks_area i.a.corner (region (bare i)) w l

let[@def] is_answer (i : input) (a : answer) =
  match a with
  | Refused r -> refusal_right i r
  | Figures x -> let s = bare i in let ground = area_in i.a.corner in
    accepted s && all_have (code_at s 0) i.a.corner && figures_right s ground x

(* {1 The program} *)

let change (i : input) : {a : answer | is_answer i a} =
  let s = bare i in let c = i.a.corner in let o = region s in
  let refuse (r : {r : refusal | refusal_right i r}) : {a : answer | is_answer i a} =
    let a : answer = Refused r in ghost_ (is_answer_def i a); a in
  match Change_join.checked s with
  | Some r -> ghost_ (refusal_right_def i (Not r)); refuse (Not r)
  | None ->
    ghost_ (accepted_def s; numbers_def s; bare_def i; with_ground_def i (nothing ()); grid_def s);
    match find c o with
    | Outside a -> ghost_ (Change_source.right_def s (Refused (Outline a)); refusal_right_def i (Not (Outline a)));
      refuse (Not (Outline a))
    | Bare (v, l) -> ghost_ (refusal_right_def i (No_area (v, l))); refuse (No_area (v, l))
    | Found (w, cells) ->
      ghost_ (ready_def c o w cells; ready_is c o w cells 0);
      let ground = area_in c in let x = Change_join.figures s ground w cells in
      ghost_ (
        let lack = no_area c in
        let (has @ total) (r : {r : int | w.row <= r && r < w.row + w.height}) : {u : unit | lack r = 0} =
          ready_is c o w cells r in
        Change_join.covers s w lack has; all_have_def (code_at s 0) c; is_answer_def i (Figures x));
      Figures x

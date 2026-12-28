(* From what the program returns to the laws of the other files, and to the theorems of lean/Results.lean, which hold for areas of 1
   to 10^15 square centimetres and latitudes of up to 60 degrees. *)
open Bigint
open Program_spec

let[@def] lean_holds (y : t) (a : t) = -60_000_000_000Z <= y && y <= 60_000_000_000Z && 1Z <= a && a <= 1_000_000_000_000_000Z

let[@def] rec nth_zoned (l : zoned list) (k : int) : zoned option =
  match l with [] -> None | z :: rest -> if Stdlib.( = ) k 0 then Some z else if Stdlib.( < ) 0 k then nth_zoned rest (Stdlib.( - ) k 1) else None

(* The lines of the bodies are the bodies of the map in their order, each with the zone of its own centre and area. *)
let rec (zone_of_body @ total) (round : Zone_spec.round) (l : Maps_spec.body list) (z : {z : zoned list | all_zoned round l z}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( < ) k (Body_laws.long l)}) :
    {u : unit | match Figure_laws.nth l k, nth_zoned z k with Some b, Some z -> zoned_right round b z | _ -> false} =
  ghost_ (all_zoned_def round l z; Figure_laws.nth_def l k; nth_zoned_def z k; Body_laws.long_def l;
    match l, z with _ :: l, _ :: z -> if Stdlib.( = ) k 0 then () else zone_of_body round l z (Stdlib.( - ) k 1) | _ -> ())

(* What the program gives for maps: the bodies are right by the laws of body_laws.ml, map_laws.ml and figure_laws.ml, which ask for
   [accepted], and the theorems hold for every zone. *)
let (bodies_given @ total) (h : Format_.head) (areas : int iarray) (inside : string) (codes : string list) (b : Bodies_spec.bodies)
    (z : {z : zoned list | right (Some (Format_.Bodies h)) areas inside codes (Maps (Bodies_spec.Found b, z))}) (k : {k : int | Stdlib.( <= ) 0 k && Stdlib.( < ) k (Body_laws.long b.bodies)}) :
    {u : unit | Body_laws.accepted (maps_of h areas inside codes) b
      && (match nth_zoned z k with
          | Some { body = Maps_spec.Body (_, f); zone = Some (s, z) } -> lean_holds f.y f.area && Zone_spec.scales_right f.y s && Zone_spec.zone_right h.round f.area z
          | Some { body = Maps_spec.Body _; zone = None } -> false
          | Some _ -> true | None -> false)} =
  ghost_ (let g = maps_of h areas inside codes in right_def (Some (Format_.Bodies h)) areas inside codes (Maps (Bodies_spec.Found b, z)); Body_laws.accepted_def g b;
    zone_of_body h.round b.bodies z k; Figure_laws.centre_within g b k; Figure_laws.figures_right g b k; Figure_laws.Range.within_def (Figure_laws.nth b.bodies k);
    match Figure_laws.nth b.bodies k, nth_zoned z k with
    | Some c, Some z -> zoned_right_def h.round c z;
      Figure_laws.Fact.body_right_def g (Figure_laws.all_added g b Figure_laws.One k) (Figure_laws.all_added g b Figure_laws.Ground k) (Figure_laws.all_added g b Figure_laws.Sides_x k) (Figure_laws.all_added g b Figure_laws.Sides_y k) c;
      (match c with Maps_spec.Body (_, f) -> lean_holds_def f.y f.area | _ -> ())
    | _ -> ())

(* The same for an outline and for a circle. *)
let (outline_given @ total) (u : t) (l : Outline_spec.part list) (w : Outline_spec.wanted) (s : Outline_spec.shape) (a : t) (z : {z : Zone_spec.zone | Refusal_laws.answered u l w (Outline_spec.Zone (s, a, z))}) :
    {q : unit | lean_holds s.centre.cy a} =
  ghost_ (let r = Outline_spec.Zone (s, a, z) in Refusal_laws.figures_right u l w r; Refusal_laws.shape_of_def r; Refusal_laws.figures_def u l s; Refusal_laws.answered_def u l w r; Outline_spec.right_def u l w r;
    Outline_spec.area_in_def a; lean_holds_def s.centre.cy a)
let (circle_given @ total) (c : Format_.circle) (s : Zone_spec.scales) (z : Zone_spec.zone) (l : {l : bool list | circle_right c (Circled (s, z, l))}) : {q : unit | lean_holds c.cy c.area} =
  ghost_ (circle_right_def c (Circled (s, z, l)); Outline_spec.centre_in_def { cx = c.cx; cy = c.cy }; Outline_spec.area_in_def c.area; lean_holds_def c.cy c.area)

(* The two statements about the centre of an outline say the same. *)
open Bigint
open Land_spec
open Handed
open Villages_spec
open Villages_plain
open In_places

(* {1 Sums} *)

let[@def] sum_of (axis : t) (s : In_zones.Outline_spec.sums) : t = if axis = 0Z then s.In_zones.Outline_spec.a else if axis = 1Z then s.In_zones.Outline_spec.mx else s.In_zones.Outline_spec.my
let (side_is @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (p : Form_spec.corner) (q : Form_spec.corner) : {u : unit | arm axis p q * cross p q = sum_of axis (In_zones.Outline_spec.side (back p) (back q))} =
  back_def p; back_def q; let k = In_zones.Outline_spec.side (back p) (back q) in In_zones.Outline_spec.side_def (back p) (back q); In_zones.Outline_spec.term_def (back p) (back q); cross_def p q; arm_def axis p q; sum_of_def axis k;
  if axis = 0Z then () else if axis = 1Z then () else ()
let (sum_plus @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (s : In_zones.Outline_spec.sums) (t : In_zones.Outline_spec.sums) : {u : unit | sum_of axis (In_zones.Outline_spec.plus s t) = sum_of axis s + sum_of axis t} =
  In_zones.Outline_spec.plus_def s t; sum_of_def axis s; sum_of_def axis t; sum_of_def axis (In_zones.Outline_spec.plus s t)
let rec (path_is @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (first : Form_spec.corner) (p : Form_spec.corner) (l : Form_spec.corner list) :
    {u : unit | side_total axis (p :: l) (Shapes_plain.turned l first) = sum_of axis (In_zones.Outline_spec.around (back first) (back p) (ring_back l))} =
  let e = Shapes_plain.turned l first in
  Shapes_plain.turned_def l first; side_total_def axis (p :: l) e; ring_back_def l; In_zones.Outline_spec.around_def (back first) (back p) (ring_back l);
  match l with
  | [] -> side_is axis p first; side_total_def axis [] []
  | b :: later -> side_is axis p b; path_is axis first b later; sum_plus axis (In_zones.Outline_spec.side (back p) (back b)) (In_zones.Outline_spec.around (back first) (back b) (ring_back later))
let (ring_is @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (r : Form_spec.corner list) : {u : unit | ring_total axis r = sum_of axis (In_zones.Outline_spec.of_ring (ring_back r))} =
  ring_total_def axis r; Shapes_plain.ends_def r; ring_back_def r; let s = In_zones.Outline_spec.of_ring (ring_back r) in In_zones.Outline_spec.of_ring_def (ring_back r); sum_of_def axis s; In_zones.Outline_spec.none_def ();
  match r with
  | [] -> side_total_def 0Z [] []
  | p :: l ->
    let t = In_zones.Outline_spec.around (back p) (back p) (ring_back l) in path_is 0Z p p l; path_is axis p p l; In_zones.Outline_spec.turned_def t; In_zones.Outline_spec.negated_def t; sum_of_def axis t; sum_of_def 0Z t
let rec (holes_are @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (l : Form_spec.corner list list) : {u : unit | rings_total axis l = 0Z - sum_of axis (In_zones.Outline_spec.holes (part_back l))} =
  rings_total_def axis l; part_back_def l; let s = In_zones.Outline_spec.holes (part_back l) in In_zones.Outline_spec.holes_def (part_back l); sum_of_def axis s; In_zones.Outline_spec.none_def ();
  match l with
  | [] -> ()
  | r :: rest ->
    holes_are axis rest; ring_is axis r; let g = In_zones.Outline_spec.of_ring (ring_back r) in let h = In_zones.Outline_spec.holes (part_back rest) in let n = In_zones.Outline_spec.negated g in
    In_zones.Outline_spec.negated_def g; In_zones.Outline_spec.plus_def n h; sum_of_def axis g; sum_of_def axis h; sum_of_def axis n
let rec (land_is @ total) (axis : {k : t | 0Z <= k && k <= 2Z}) (o : Form_spec.outline) : {u : unit | land_total axis o = sum_of axis (In_zones.Outline_spec.of_outline (land_back o))} =
  land_total_def axis o; land_back_def o; let s = In_zones.Outline_spec.of_outline (land_back o) in In_zones.Outline_spec.of_outline_def (land_back o); sum_of_def axis s; In_zones.Outline_spec.none_def ();
  match o with
  | [] -> ()
  | p :: rest ->
    land_is axis rest; part_back_def p; let k = In_zones.Outline_spec.of_part (part_back p) in In_zones.Outline_spec.of_part_def (part_back p); let t = In_zones.Outline_spec.of_outline (land_back rest) in
    In_zones.Outline_spec.plus_def k t; sum_of_def axis k; sum_of_def axis t;
    (match p with
     | [] -> ()
     | r :: holes -> ring_is axis r; holes_are axis holes; let g = In_zones.Outline_spec.of_ring (ring_back r) in let h = In_zones.Outline_spec.holes (part_back holes) in In_zones.Outline_spec.plus_def g h; sum_of_def axis g; sum_of_def axis h)

(* {1 The centre} *)

let (near_is @ total) (o : {o : Form_spec.outline | 0Z < land_total 0Z o}) (axis : {k : t | 1Z <= k && k <= 2Z}) (v : t option) :
    {u : unit | let c = In_zones.Outline_spec.centre_of 1_000_000_000_000_000Z (In_zones.Outline_spec.of_outline (land_back o)) in
      near_to o axis v === (v === Some (if axis = 1Z then c.In_zones.Outline_spec.cx else c.In_zones.Outline_spec.cy))} =
  let s = In_zones.Outline_spec.of_outline (land_back o) in near_to_def o axis v; land_is 0Z o; land_is axis o; sum_of_def 0Z s; sum_of_def axis s; In_zones.Outline_spec.centre_of_def 1_000_000_000_000_000Z s;
  let n = 1_000_000_000Z * land_total axis o in let d = 3Z * land_total 0Z o * 1_000_000_000_000_000Z in Real_spec.nearest_def n d; match v with None -> () | Some v -> Areas_laws.nearest_is n d v
let (centre_is @ total) (o : Form_spec.outline) (east : t option) (north : t option) (rest : t option list) : {u : unit | is_centre o east north === (east :: north :: rest === centre_out o rest)} =
  is_centre_def o east north; centre_out_def o rest; no_value_def east; no_value_def north; land_is 0Z o; sum_of_def 0Z (In_zones.Outline_spec.of_outline (land_back o)); if land_total 0Z o < 1Z then () else begin near_is o 1Z east; near_is o 2Z north end

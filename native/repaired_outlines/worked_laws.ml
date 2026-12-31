(* Two outlines that get their polygons: the whole reply, worked out. The first is the square between (0, 0) and (2, 2), in each of the three ways, and the second a triangle with a triangle cut
   out of it, with odd. So there are outlines with reason 0, and what the laws say of parts, rings and holes is said of something. *)
open Bigint
open In_shapes
open Shape_spec
open Edge_spec
open Asked_form

let[@def transparent] at (x : t) (y : t) : point = { px = { Area_spec.n = x; d = 1Z }; py = { Area_spec.n = y; d = 1Z } }

(* {1 The parts} *)
let (square_parts @ total) (fill : fill) : {u : unit | Part_spec.parts_given fill (Square_laws.a_square ()) === Some [ [ [ at 0Z 0Z; at 2Z 0Z; at 2Z 2Z; at 0Z 2Z ] ] ]} =
  let o = Square_laws.a_square () in Square_laws.border_there fill; Square_laws.east_def (); Square_laws.west_def (); Square_laws.east_wall_def (); Square_laws.west_wall_def (); Cell_spec.height_def 0Z 1Z; Cell_spec.height_def 2Z 1Z; Cell_spec.nowhere_def ();
  let _ : {b : Border_spec.piece list | b === Border_spec.border fill o} = Worked_parts.border_of_square () in
  Part_spec.parts_given_def fill o; Part_spec.parts_of_def fill o; Worked_parts.parts_of_the_border (); Worked_parts.square_given ()
let (hole_parts @ total) (u : unit) : {u : unit | Part_spec.parts_given Odd (Worked_parts.triangle ()) === Some [ [ [ at 0Z 0Z; at 4Z 0Z; at 0Z 4Z ]; [ at 1Z 1Z; at 1Z 2Z; at 2Z 1Z ] ] ]} = Worked_parts.parts_with_a_hole ()

(* {1 The replies} *)
let[@def transparent] corner (x : t) (y : t) : Area_spec.corner = { Area_spec.x = x; y = y }
let (corner_fits @ total) (x : {x : t | 0Z <= x && x <= 4Z}) (y : {y : t | 0Z <= y && y <= 4Z}) : {u : unit | Land_spec.is_place (corner x y)} =
  Land_spec.is_place_def (corner x y); Land_spec.in__def (-180_000_000_000_000_000Z) x 180_000_000_000_000_000Z; Land_spec.in__def (-60_000_000_000_000_000Z) y 60_000_000_000_000_000Z
(* What is given for one outline that fits, by the parts that it has. *)
let (one_reply @ total) (fill : {f : t | 0Z <= f && f <= 2Z}) (o : {o : Land_spec.outline | Land_spec.land_fits o && 0Z <= Land_spec.land_size o && Land_spec.land_size o <= 100Z}) (k : {k : Part_plain.part_ list | Part_spec.parts_given (Question_spec.fill_of fill) (Question_spec.shape_of o) === Some k}) :
    {u : unit | Question_spec.reply (asked { fill; lands = [ Some o ] }) === Some 0Z :: Some (match k with [] -> 2Z | _ :: _ -> 0Z) :: Some (Part_plain.parts_in k) :: Question_spec.parts_out k []} =
  let none : Land_spec.outline option list = [] in let lands = [ Some o ] in let q = { fill; lands } in let f = Question_spec.fill_of fill in
  Reading.question_back q; Question_spec.reply_def (asked q); Question_spec.answered_def q; Question_spec.refusal_def q; Land_spec.in__def 0Z fill 2Z; Land_spec.many_def lands; Land_spec.many_def none; Question_spec.lands_size_def lands; Question_spec.lands_size_def none;
  Question_spec.lands_in_def lands; Question_spec.lands_in_def none; Question_spec.outlines_out_def f lands; Question_spec.outlines_out_def f none; Question_spec.outline_out_def f (Some o) []; Question_spec.found_out_def (Some k) []
let (corners_said @ total) (a : point) (b : point) (c : point) (l : point list) (more : t option list) :
    {u : unit | Question_spec.corners_out (a :: b :: c :: l) more === Some a.px.Area_spec.n :: Some a.px.Area_spec.d :: Some a.py.Area_spec.n :: Some a.py.Area_spec.d :: Some b.px.Area_spec.n :: Some b.px.Area_spec.d :: Some b.py.Area_spec.n :: Some b.py.Area_spec.d
      :: Some c.px.Area_spec.n :: Some c.px.Area_spec.d :: Some c.py.Area_spec.n :: Some c.py.Area_spec.d :: Question_spec.corners_out l more && Part_plain.corners_in (a :: b :: c :: l) = 3Z + Part_plain.corners_in l} =
  let l1 = c :: l in let l2 = b :: l1 in let l3 = a :: l2 in let r0 = Question_spec.corners_out l more in let r1 = Question_spec.corners_out l1 more in let r2 = Question_spec.corners_out l2 more in
  Question_spec.corners_out_def l3 more; Question_spec.corners_out_def l2 more; Question_spec.corners_out_def l1 more; Question_spec.corner_out_def a r2; Question_spec.corner_out_def b r1; Question_spec.corner_out_def c r0;
  Part_plain.corners_in_def l3; Part_plain.corners_in_def l2; Part_plain.corners_in_def l1
let (ring_ready @ total) (a : {c : Area_spec.corner | Land_spec.is_place c}) (b : {c : Area_spec.corner | Land_spec.is_place c}) (c : {c : Area_spec.corner | Land_spec.is_place c}) (l : Area_spec.corner list) :
    {u : unit | let r = a :: b :: c :: l in Land_spec.ring_fits r === Land_spec.ring_fits l && Land_spec.many r = 3Z + Land_spec.many l && Question_spec.ring_of r === Question_spec.corner_of a :: Question_spec.corner_of b :: Question_spec.corner_of c :: Question_spec.ring_of l} =
  let l1 = c :: l in let l2 = b :: l1 in let l3 = a :: l2 in Land_spec.ring_fits_def l3; Land_spec.ring_fits_def l2; Land_spec.ring_fits_def l1; Land_spec.many_def l3; Land_spec.many_def l2; Land_spec.many_def l1; Question_spec.ring_of_def l3; Question_spec.ring_of_def l2; Question_spec.ring_of_def l1
let[@def transparent] a_square_land (u : unit) : Land_spec.outline = [ [ [ corner 0Z 0Z; corner 2Z 0Z; corner 2Z 2Z; corner 0Z 2Z ] ] ]
let (square_reply @ total) (fill : {f : t | 0Z <= f && f <= 2Z}) :
    {u : unit | Question_spec.reply (asked { fill; lands = [ Some (a_square_land ()) ] })
      === [ Some 0Z; Some 0Z; Some 1Z; Some 1Z; Some 4Z; Some 0Z; Some 1Z; Some 0Z; Some 1Z; Some 2Z; Some 1Z; Some 0Z; Some 1Z; Some 2Z; Some 1Z; Some 2Z; Some 1Z; Some 0Z; Some 1Z; Some 2Z; Some 1Z ]} =
  let c1 = corner 0Z 0Z in let c2 = corner 2Z 0Z in let c3 = corner 2Z 2Z in let c4 = corner 0Z 2Z in let none : Land_spec.ring = [] in let r4 = [ c4 ] in let r = c1 :: c2 :: c3 :: r4 in let g = [ r ] in let o = [ g ] in
  corner_fits 0Z 0Z; corner_fits 2Z 0Z; corner_fits 2Z 2Z; corner_fits 0Z 2Z; ring_ready c1 c2 c3 r4; Land_spec.ring_fits_def r4; Land_spec.ring_fits_def none; Land_spec.many_def r4; Land_spec.many_def none; Question_spec.ring_of_def r4; Question_spec.ring_of_def none;
  Question_spec.corner_of_def c1; Question_spec.corner_of_def c2; Question_spec.corner_of_def c3; Question_spec.corner_of_def c4; Question_spec.part_of_def g; Question_spec.part_of_def []; Question_spec.shape_of_def o; Question_spec.shape_of_def [];
  Land_spec.part_fits_def g; Land_spec.part_fits_def []; Land_spec.land_fits_def o; Land_spec.land_fits_def []; Land_spec.part_size_def g; Land_spec.part_size_def []; Land_spec.land_size_def o; Land_spec.land_size_def [];
  Square_laws.a_square_def (); square_parts (Question_spec.fill_of fill);
  let p4 = [ at 0Z 2Z ] in let nothing : point list = [] in let ring = at 0Z 0Z :: at 2Z 0Z :: at 2Z 2Z :: p4 in let part = [ ring ] in let k = [ part ] in let more : t option list = [] in
  one_reply fill o k; Part_plain.parts_in_def k; Part_plain.parts_in_def []; Part_plain.rings_in_def part; Part_plain.rings_in_def []; Part_plain.corners_in_def p4; Part_plain.corners_in_def nothing;
  Question_spec.parts_out_def k more; Question_spec.parts_out_def [] more; Question_spec.rings_out_def part more; Question_spec.rings_out_def [] more; corners_said (at 0Z 0Z) (at 2Z 0Z) (at 2Z 2Z) p4 more; Question_spec.corners_out_def p4 more; Question_spec.corners_out_def nothing more; Question_spec.corner_out_def (at 0Z 2Z) more
(* The outer ring goes against the clock, and the hole with it. *)
let[@def transparent] a_triangle_land (u : unit) : Land_spec.outline = [ [ [ corner 0Z 0Z; corner 4Z 0Z; corner 0Z 4Z ]; [ corner 1Z 1Z; corner 1Z 2Z; corner 2Z 1Z ] ] ]
let (hole_reply @ total) (u : unit) :
    {u : unit | Question_spec.reply (asked { fill = 0Z; lands = [ Some (a_triangle_land ()) ] })
      === [ Some 0Z; Some 0Z; Some 1Z; Some 2Z; Some 3Z; Some 0Z; Some 1Z; Some 0Z; Some 1Z; Some 4Z; Some 1Z; Some 0Z; Some 1Z; Some 0Z; Some 1Z; Some 4Z; Some 1Z;
            Some 3Z; Some 1Z; Some 1Z; Some 1Z; Some 1Z; Some 1Z; Some 1Z; Some 2Z; Some 1Z; Some 2Z; Some 1Z; Some 1Z; Some 1Z ]} =
  let a1 = corner 0Z 0Z in let a2 = corner 4Z 0Z in let a3 = corner 0Z 4Z in let b1 = corner 1Z 1Z in let b2 = corner 1Z 2Z in let b3 = corner 2Z 1Z in
  let none : Land_spec.ring = [] in let r = [ a1; a2; a3 ] in let s = [ b1; b2; b3 ] in let g1 = [ s ] in let g = r :: g1 in let o = [ g ] in
  corner_fits 0Z 0Z; corner_fits 4Z 0Z; corner_fits 0Z 4Z; corner_fits 1Z 1Z; corner_fits 1Z 2Z; corner_fits 2Z 1Z; ring_ready a1 a2 a3 none; ring_ready b1 b2 b3 none; Land_spec.ring_fits_def none; Land_spec.many_def none; Question_spec.ring_of_def none;
  Question_spec.corner_of_def a1; Question_spec.corner_of_def a2; Question_spec.corner_of_def a3; Question_spec.corner_of_def b1; Question_spec.corner_of_def b2; Question_spec.corner_of_def b3;
  Question_spec.part_of_def g; Question_spec.part_of_def g1; Question_spec.part_of_def []; Question_spec.shape_of_def o; Question_spec.shape_of_def []; Question_spec.fill_of_def 0Z;
  Land_spec.part_fits_def g; Land_spec.part_fits_def g1; Land_spec.part_fits_def []; Land_spec.land_fits_def o; Land_spec.land_fits_def []; Land_spec.part_size_def g; Land_spec.part_size_def g1; Land_spec.part_size_def []; Land_spec.land_size_def o; Land_spec.land_size_def [];
  hole_parts ();
  let nothing : point list = [] in let ring = [ at 0Z 0Z; at 4Z 0Z; at 0Z 4Z ] in let hole = [ at 1Z 1Z; at 1Z 2Z; at 2Z 1Z ] in let p1 = [ hole ] in let part = ring :: p1 in let k = [ part ] in let more : t option list = [] in
  one_reply 0Z o k; Part_plain.parts_in_def k; Part_plain.parts_in_def []; Part_plain.rings_in_def part; Part_plain.rings_in_def p1; Part_plain.rings_in_def []; Part_plain.corners_in_def nothing;
  Question_spec.parts_out_def k more; Question_spec.parts_out_def [] more; Question_spec.rings_out_def part more; Question_spec.rings_out_def p1 more; Question_spec.rings_out_def [] more;
  corners_said (at 1Z 1Z) (at 1Z 2Z) (at 2Z 1Z) nothing more; Question_spec.corners_out_def nothing more; let later = Question_spec.rings_out p1 more in corners_said (at 0Z 0Z) (at 4Z 0Z) (at 0Z 4Z) nothing later; Question_spec.corners_out_def nothing later

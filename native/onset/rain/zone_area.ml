(* The area that an outline and a box share, in square degrees times 100,000, as one exact fraction. Definition.

   The area is that of native/overlaps, and lean/Zone.lean proves what [amount] is: the area, in the sense of measure theory, of the set of points that are
   in both. For that lean/check.py writes this file in Lean behind area_spec.ml. *)
open Bigint

let[@def] rec larger_ring (k : t) (r : Area_spec.corner list) : Area_spec.corner list =
  match r with [] -> [] | c :: later -> { Area_spec.x = k * c.x; y = k * c.y } :: larger_ring k later
let[@def] rec larger_part (k : t) (p : Area_spec.corner list list) : Area_spec.corner list list =
  match p with [] -> [] | r :: later -> larger_ring k r :: larger_part k later
let[@def] rec larger_shape (k : t) (s : Area_spec.corner list list list) : Area_spec.corner list list list =
  match s with [] -> [] | p :: later -> larger_part k p :: larger_shape k later

let[@def] sides_at (west : t) (south : t) (east : t) (north : t) : Area_spec.corner list list list =
  [[[{ Area_spec.x = west; y = south }; { Area_spec.x = east; y = south }; { Area_spec.x = east; y = north }; { Area_spec.x = west; y = north }]]]

(* The corners of the outline are whole numbers of 1 / (40 u) of a degree, and the four sides of the box of 1 / v. In 1 / (200 u v) of a degree all are whole,
   and a hundredth of a degree has 2 u v of them. *)
let[@def] amount (u : t) (v : t) (outline : Area_spec.corner list list list) (west : t) (south : t) (east : t) (north : t) : Area_spec.fraction =
  Area_spec.shared Area_spec.Degrees (2Z * (u * v)) (larger_shape (5Z * v) outline) (sides_at (200Z * u * west) (200Z * u * south) (200Z * u * east) (200Z * u * north))

(* [a] is more than [b]. *)
let[@def] more (a : Area_spec.fraction) (b : Area_spec.fraction) : bool = b.n * a.d < a.n * b.d

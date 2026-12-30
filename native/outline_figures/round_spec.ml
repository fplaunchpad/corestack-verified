(* Section 3 of rule_3.md: how compact an outline is. Definition, and also the code. The scales of an outline are those of native/shape_chains_2, the length of an edge that of
   native/recharge, and the area of the points in an outline that of native/overlaps, all unchanged. *)
open Bigint
open Land_spec

(* [area] is 0 for `stored` and 1 for `drawn`. The stored area is in square centimetres, or None. *)
type basin = { area : t; rim : outline; stored : t option }

(* {1 Step 2, the length of all edges}  In thousandths of a mm. *)

let[@def] point_of (c : Area_spec.corner) : In_streams.Region_spec.point = { In_streams.Region_spec.x = c.Area_spec.x; y = c.Area_spec.y }
let[@def] edge_length (kx : t) (ky : t) (a : Area_spec.corner) (b : Area_spec.corner) : t = In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b)
(* The edges from [a] over the corners to [first]. *)
let[@def] rec way_round (kx : t) (ky : t) (first : Area_spec.corner) (a : Area_spec.corner) (l : ring) : t =
  match l with [] -> edge_length kx ky a first | b :: r -> edge_length kx ky a b + way_round kx ky first b r
let[@def] ring_length (kx : t) (ky : t) (r : ring) : t = match r with [] -> 0Z | a :: l -> way_round kx ky a a l
let[@def] rec part_length (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> ring_length kx ky r + part_length kx ky s
let[@def] rec land_length (kx : t) (ky : t) (o : outline) : t = match o with [] -> 0Z | p :: s -> part_length kx ky p + land_length kx ky s

(* {1 Step 3, the area} *)

let[@def] drawn_cm2 (o : outline) : t = match Areas_spec.drawn_area (Some o) with None -> 0Z | Some f -> Areas_spec.nearest f
let[@def] area_used (q : basin) : t option = if q.area = 1Z then Some (drawn_cm2 q.rim) else q.stored

(* {1 Step 4, the compactness}  Pi lies between [pi_low] and [pi_low] + 1 over 10^85. round_laws.ml proves that both bounds decide alike. *)

let[@def] pi_unit (u : unit) : t = 10_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z
let[@def] pi_low (u : unit) : t = 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_280Z
let[@def] fits (p : t) (a : t) (k : t) : bool = (2Z * k - 1Z) * (2Z * k - 1Z) * a * 1_000_000Z * (pi_low () + 1Z) <= 100Z * p * p * pi_unit ()
(* The largest number that fits, from [k] on, by steps that are halved. *)
let[@def] rec climb (p : t) (a : t) (k : t) (step : t) : t =
  if step <= 0Z then k else climb p a (if fits p a (k + step) then k + step else k) (step / 2Z)
[@@decreases if step <= 0Z then 0Z else step]
(* No answer is above 2^57 = 2 * 72,057,594,037,927,936. *)
let[@def] compactness (p : t) (a : t) : t = climb p a 0Z 72_057_594_037_927_936Z
let[@def] compact_cell (p : t) (a : t option) : Cell_spec.cell =
  match a with None -> Cell_spec.missing 4Z | Some a -> if a <= 0Z then Cell_spec.missing 5Z else Cell_spec.known (compactness p a)

(* {1 The answer}  The compactness with its reason, the length in whole mm, the area, the centre and the scales. *)

let[@def] basin_answer (q : basin) : t option list =
  match Body_spec.scales_of q.rim with
  | None -> []
  | Some k ->
    let p = land_length k.Body_spec.kx k.Body_spec.ky q.rim in let a = area_used q in
    Cell_spec.put (compact_cell p a) [ Some (Cell_spec.nearest p 1_000Z); a; Some k.Body_spec.east; Some k.Body_spec.north; Some k.Body_spec.kx; Some k.Body_spec.ky ]

(* {1 Refusals}  11 Argument, 12 Size, 13 Range and 14 Centre. The first that holds is given. The stored area is looked at also when the drawn one is asked for. *)

let[@def] stored_fits (v : t option) : bool = match v with None -> true | Some v -> in_ 0Z v 100_000_000_000_000Z
let[@def] basin_refusal (q : basin) : t =
  if not (in_ 0Z q.area 1Z) then 11Z
  else if 100_000_000Z < land_size q.rim then 12Z
  else if not (land_fits q.rim && stored_fits q.stored) then 13Z
  else match Body_spec.scales_of q.rim with None -> 14Z | Some _ -> 0Z

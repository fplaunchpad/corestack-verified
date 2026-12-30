(* Section 6 of rule_2.md: rivers, waters and forests in an outline. Definition. The scales of the outline are those of section 5, the share and the length of an edge those of
   native/recharge, the names and their order those of native/village_texts, and the area that a polygon and the outline have in common that of native/overlaps, all unchanged. *)
open Bigint
open Land_spec
open Body_spec

(* A line has a name and parts, each a list of corners that are joined one to the next, the last to none. A lake, a forest or another polygon has a name and an outline. *)
type line = { name : In_texts.Cell_spec.bag; ways : ring list }
type lake = { called : In_texts.Cell_spec.bag; shore : outline }
type basin = { rim : outline; lines : line list; lakes : lake list }

(* {1 Corners as native/recharge has them} *)

let[@def] rec way_points (r : ring) : In_streams.Region_spec.path = match r with [] -> [] | c :: s -> { In_streams.Region_spec.x = c.Area_spec.x; y = c.Area_spec.y } :: way_points s
let[@def] rec way_paths (p : ring list) : In_streams.Region_spec.path list = match p with [] -> [] | r :: s -> way_points r :: way_paths s
let[@def] rec land_region (o : outline) : In_streams.Region_spec.region = match o with [] -> [] | p :: s -> way_paths p :: land_region s

(* {1 Steps 1 to 3, the rivers}  A river is all lines with one name, and its length the sum of their exact lengths in the outline, in thousandths of a mm. [e] are the edges of the
   outline. native/recharge asks for an area and a factor too, which a length does not use. *)

let[@def] scale_of (k : scaled) : In_streams.Stream_spec.ground = { In_streams.Stream_spec.kx = k.kx; ky = k.ky; area = 0Z; times = 1Z }
let[@def] rec line_keys (l : line list) : t list list = match l with [] -> [] | x :: r -> In_texts.Words_spec.name_key x.name :: line_keys r
let[@def] rec river_length (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (key : t list) (l : line list) : In_streams.Fraction_spec.fraction =
  match l with
  | [] -> In_streams.Fraction_spec.whole 0Z
  | x :: r -> let rest = river_length g e key r in if In_texts.Words_spec.order (In_texts.Words_spec.name_key x.name) key = 0Z then In_streams.Stream_spec.paths_sum g e (way_paths x.ways) rest else rest
(* In whole mm. *)
let[@def] in_mm (f : In_streams.Fraction_spec.fraction) : t = In_streams.Fraction_spec.nearest (In_streams.Fraction_spec.over f 1_000Z)
(* For each name of [names] its first line, counted from 1, and its length. [keys] are the names of all lines. *)
let[@def] rec rivers_out (g : In_streams.Stream_spec.ground) (e : In_streams.Region_spec.edge list list) (keys : t list list) (l : line list) (names : t list list) (rest : t option list) : t option list =
  match names with [] -> rest | k :: s -> Some (In_texts.Rule_spec.place_in k 1Z keys) :: Some (in_mm (river_length g e k l)) :: rivers_out g e keys l s rest

(* {1 Step 4, the polygons}  Each has an area of its own, in whole square centimetres. *)

let[@def] rec lakes_out (o : outline) (l : lake list) (rest : t option list) : t option list =
  match l with [] -> rest | x :: r -> Some (Areas_spec.nearest (Area_spec.shared Area_spec.Steps (Areas_spec.units ()) x.shore o)) :: lakes_out o r rest

(* {1 The answer}  How many rivers there are, two values for each, the areas, the centre and the scales. *)

let[@def] basin_answer (q : basin) : t option list =
  match scales_of q.rim with
  | None -> []
  | Some k ->
    let keys = line_keys q.lines in let names = In_texts.Rule_spec.sorted keys in
    Some (In_texts.Rule_spec.tally names)
    :: rivers_out (scale_of k) (In_streams.Region_spec.edges_of (land_region q.rim)) keys q.lines names (lakes_out q.rim q.lakes [ Some k.east; Some k.north; Some k.kx; Some k.ky ])

(* {1 Refusals}  Section 7. *)

let[@def] name_fits (b : In_texts.Cell_spec.bag) : bool = match b with In_texts.Cell_spec.Blank -> true | In_texts.Cell_spec.Full s -> many s <= 1_000Z
let[@def] rec lines_size (l : line list) : t = match l with [] -> 0Z | x :: r -> part_size x.ways + lines_size r
let[@def] rec lakes_size (l : lake list) : t = match l with [] -> 0Z | x :: r -> land_size x.shore + lakes_size r
let[@def] rec line_names_fit (l : line list) : bool = match l with [] -> true | x :: r -> name_fits x.name && line_names_fit r
let[@def] rec lake_names_fit (l : lake list) : bool = match l with [] -> true | x :: r -> name_fits x.called && lake_names_fit r
let[@def] rec lines_fit (l : line list) : bool = match l with [] -> true | x :: r -> part_fits x.ways && lines_fit r
let[@def] rec lakes_fit (l : lake list) : bool = match l with [] -> true | x :: r -> land_fits x.shore && lakes_fit r
(* 12 Size, 13 Range and 14 Centre. The first that holds is given. There is no argument. *)
let[@def] basin_refusal (q : basin) : t =
  if 1_000_000Z < many q.lines || 1_000_000Z < many q.lakes || 100_000_000Z < land_size q.rim + lines_size q.lines + lakes_size q.lakes || not (line_names_fit q.lines) || not (lake_names_fit q.lakes) then 12Z
  else if not (land_fits q.rim && lines_fit q.lines && lakes_fit q.lakes) then 13Z
  else match scales_of q.rim with None -> 14Z | Some _ -> 0Z

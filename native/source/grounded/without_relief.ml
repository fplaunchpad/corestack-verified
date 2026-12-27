(* Stands in for the programs in the runners of native/source/{terrain,relief}, as without_change.ml does for change. Not
   proved. *)
let refusal : Grounded_terrain.refusal -> Terrain_source.refusal = function
  | Not r -> r | Large -> Large | Unseen -> Unseen | No_area (w, _) -> Ground w | No_own_area (w, _) -> Own_ground w

let terrain rule centres (s : Terrain_source.source) : Terrain_source.answer =
  match Grounded_terrain.labels rule centres { outline = s.outline; a = s.a; b = s.b; c = s.c; landforms = s.landforms;
      number = s.number } with
  | Figures f -> Figures f
  | Refused r -> Refused (refusal r)

let relief how (s : Relief_source.source) : Relief_source.answer =
  match Grounded_relief.labels how { outline = s.outline; a = s.a; b = s.b; c = s.c; elevation = s.elevation; pixels = s.pixels;
      slopes = s.slopes; number = s.number } with
  | Figures f -> Figures f
  | Refused (Not r) -> Refused r
  | Refused (Cover r) -> Refused (Cover (refusal r))

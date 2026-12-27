(* Stands in for the programs in the runners of native/source/{terrain,relief}, as without_change.ml does for change. What is
   handed on is proved, and the words are not. *)
module T = Terrain_source
module R = Relief_source
module G = Grounded_terrain
module H = Grounded_relief

(* The inputs without their ground areas. With them they are those that were given. *)
let (terrain_taken @ total) (s : T.source) : {i : G.input | G.with_grounds i s.ground s.own_ground === s} =
  let i : G.input = { outline = s.outline; a = s.a; b = s.b; c = s.c; landforms = s.landforms; number = s.number } in
  ghost_ (G.with_grounds_def i s.ground s.own_ground); i
let (relief_taken @ total) (s : R.source) : {i : H.input | H.with_grounds i s.ground s.own_ground === s} =
  let i : H.input = { outline = s.outline; a = s.a; b = s.b; c = s.c; elevation = s.elevation; pixels = s.pixels;
    slopes = s.slopes; number = s.number } in
  ghost_ (H.with_grounds_def i s.ground s.own_ground); i

let terrain (rule : Terrain_spec.rule) (c : Terrain_spec.centres) (s : T.source) :
    {a : G.answer | G.is_answer rule c (terrain_taken s) a} = G.labels rule c (terrain_taken s)
let relief (h : R.how) (s : R.source) : {a : H.answer | H.is_answer h (relief_taken s) a} = H.labels h (relief_taken s)

let terrain_words (reason : T.refusal -> string) : G.refusal -> string = function
  | Not r -> reason r | Large -> reason Large | Unseen -> reason Unseen
  | No_area (_, l) -> "ground" ^ Earth.in_words l | No_own_area (_, l) -> "own ground" ^ Earth.in_words l
let relief_words (reason : R.refusal -> string) (cover : T.refusal -> string) : H.refusal -> string = function
  | Not r -> reason r | Cover r -> terrain_words cover r

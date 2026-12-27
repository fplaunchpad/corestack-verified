(* Suitability of land for plantations: the definition.

   It follows experiments/pipelines/E/rule.md, and the numbers in the headings are its
   sections. Nothing here is about speed: the nearest "yes" pixel is the smallest over all
   pixels of the map. *)
open Values

(* {1 Numbers (1)}  Measured values are in ten-thousandths, scores as the rule says. *)

let no_value : {n : int | n = -2_000_000_000} = -2_000_000_000
let no_code : {n : int | n = -1} = -1

(* A label or a score that is not there, and every result of a refused input. *)
let absent : {n : int | n = -1} = -1

(* In a table: this piece has no label. *)
let unlisted : {n : int | n = -1} = -1

(* {1 Inputs (2)} *)

(* A map is a list of rows from north to south, each from west to east. *)
type grid = int iarray iarray

let[@def] cell (g : grid) (x : int) (y : int) =
  if 0 <= y && y < Iarray.length g then
    let j : {i : int | 0 <= i && i < Iarray.length g} = y in
    let r : int iarray = Iarray.Refined.get g j in
    item r x
  else 0

(* Map [k] of a list of maps. *)
let[@def] layer_cell (g : grid iarray) (k : int) (x : int) (y : int) =
  if 0 <= k && k < Iarray.length g then
    let j : {i : int | 0 <= i && i < Iarray.length g} = k in
    let m : grid = Iarray.Refined.get g j in
    cell m x y
  else 0

(* The measured values, the distances and the codes, by their place in a list of maps or
   tables. *)
let rain : {n : int | n = 0} = 0
let temperature : {n : int | n = 1} = 1
let aridity : {n : int | n = 2} = 2
let evapotranspiration : {n : int | n = 3} = 3
let topsoil_ph : {n : int | n = 4} = 4
let topsoil_carbon : {n : int | n = 5} = 5
let topsoil_cec : {n : int | n = 6} = 6
let topsoil_density : {n : int | n = 7} = 7
let subsoil_ph : {n : int | n = 8} = 8
let subsoil_carbon : {n : int | n = 9} = 9
let subsoil_cec : {n : int | n = 10} = 10
let subsoil_density : {n : int | n = 11} = 11
let elevation : {n : int | n = 12} = 12
let slope : {n : int | n = 13} = 13
let aspect : {n : int | n = 14} = 14
let ndvi : {n : int | n = 15} = 15
let road : {n : int | n = 16} = 16
let stream : {n : int | n = 17} = 17
let settlement : {n : int | n = 18} = 18

let topsoil_texture : {n : int | n = 0} = 0
let subsoil_texture : {n : int | n = 1} = 1
let drainage : {n : int | n = 2} = 2
let water : {n : int | n = 3} = 3
let land_cover : {n : int | n = 4} = 4

(* {2 The profile (3)} *)

(* A test holds for a value below the limit, and for the limit itself when it is [included]. *)
type test = { limit : int; included : bool; label : int }

(* The first test that holds gives the label. *)
type table = { tests : test iarray; otherwise : int }

type line = { code : int; gives : int }

(* [From_to (a, b)] holds [a] and not [b]. *)
type range = From_to of int * int | Below of int | Above of int

type default = { tables : table iarray; lines : line iarray iarray }
type own = { ranges : range iarray iarray; wanted : int iarray iarray }
type profile = Default of default | Own of own

(* For an own profile [final] holds the five percentages of the project, and the other
   weights are those of the default profile. *)
type weights = {
  climate : int iarray;     (* rain, temperature, aridity, evapotranspiration *)
  topsoil : int iarray;     (* pH, carbon, CEC, texture *)
  subsoil : int iarray;     (* the same *)
  rooting : int iarray;     (* pH and density of the topsoil, pH and density of the subsoil *)
  soil : int iarray;        (* topsoil, subsoil, rooting, drainage, available water *)
  topography : int iarray;  (* elevation, slope, aspect *)
  ecology : int iarray;     (* NDVI, land cover *)
  distances : int iarray;   (* road, drainage line, settlement *)
  final : int iarray;       (* climate, soil, topography, ecology, distances *)
}

type stand_in = Best | Worst | No_label
type tie = Lowest | Latest | No_class
type total = Accept | Refuse
type scale = Five | Two | Wanted
type other = Leave | Count

type choices = {
  missing : stand_in;
  unknown : stand_in;
  tie : tie;
  total : total;
  scale : scale;
  other : other;
}

(* The pixels of a site, and its means of the aridity index and of the aspect. *)
type site = { pixels : grid; mean_aridity : int; mean_aspect : int }

type input = {
  inside : grid;            (* 30 m: 1 inside the area, 0 outside *)
  measured : grid iarray;   (* 30 m: rain to NDVI, 16 maps *)
  codes : grid iarray;      (* 30 m: the four soil codes *)
  roads : grid;             (* 30 m: yes and no *)
  streams : grid;           (* 30 m: yes and no *)
  years : grid iarray;      (* 10 m: land cover of three years, the latest last *)
  areas : int iarray;       (* cm2 of a pixel, for each row of 30 m *)
  small_areas : int iarray; (* the same for each row of 10 m *)
  profile : profile;
  weights : weights;
  choices : choices;
  sites : site iarray;
}

let[@def] height (i : input) = Iarray.length i.inside

let[@def] width (i : input) =
  if 0 < Iarray.length i.inside then
    let j : {k : int | 0 <= k && k < Iarray.length i.inside} = 0 in
    let r : int iarray = Iarray.Refined.get i.inside j in
    Iarray.length r
  else 0

(* {1 Land cover over three years (5)}  0 stands for no class. *)

let[@def] votes (c : int) = 1 <= c && c <= 13

(* The lower of two classes, or the one that there is. *)
let[@def] lower (a : int) (b : int) = if not (votes b) then a else if not (votes a) then b else if b < a then b else a

let[@def] usual (tie : tie) (a : int) (b : int) (c : int) =
  if votes a && (a = b || a = c) then a
  else if votes b && b = c then b
  else if not (votes a) && not (votes b) then (if votes c then c else 0)
  else if not (votes a) && not (votes c) then b
  else if not (votes b) && not (votes c) then a
  else match tie with
    | Lowest -> lower (lower a b) c
    | Latest -> if votes c then c else b
    | No_class -> 0

(* The class of a pixel of 10 m. *)
let[@def] cover (tie : tie) (years : grid iarray) (x : int) (y : int) =
  usual tie (layer_cell years 0 x y) (layer_cell years 1 x y) (layer_cell years 2 x y)

(* {1 Distances (4)} *)

(* More than any squared distance on a map, for a map without a "yes". *)
let nowhere : {n : int | n = 4_000_000_000_000} = 4_000_000_000_000

(* A map of yes and no, or the built-up pixels of three years: class 1. *)
type layer = Marked of grid | Built_up of tie * grid iarray

let[@def] yes (l : layer) (x : int) (y : int) =
  match l with Marked g -> cell g x y = 1 | Built_up (tie, years) -> cover tie years x y = 1

let[@def] least (a : int) (b : int) = if b < a then b else a

(* The squared distance from [(x, y)] to [(i, j)], when that is a "yes". *)
let[@def] squared (l : layer) (x : int) (y : int) (i : int) (j : int) =
  if yes l i j then (x - i) * (x - i) + (y - j) * (y - j) else nowhere

(* The smallest over the first [j] pixels of column [i]. *)
let[@def] rec in_column (l : layer) (x : int) (y : int) (i : int) (j : int) =
  if 0 < j then least (in_column l x y i (j - 1)) (squared l x y i (j - 1)) else nowhere
[@@decreases let j : int = j in if 0 < j then j else 0]

(* The smallest over the first [i] columns of a map with [h] rows. *)
let[@def] rec smallest (l : layer) (x : int) (y : int) (h : int) (i : int) =
  if 0 < i then least (smallest l x y h (i - 1)) (in_column l x y (i - 1) h) else nowhere
[@@decreases let i : int = i in if 0 < i then i else 0]

(* [n] pixels squared of [a] square centimetres against [c] metres, exactly. *)
module Exact = struct
  open Bigint
  let[@def] nearer (n : int) (a : int) (c : int) = of_int n * of_int a < of_int c * of_int c * of_int 10_000
  let[@def] equally (n : int) (a : int) (c : int) = of_int n * of_int a = of_int c * of_int c * of_int 10_000
end

(* {1 Labels (3)} *)

(* What a table labels: a measured value, a distance (squared pixels and the area of one), or
   a distance on a map without a "yes". *)
type quantity = Value of int | Distance of int * int | Nowhere

(* The metres in a limit of a distance. *)
let[@def] metres (limit : int) =
  let ten_thousand : {d : int | d <> 0} = 10_000 in
  Int.Refined.div limit ten_thousand

let[@def] below (q : quantity) (limit : int) =
  match q with
  | Value v -> v < limit
  | Distance (n, a) -> Exact.nearer n a (metres limit)
  | Nowhere -> false

let[@def] equal_to (q : quantity) (limit : int) =
  match q with
  | Value v -> v = limit
  | Distance (n, a) -> Exact.equally n a (metres limit)
  | Nowhere -> false

(* {2 A table (3a)} *)

let[@def] holds (t : test) (q : quantity) = below q t.limit || (t.included && equal_to q t.limit)

(* The label of the first test that holds, from test [k] on. *)
let[@def] rec first_label (t : table) (q : quantity) (k : int) =
  if 0 <= k && k < Iarray.length t.tests then
    let j : {i : int | 0 <= i && i < Iarray.length t.tests} = k in
    let s : test = Iarray.Refined.get t.tests j in
    if holds s q then s.label else first_label t q (k + 1)
  else t.otherwise
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length t.tests then Iarray.length t.tests - k else 0]

(* The label of a code, from line [k] on. *)
let[@def] rec code_label (t : line iarray) (c : int) (k : int) =
  if 0 <= k && k < Iarray.length t then
    let j : {i : int | 0 <= i && i < Iarray.length t} = k in
    let l : line = Iarray.Refined.get t j in
    if l.code = c then l.gives else code_label t c (k + 1)
  else unlisted
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length t then Iarray.length t - k else 0]

(* {2 No label from the table (3b)}  The worst label is the largest of the table. *)

let[@def] larger (a : int) (b : int) = if a < b then b else a

let[@def] rec worst_test (t : table) (k : int) =
  if 0 <= k && k < Iarray.length t.tests then
    let j : {i : int | 0 <= i && i < Iarray.length t.tests} = k in
    let s : test = Iarray.Refined.get t.tests j in
    larger s.label (worst_test t (k + 1))
  else t.otherwise
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length t.tests then Iarray.length t.tests - k else 0]

let[@def] rec worst_line (t : line iarray) (k : int) =
  if 0 <= k && k < Iarray.length t then
    let j : {i : int | 0 <= i && i < Iarray.length t} = k in
    let l : line = Iarray.Refined.get t j in
    larger l.gives (worst_line t (k + 1))
  else unlisted
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length t then Iarray.length t - k else 0]

let[@def] is_missing (q : quantity) = match q with Value v -> v = no_value | Distance (n, a) -> false | Nowhere -> false

let[@def] settled (how : stand_in) (worst : int) =
  match how with Best -> 1 | Worst -> worst | No_label -> absent

(* {2 A project's own profile (3c)} *)

let[@def] in_range (q : quantity) (r : range) =
  match r with
  | From_to (a, b) -> not (below q a) && below q b
  | Below b -> below q b
  | Above a -> not (below q a)

(* In one of the ranges from [k] on. *)
let[@def] rec in_ranges (r : range iarray) (q : quantity) (k : int) =
  if 0 <= k && k < Iarray.length r then
    let j : {i : int | 0 <= i && i < Iarray.length r} = k in
    let one : range = Iarray.Refined.get r j in
    in_range q one || in_ranges r q (k + 1)
  else false
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length r then Iarray.length r - k else 0]

(* The code is among those from place [k] on. *)
let[@def] rec among (a : int iarray) (c : int) (k : int) =
  if 0 <= k && k < Iarray.length a then item a k = c || among a c (k + 1) else false
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length a then Iarray.length a - k else 0]

(* The list of codes of a variable, for a project's own profile. *)
let[@def] on_list (k : int) (c : int) =
  if k = topsoil_texture then 1 <= c && c <= 3
  else if k = subsoil_texture then 1 <= c && c <= 13
  else if k = land_cover then 5 <= c && c <= 12
  else 1 <= c && c <= 7

(* {2 The label of a variable} *)

(* Table [k] for a measured value or a distance. *)
let[@def] label (p : profile) (c : choices) (k : int) (q : quantity) =
  match p with
  | Default d ->
    if 0 <= k && k < Iarray.length d.tables then
      let j : {i : int | 0 <= i && i < Iarray.length d.tables} = k in
      let t : table = Iarray.Refined.get d.tables j in
      if is_missing q then settled c.missing (worst_test t 0)
      else
        let l : int = first_label t q 0 in
        if l = unlisted then settled c.unknown (worst_test t 0) else l
    else absent
  | Own o ->
    if 0 <= k && k < Iarray.length o.ranges then
      let j : {i : int | 0 <= i && i < Iarray.length o.ranges} = k in
      let r : range iarray = Iarray.Refined.get o.ranges j in
      if is_missing q then settled c.missing 0
      else if in_ranges r q 0 then 1 else 0
    else absent

(* Table [k] for a code. *)
let[@def] label_of_code (p : profile) (c : choices) (k : int) (v : int) =
  match p with
  | Default d ->
    if 0 <= k && k < Iarray.length d.lines then
      let j : {i : int | 0 <= i && i < Iarray.length d.lines} = k in
      let t : line iarray = Iarray.Refined.get d.lines j in
      if v = no_code then settled c.missing (worst_line t 0)
      else
        let l : int = code_label t v 0 in
        if l = unlisted then settled c.unknown (worst_line t 0) else l
    else absent
  | Own o ->
    if 0 <= k && k < Iarray.length o.wanted then
      let j : {i : int | 0 <= i && i < Iarray.length o.wanted} = k in
      let w : int iarray = Iarray.Refined.get o.wanted j in
      if v = no_code then settled c.missing 0
      else if among w v 0 then 1
      else if on_list k v then 0
      else settled c.unknown 0
    else absent

(* {1 One pixel (6, 7)} *)

type figures = {
  state : int;       (* 1 outside, 2 land not shown, 3 no score, 4 has a class *)
  suits : int;       (* the class *)
  land_class : int;  (* over the three years, 0 for none *)
  climate_score : int;
  soil_score : int;
  topography_score : int;
  ecology_score : int;
  distances_score : int;
  final_score : int;
}

let nothing = {
  state = absent; suits = absent; land_class = absent; climate_score = absent; soil_score = absent;
  topography_score = absent; ecology_score = absent; distances_score = absent; final_score = absent }

let outside : {f : figures | f.state = 1 && f.suits = -1 && f.land_class = -1 && f.climate_score = -1
    && f.soil_score = -1 && f.topography_score = -1 && f.ecology_score = -1 && f.distances_score = -1
    && f.final_score = -1} = {
  state = 1; suits = absent; land_class = absent; climate_score = absent; soil_score = absent;
  topography_score = absent; ecology_score = absent; distances_score = absent; final_score = absent }

(* Weighted sums. One label or score that is absent makes the sum absent. *)
let[@def] sum2 (w : int iarray) (a : int) (b : int) =
  if a = absent || b = absent then absent else item w 0 * a + item w 1 * b

let[@def] sum3 (w : int iarray) (a : int) (b : int) (c : int) =
  if a = absent || b = absent || c = absent then absent else item w 0 * a + item w 1 * b + item w 2 * c

let[@def] sum4 (w : int iarray) (a : int) (b : int) (c : int) (d : int) =
  if a = absent || b = absent || c = absent || d = absent then absent
  else item w 0 * a + item w 1 * b + item w 2 * c + item w 3 * d

let[@def] sum5 (w : int iarray) (a : int) (b : int) (c : int) (d : int) (e : int) =
  if a = absent || b = absent || c = absent || d = absent || e = absent then absent
  else item w 0 * a + item w 1 * b + item w 2 * c + item w 3 * d + item w 4 * e

(* A label or a sum of labels, in a hundredth of its unit. *)
let[@def] hundredfold (s : int) = if s = absent then absent else 100 * s

let[@def] shown (p : profile) (c : int) =
  match p with Default _ -> c = 5 || 7 <= c | Own _ -> 5 <= c

let[@def] class_of (s : scale) (f : int) =
  match s with
  | Five -> if f < 1_500_000 then 1 else if f < 2_500_000 then 2 else if f < 3_500_000 then 3 else if f < 4_500_000 then 4 else 5
  | Two -> if f < 3_000_000 then 1 else 0
  | Wanted -> if f > 500_000 then 1 else 0

(* The measured value of variable [k] at a pixel, with its label. *)
let[@def] measured_label (i : input) (k : int) (x : int) (y : int) =
  label i.profile i.choices k (Value (layer_cell i.measured k x y))

let[@def] soil_label (i : input) (k : int) (x : int) (y : int) =
  label_of_code i.profile i.choices k (layer_cell i.codes k x y)

(* [n] squared pixels, each of [a] square centimetres. *)
let[@def] distance (n : int) (a : int) = if n = nowhere then Nowhere else Distance (n, a)

let[@def] road_label (i : input) (x : int) (y : int) =
  label i.profile i.choices road (distance (smallest (Marked i.roads) x y (height i) (width i)) (item i.areas y))

let[@def] stream_label (i : input) (x : int) (y : int) =
  label i.profile i.choices stream (distance (smallest (Marked i.streams) x y (height i) (width i)) (item i.areas y))

(* From the 10 m pixel at the centre of the 30 m pixel. *)
let[@def] settlement_label (i : input) (x : int) (y : int) =
  label i.profile i.choices settlement
    (distance (smallest (Built_up (i.choices.tie, i.years)) (3 * x + 1) (3 * y + 1) (3 * height i) (3 * width i))
      (item i.small_areas (3 * y + 1)))

let[@def] class_at (i : input) (x : int) (y : int) = cover i.choices.tie i.years (3 * x + 1) (3 * y + 1)

(* Land without a class counts as a missing code. *)
let[@def] land_label (i : input) (x : int) (y : int) =
  let c : int = class_at i x y in
  label_of_code i.profile i.choices land_cover (if c = 0 then no_code else c)

let[@def] climate_of (i : input) (x : int) (y : int) =
  hundredfold (sum4 i.weights.climate (measured_label i rain x y) (measured_label i temperature x y)
    (measured_label i aridity x y) (measured_label i evapotranspiration x y))

let[@def] topsoil_of (i : input) (x : int) (y : int) =
  sum4 i.weights.topsoil (measured_label i topsoil_ph x y) (measured_label i topsoil_carbon x y)
    (measured_label i topsoil_cec x y) (soil_label i topsoil_texture x y)

let[@def] subsoil_of (i : input) (x : int) (y : int) =
  sum4 i.weights.subsoil (measured_label i subsoil_ph x y) (measured_label i subsoil_carbon x y)
    (measured_label i subsoil_cec x y) (soil_label i subsoil_texture x y)

let[@def] rooting_of (i : input) (x : int) (y : int) =
  sum4 i.weights.rooting (measured_label i topsoil_ph x y) (measured_label i topsoil_density x y)
    (measured_label i subsoil_ph x y) (measured_label i subsoil_density x y)

let[@def] soil_of (i : input) (x : int) (y : int) =
  sum5 i.weights.soil (topsoil_of i x y) (subsoil_of i x y) (rooting_of i x y)
    (hundredfold (soil_label i drainage x y)) (hundredfold (soil_label i water x y))

let[@def] topography_of (i : input) (x : int) (y : int) =
  hundredfold (sum3 i.weights.topography (measured_label i elevation x y) (measured_label i slope x y)
    (measured_label i aspect x y))

let[@def] ecology_of (i : input) (x : int) (y : int) =
  hundredfold (sum2 i.weights.ecology (measured_label i ndvi x y) (land_label i x y))

let[@def] distances_of (i : input) (x : int) (y : int) =
  hundredfold (sum3 i.weights.distances (road_label i x y) (stream_label i x y) (settlement_label i x y))

let[@def] final_of (i : input) (x : int) (y : int) =
  sum5 i.weights.final (climate_of i x y) (soil_of i x y) (topography_of i x y) (ecology_of i x y) (distances_of i x y)

let[@def] state_of (i : input) (x : int) (y : int) =
  if not (shown i.profile (class_at i x y)) then 2 else if final_of i x y = absent then 3 else 4

let[@def] figures (i : input) (x : int) (y : int) =
  if cell i.inside x y = 1 then
    { state = state_of i x y;
      suits = (if state_of i x y = 4 then class_of i.choices.scale (final_of i x y) else absent);
      land_class = class_at i x y;
      climate_score = climate_of i x y;
      soil_score = soil_of i x y;
      topography_score = topography_of i x y;
      ecology_score = ecology_of i x y;
      distances_score = distances_of i x y;
      final_score = final_of i x y }
  else outside

(* {1 A site (8, 10)} *)

(* Which pixels of a site are counted: all, those with a class, those with class 1. *)
type counted = Every | With_class | Suitable

let[@def] counts (i : input) (s : site) (what : counted) (x : int) (y : int) =
  cell s.pixels x y = 1 && (match what with
    | Every -> true
    | With_class -> (figures i x y).state = 4
    | Suitable -> (figures i x y).suits = 1)

(* Among the first [x] pixels of row [y]. *)
let[@def] rec in_row (i : input) (s : site) (what : counted) (y : int) (x : int) =
  if 0 < x then in_row i s what y (x - 1) + (if counts i s what (x - 1) y then 1 else 0) else 0
[@@decreases let x : int = x in if 0 < x then x else 0]

(* In the first [y] rows. *)
let[@def] rec in_rows (i : input) (s : site) (what : counted) (y : int) =
  if 0 < y then in_rows i s what (y - 1) + in_row i s what (y - 1) (width i) else 0
[@@decreases let y : int = y in if 0 < y then y else 0]

let[@def] number (i : input) (s : site) (what : counted) = in_rows i s what (height i)

let[@def] divisor (i : input) (s : site) =
  match i.choices.other with Leave -> number i s With_class | Count -> number i s Every

(* The index x 10,000 from which each next class begins: hyper-arid 0, arid 1, semi-arid 2,
   dry sub-humid 3, humid 4. A negative index and a missing one have no name. *)
let aridity_names = {
  Levels.bounds = [: 3_000_000; 20_000_000; 50_000_000; 65_000_000 :]; above = [: true; true; true; true :];
  range = { low = 0; high = 1_000_000_000 }; missing = absent }

(* North 0, north-east 1, and so on to north-west 7. From 337.5 it is north again. *)
let directions = {
  Levels.bounds = [: 225_000; 675_000; 1_125_000; 1_575_000; 2_025_000; 2_475_000; 2_925_000; 3_375_000 :];
  above = [: true; true; true; true; true; true; true; true :];
  range = { low = 0; high = 3_600_000 }; missing = absent }

(* The limits are in order. *)
let aridity_scale : {s : Levels.scale | s === aridity_names} =
  ghost_ (Levels.good_def aridity_names; item_def aridity_names.bounds 0; item_def aridity_names.bounds 1;
          item_def aridity_names.bounds 2; item_def aridity_names.bounds 3; Levels.one_cut aridity_names;
          Levels.next_cut aridity_names 1; Levels.next_cut aridity_names 2; Levels.next_cut aridity_names 3);
  aridity_names

let direction_scale : {s : Levels.scale | s === directions} =
  ghost_ (Levels.good_def directions; item_def directions.bounds 0; item_def directions.bounds 1;
          item_def directions.bounds 2; item_def directions.bounds 3; item_def directions.bounds 4;
          item_def directions.bounds 5; item_def directions.bounds 6; item_def directions.bounds 7;
          Levels.one_cut directions; Levels.next_cut directions 1; Levels.next_cut directions 2;
          Levels.next_cut directions 3; Levels.next_cut directions 4; Levels.next_cut directions 5;
          Levels.next_cut directions 6; Levels.next_cut directions 7);
  directions

let[@def] direction (aspect : int) =
  let l : int = Levels.level directions aspect in
  if l = 8 then 0 else l

(* The same names in plain numbers. The lists of limits are known only in this file, so these
   two laws stand here. *)
let (aridity_plain @ total) (v : int) :
    {u : unit | Levels.level aridity_names v
      = (if v < 0 || 1_000_000_000 < v then -1 else if v < 3_000_000 then 0 else if v < 20_000_000 then 1
         else if v < 50_000_000 then 2 else if v < 65_000_000 then 3 else 4)} =
  let s = aridity_names in
  let _a = absent in
  Levels.level_def s v; present_def s.range v;
  Levels.passed_def s v 4; Levels.passed_def s v 3; Levels.passed_def s v 2; Levels.passed_def s v 1; Levels.passed_def s v 0;
  let (cut @ total) (k : {k : int | 0 <= k && k < 4}) : {u : unit | Levels.passes s v k = (item s.bounds k <= v)} =
    Levels.passes_def s v k; Levels.equal_above_def s k in
  cut 0; cut 1; cut 2; cut 3;
  item_def s.bounds 0; item_def s.bounds 1; item_def s.bounds 2; item_def s.bounds 3

(* A direction is less than 22.5 degrees from the middle of its name, or 22.5 before it. The
   middles are 45 degrees apart, and north has one at 0 and one at 360. *)
let (direction_plain @ total) (v : int) :
    {u : unit | let d = direction v in
      if v < 0 || 3_600_000 < v then d = -1
      else 0 <= d && d <= 7 && ((-225_000 <= v - 450_000 * d && v - 450_000 * d < 225_000)
        || (d = 0 && -225_000 <= v - 3_600_000))} =
  let s = directions in
  let _a = absent in
  direction_def v; Levels.level_def s v; present_def s.range v;
  Levels.passed_def s v 8; Levels.passed_def s v 7; Levels.passed_def s v 6; Levels.passed_def s v 5;
  Levels.passed_def s v 4; Levels.passed_def s v 3; Levels.passed_def s v 2; Levels.passed_def s v 1; Levels.passed_def s v 0;
  let (cut @ total) (k : {k : int | 0 <= k && k < 8}) : {u : unit | Levels.passes s v k = (item s.bounds k <= v)} =
    Levels.passes_def s v k; Levels.equal_above_def s k in
  cut 0; cut 1; cut 2; cut 3; cut 4; cut 5; cut 6; cut 7;
  item_def s.bounds 0; item_def s.bounds 1; item_def s.bounds 2; item_def s.bounds 3;
  item_def s.bounds 4; item_def s.bounds 5; item_def s.bounds 6; item_def s.bounds 7

(* The class is 0 or 1. *)
let[@def] binary (s : scale) = match s with Five -> false | Two -> true | Wanted -> true

type answer = {
  suitable : int;      (* 1, 0, or -1 for no answer *)
  confidence : int;    (* in ten-thousandths *)
  aridity_name : int;
  aspect_name : int;
}

let no_answer = { suitable = absent; confidence = absent; aridity_name = absent; aspect_name = absent }

(* Of [n] pixels that count, [good] are suitable. *)
let[@def] is_verdict (scale : scale) (n : int) (good : int) (suitable : int) (confidence : int) =
  if not (binary scale) || n = 0 then suitable = absent && confidence = absent
  else if 2 * good >= n then
    suitable = 1 && Shares.is_share Rounding.Down Shares.Per_ten_thousand good n absent confidence
  else suitable = 0 && Shares.is_share Rounding.Down Shares.Per_ten_thousand (n - good) n absent confidence

let[@def] is_answer (i : input) (s : site) (a : answer) =
  a.aridity_name = Levels.level aridity_names s.mean_aridity
  && a.aspect_name = direction s.mean_aspect
  && is_verdict i.choices.scale (divisor i s) (number i s Suitable) a.suitable a.confidence

(* {1 What is refused (9, 12)} *)

(* From place [k] on, every number is from [low] to [high], or is [extra]. *)
let[@def] rec numbers_ok (r : int iarray) (low : int) (high : int) (extra : int) (k : int) =
  if 0 <= k && k < Iarray.length r then
    ((low <= item r k && item r k <= high) || item r k = extra) && numbers_ok r low high extra (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length r then Iarray.length r - k else 0]

(* From row [k] on, every row has [w] such numbers. *)
let[@def] rec rows_ok (g : grid) (w : int) (low : int) (high : int) (extra : int) (k : int) =
  if 0 <= k && k < Iarray.length g then
    let j : {i : int | 0 <= i && i < Iarray.length g} = k in
    let r : int iarray = Iarray.Refined.get g j in
    Iarray.length r = w && numbers_ok r low high extra 0 && rows_ok g w low high extra (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length g then Iarray.length g - k else 0]

let[@def] map_ok (g : grid) (w : int) (h : int) (low : int) (high : int) (extra : int) =
  Iarray.length g = h && rows_ok g w low high extra 0

(* From map [k] on. *)
let[@def] rec maps_ok (g : grid iarray) (w : int) (h : int) (low : int) (high : int) (extra : int) (k : int) =
  if 0 <= k && k < Iarray.length g then
    let j : {i : int | 0 <= i && i < Iarray.length g} = k in
    let m : grid = Iarray.Refined.get g j in
    map_ok m w h low high extra && maps_ok g w h low high extra (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length g then Iarray.length g - k else 0]

(* A map of yes and no holds 0 and 1. *)
let[@def] yes_no_ok (g : grid) (w : int) (h : int) = map_ok g w h 0 1 0

let[@def] areas_ok (a : int iarray) (h : int) = Iarray.length a = h && numbers_ok a 1 100_000_000 1 0

let[@def] value_ok (v : int) = -1_000_000_000 <= v && v <= 1_000_000_000

(* The limits of a distance are whole metres from 0 to 10,000. *)
let[@def] limit_ok (far : bool) (v : int) =
  value_ok v && (not far || (0 <= v && v <= 100_000_000 && metres v * 10_000 = v))

let[@def] label_ok (l : int) = 1 <= l && l <= 5

(* From test [k] on: limits that grow, each with a label from 1 to 5 or none. *)
let[@def] rec tests_ok (t : test iarray) (far : bool) (k : int) =
  if 0 <= k && k < Iarray.length t then
    let j : {i : int | 0 <= i && i < Iarray.length t} = k in
    let s : test = Iarray.Refined.get t j in
    limit_ok far s.limit && (label_ok s.label || s.label = unlisted)
    && (if k + 1 < Iarray.length t then
        let n : {i : int | 0 <= i && i < Iarray.length t} = k + 1 in
        let next : test = Iarray.Refined.get t n in
        s.limit < next.limit
      else true)
    && tests_ok t far (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length t then Iarray.length t - k else 0]

(* A table needs at least one label. *)
let[@def] table_ok (t : table) (far : bool) =
  tests_ok t.tests far 0 && (label_ok t.otherwise || t.otherwise = unlisted) && worst_test t 0 <> unlisted

(* The tables from [k] on. Those from [road] on are for distances. *)
let[@def] rec tables_ok (t : table iarray) (k : int) =
  if 0 <= k && k < Iarray.length t then
    let j : {i : int | 0 <= i && i < Iarray.length t} = k in
    let one : table = Iarray.Refined.get t j in
    table_ok one (road <= k) && tables_ok t (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length t then Iarray.length t - k else 0]

(* From line [k] on: codes from 0 to 255, each once, with labels from 1 to 5. *)
let[@def] rec lines_ok (t : line iarray) (k : int) =
  if 0 <= k && k < Iarray.length t then
    let j : {i : int | 0 <= i && i < Iarray.length t} = k in
    let l : line = Iarray.Refined.get t j in
    0 <= l.code && l.code <= 255 && label_ok l.gives && code_label t l.code (k + 1) = unlisted && lines_ok t (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length t then Iarray.length t - k else 0]

let[@def] rec code_tables_ok (t : line iarray iarray) (k : int) =
  if 0 <= k && k < Iarray.length t then
    let j : {i : int | 0 <= i && i < Iarray.length t} = k in
    let one : line iarray = Iarray.Refined.get t j in
    0 < Iarray.length one && lines_ok one 0 && code_tables_ok t (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length t then Iarray.length t - k else 0]

let[@def] range_ok (r : range) (far : bool) =
  match r with
  | From_to (a, b) -> limit_ok far a && limit_ok far b && a < b
  | Below b -> limit_ok far b
  | Above a -> limit_ok far a

let[@def] rec ranges_ok (r : range iarray) (far : bool) (k : int) =
  if 0 <= k && k < Iarray.length r then
    let j : {i : int | 0 <= i && i < Iarray.length r} = k in
    let one : range = Iarray.Refined.get r j in
    range_ok one far && ranges_ok r far (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length r then Iarray.length r - k else 0]

let[@def] rec wishes_ok (r : range iarray iarray) (k : int) =
  if 0 <= k && k < Iarray.length r then
    let j : {i : int | 0 <= i && i < Iarray.length r} = k in
    let one : range iarray = Iarray.Refined.get r j in
    0 < Iarray.length one && ranges_ok one (road <= k) 0 && wishes_ok r (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length r then Iarray.length r - k else 0]

(* From place [k] on: wanted codes of variable [v], each once. *)
let[@def] rec wanted_ok (w : int iarray) (v : int) (k : int) =
  if 0 <= k && k < Iarray.length w then on_list v (item w k) && not (among w (item w k) (k + 1)) && wanted_ok w v (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length w then Iarray.length w - k else 0]

let[@def] rec wanted_codes_ok (w : int iarray iarray) (k : int) =
  if 0 <= k && k < Iarray.length w then
    let j : {i : int | 0 <= i && i < Iarray.length w} = k in
    let one : int iarray = Iarray.Refined.get w j in
    0 < Iarray.length one && wanted_ok one k 0 && wanted_codes_ok w (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length w then Iarray.length w - k else 0]

(* 19 tables for the measured values and the distances, 5 for the codes. *)
let[@def] profile_ok (p : profile) =
  match p with
  | Default d -> Iarray.length d.tables = 19 && tables_ok d.tables 0 && Iarray.length d.lines = 5 && code_tables_ok d.lines 0
  | Own o -> Iarray.length o.ranges = 19 && wishes_ok o.ranges 0 && Iarray.length o.wanted = 5 && wanted_codes_ok o.wanted 0

let[@def] rec added (w : int iarray) (k : int) =
  if 0 < k then added w (k - 1) + item w (k - 1) else 0
[@@decreases let k : int = k in if 0 < k then k else 0]

let[@def] group_ok (total : total) (w : int iarray) (n : int) =
  Iarray.length w = n && numbers_ok w 0 100 0 0 && (match total with Accept -> true | Refuse -> added w n = 100)

let[@def] weights_ok (total : total) (w : weights) =
  group_ok total w.climate 4 && group_ok total w.topsoil 4 && group_ok total w.subsoil 4
  && group_ok total w.rooting 4 && group_ok total w.soil 5 && group_ok total w.topography 3
  && group_ok total w.ecology 2 && group_ok total w.distances 3 && group_ok total w.final 5

let[@def] scale_ok (p : profile) (s : scale) =
  match p, s with Default _, Five -> true | Default _, Two -> true | Default _, Wanted -> false
  | Own _, Five -> false | Own _, Two -> false | Own _, Wanted -> true

let[@def] mean_ok (v : int) = value_ok v || v = no_value

let[@def] rec sites_ok (s : site iarray) (w : int) (h : int) (k : int) =
  if 0 <= k && k < Iarray.length s then
    let j : {i : int | 0 <= i && i < Iarray.length s} = k in
    let one : site = Iarray.Refined.get s j in
    yes_no_ok one.pixels w h && mean_ok one.mean_aridity && mean_ok one.mean_aspect && sites_ok s w h (k + 1)
  else true
[@@decreases let k : int = k in if 0 <= k && k < Iarray.length s then Iarray.length s - k else 0]

(* No map has more than 1,000,000 columns or rows, and those of 10 m have three times as many
   as those of 30 m. *)
let[@def] acceptable (i : input) =
  let w : int = width i in
  let h : int = height i in
  3 * w <= 1_000_000 && 3 * h <= 1_000_000
  && yes_no_ok i.inside w h
  && Iarray.length i.measured = 16 && maps_ok i.measured w h (-1_000_000_000) 1_000_000_000 no_value 0
  && Iarray.length i.codes = 4 && maps_ok i.codes w h 0 255 no_code 0
  && yes_no_ok i.roads w h && yes_no_ok i.streams w h
  && Iarray.length i.years = 3 && maps_ok i.years (3 * w) (3 * h) 0 255 no_code 0
  && areas_ok i.areas h && areas_ok i.small_areas (3 * h)
  && profile_ok i.profile && weights_ok i.choices.total i.weights && scale_ok i.profile i.choices.scale
  && sites_ok i.sites w h 0

(* {1 The result} *)

type result = {
  accepted : bool;
  pixels : figures iarray iarray;   (* a row for each row of 30 m, none when refused *)
  answers : answer iarray;          (* one for each site, none when refused *)
}

let[@def] same (a : figures) (b : figures) =
  a.state = b.state && a.suits = b.suits && a.land_class = b.land_class && a.climate_score = b.climate_score
  && a.soil_score = b.soil_score && a.topography_score = b.topography_score && a.ecology_score = b.ecology_score
  && a.distances_score = b.distances_score && a.final_score = b.final_score

(* The result for a pixel. *)
let[@def] at_pixel (i : input) (y : int) (x : int) (f : figures) = same f (figures i x y)

(* Row [y] of the results holds the figures of every pixel of the row. *)
let[@def] row_right (i : input) (y : int) (r : figures iarray) =
  Iarray.length r = width i && Fill.every (at_pixel i y) r 0 (width i)

let[@def] at_site (i : input) (k : int) (a : answer) =
  if 0 <= k && k < Iarray.length i.sites then
    let j : {n : int | 0 <= n && n < Iarray.length i.sites} = k in
    let s : site = Iarray.Refined.get i.sites j in
    is_answer i s a
  else false

(* The contract of the whole program. [Laws.pixel], [Laws.site] and [Laws.refused] say what
   it means for one pixel and one site. *)
let[@def] is_result (i : input) (r : result) =
  r.accepted = acceptable i
  && (if r.accepted then
      Iarray.length r.pixels = height i && Fill.every (row_right i) r.pixels 0 (height i)
      && Iarray.length r.answers = Iarray.length i.sites && Fill.every (at_site i) r.answers 0 (Iarray.length i.sites)
    else Iarray.length r.pixels = 0 && Iarray.length r.answers = 0)

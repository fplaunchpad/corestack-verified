(* Water bodies from maps of land cover, sections 1, 3 and 9 of the rule. Definition. *)
open Walk_spec

type years = All | But_last
type gap = Ignore | Strict

(* Positions and steps are whole numbers over [unit_of], which is above 0. A map and [inside] have a character for each pixel,
   row after row from the north, and [areas] has the area of a pixel for each row, in square centimetres. *)
type maps = {
  unit_of : Bigint.t; x0 : Bigint.t; y0 : Bigint.t; dx : Bigint.t; dy : Bigint.t;
  rows : int; cols : int; inside : string; codes : string list; areas : int iarray;
  years : years; gap : gap; join : join; least : Bigint.t }

external code_of : char -> int @@ total = "%identity"

(* The code of the character at place [i], and 0 outside the text. *)
let[@def] byte (s : string) (i : int) : int @ ghost =
  ghost_ (match Vox_iarray.at (Vox_string_view.contents s) i with Some c -> code_of c | None -> 0)
let[@def] size (s : string) : int @ ghost = ghost_ (Iarray.length (Vox_string_view.contents s))

(* {1 Wet pixels} *)

let[@def] is_water (c : int) = c = 2 || c = 3 || c = 4
let[@def] is_known (c : int) = 1 <= c && c <= 13

let[@def] rec water_once (codes : string list) (i : int) : bool @ ghost =
  ghost_ (match codes with [] -> false | s :: rest -> is_water (byte s i) || water_once rest i)
let[@def] rec known_always (codes : string list) (i : int) : bool @ ghost =
  ghost_ (match codes with [] -> true | s :: rest -> is_known (byte s i) && known_always rest i)

let[@def] rec without_last (codes : string list) = match codes with [] -> [] | [_] -> [] | s :: rest -> s :: without_last rest
let[@def] used (g : maps) = match g.years, g.codes with But_last, _ :: _ :: _ -> without_last g.codes | _ -> g.codes

let[@def] is_wet (g : maps) (i : int) : bool @ ghost =
  ghost_ (byte g.inside i <> 0 && water_once (used g) i && (match g.gap with Ignore -> true | Strict -> known_always (used g) i))

(* {1 Refusals of the whole run}  The first one that holds, in the order of the rule. *)

type reason = No_map | Do_not_fit | Bad_step | Grid_out_of_range | Bad_pixel_area | Bad_least

let[@def] rec all_have (n : Bigint.t) (codes : string list) : bool @ ghost =
  ghost_ (match codes with [] -> true | s :: rest -> Bigint.equal (Bigint.of_int (size s)) n && all_have n rest)

module Reach = struct
  open Bigint
  let[@def] pixels (g : maps) = of_int g.rows * of_int g.cols
  let[@def] steps_right (g : maps) = 0Z < g.dx && 0Z < g.dy
  let[@def] in_range (g : maps) =
    -180Z * g.unit_of <= g.x0 && g.x0 + of_int g.cols * g.dx <= 180Z * g.unit_of
    && g.y0 <= 60Z * g.unit_of && -60Z * g.unit_of <= g.y0 - of_int g.rows * g.dy
  let[@def] least_right (g : maps) = 1Z <= g.least
end

let[@def] fits (g : maps) : bool @ ghost =
  ghost_ (1 <= g.rows && g.rows <= 50_000 && 1 <= g.cols && g.cols <= 50_000 && Iarray.length g.areas = g.rows
    && Bigint.equal (Bigint.of_int (size g.inside)) (Reach.pixels g) && all_have (Reach.pixels g) g.codes)

(* The first [n] rows have pixels of 1 to 2,000,000,000 square centimetres. *)
let[@def] rec areas_right (a : int iarray) (n : int) =
  if 0 < n then 1 <= at a (n - 1) && at a (n - 1) <= 2_000_000_000 && areas_right a (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] refused (g : maps) : reason option @ ghost =
  ghost_ (match g.codes with
    | [] -> Some No_map
    | _ ->
      if not (fits g) then Some Do_not_fit else if not (Reach.steps_right g) then Some Bad_step else if not (Reach.in_range g) then Some Grid_out_of_range
      else if not (areas_right g.areas g.rows) then Some Bad_pixel_area else if not (Reach.least_right g) then Some Bad_least else None)

(* {1 Sums over pixels} *)

(* What is added up: 1, the row, the column, the area, and the position of the centre of the pixel over [2 unit_of]. *)
type what = Number | Rows | Columns | Areas | East | North

let[@def] value (g : maps) (what : what) (i : int) : Bigint.t =
  let r = Bigint.of_int (row g.cols i) in let c = Bigint.of_int (col g.cols i) in
  match what with
  | Number -> 1Z
  | Rows -> r
  | Columns -> c
  | Areas -> Bigint.of_int (at g.areas (row g.cols i))
  | East -> Bigint.( + ) (Bigint.( * ) 2Z g.x0) (Bigint.( * ) (Bigint.( + ) (Bigint.( * ) 2Z c) 1Z) g.dx)
  | North -> Bigint.( - ) (Bigint.( * ) 2Z g.y0) (Bigint.( * ) (Bigint.( + ) (Bigint.( * ) 2Z r) 1Z) g.dy)

(* Over those of the first [n] pixels that have the number [b] in [a]. *)
let[@def] rec total (g : maps) (what : what) (a : int iarray) (b : int) (n : int) : Bigint.t =
  if 0 < n then Bigint.( + ) (total g what a b (n - 1)) (if at a (n - 1) = b then value g what (n - 1) else 0Z) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The first and the last row or column of these pixels. *)
type axis = Down | Right
let[@def] place (g : maps) (axis : axis) (i : int) = match axis with Down -> row g.cols i | Right -> col g.cols i
let[@def] rec lowest (g : maps) (axis : axis) (a : int iarray) (b : int) (n : int) =
  if 0 < n then
    let l = lowest g axis a b (n - 1) in let p = place g axis (n - 1) in if at a (n - 1) = b && p < l then p else l
  else 50_000
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec highest (g : maps) (axis : axis) (a : int iarray) (b : int) (n : int) =
  if 0 < n then
    let h = highest g axis a b (n - 1) in let p = place g axis (n - 1) in if at a (n - 1) = b && h < p then p else h
  else -1
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The numbers of the bodies}  [first] has for each wet pixel the first pixel of its body. *)

(* A first pixel whose body has enough pixels. *)
let[@def] stays (g : maps) (first : int iarray) (p : int) =
  0 <= p && at first p = p && Bigint.( <= ) g.least (total g Number first p (Iarray.length first))
let[@def] rec before (g : maps) (first : int iarray) (p : int) : int =
  if 0 < p then before g first (p - 1) + (if stays g first (p - 1) then 1 else 0) else 0
[@@decreases let p : int = p in if 0 < p then p else 0]

(* The number of the body of pixel [i], and -1 when it is dry or its body is left out. *)
let[@def] number (g : maps) (first : int iarray) (i : int) =
  let p = at first i in if stays g first p then before g first p else -1

(* {1 The figures of a body}  [a] has the number of each pixel. *)

type figures = { area : Bigint.t; x : Bigint.t; y : Bigint.t }
type body = Body of int * figures | Too_wide of int | Too_large of int

module Figure = struct
  open Bigint
  (* A mean over [k] pixels, to the nearest 10^-9 degree. *)
  let[@def] mean (g : maps) (sum : t) (k : t) = Real_spec.nearest (1_000_000_000Z * sum) (2Z * g.unit_of * k)
  (* From the outer edge of the first pixel to that of the last. *)
  let[@def] wider (g : maps) (step : t) (low : int) (high : int) = 2Z * g.unit_of < (of_int high - of_int low + 1Z) * step
  let[@def] most (u : unit) = 1_000_000_000_000_000Z
  let[@def] too_large (area : t) = most () < area
end

let[@def] body_is (g : maps) (a : int iarray) (b : int) (r : body) =
  let n = Iarray.length a in
  let k = total g Number a b n in
  let area = total g Areas a b n in
  let wide = Figure.wider g g.dx (lowest g Right a b n) (highest g Right a b n) || Figure.wider g g.dy (lowest g Down a b n) (highest g Down a b n) in
  match r with
  | Too_wide p -> Bigint.equal (Bigint.of_int p) k && wide
  | Too_large p -> Bigint.equal (Bigint.of_int p) k && not wide && Figure.too_large area
  | Body (p, f) ->
    Bigint.equal (Bigint.of_int p) k && not wide && not (Figure.too_large area) && Bigint.equal f.area area
    && Bigint.equal f.x (Figure.mean g (total g East a b n) k) && Bigint.equal f.y (Figure.mean g (total g North a b n) k)

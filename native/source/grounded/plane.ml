(* What change, terrain and relief need of the ground area: the area of a row from the corner of a grid, in place of an array
   that is given. Sums and maps are those of ../shared_terrain.ml. *)
open Outline_spec
open Shared_sums
open Shared_terrain

(* {1 The area of a row} *)

let[@def] number_of (b : binary) : Shared_whole.number = Binary (b.m, b.e)
let[@def] frame_of (c : corner) : Shared_whole.frame =
  { left = number_of c.x; top = number_of c.y; wide = number_of c.dx; high = number_of c.dy }

(* In square centimetres, and 0 for a row that has none. *)
let[@def] area_in : corner -> (int -> int) @ total = fun c r -> Earth.cm2 (frame_of c) r

(* 1 for a row without an area. *)
let[@def] no_area : corner -> (int -> int) @ total = fun c r -> if Earth.has (frame_of c) r then 0 else 1

(* No pixel that is inside is in a row without an area. *)
let[@def] all_have (at : (place -> int) @ total) (c : corner) = everywhere at (no_area c) 15 = 0

(* {1 The same grid}  [Earth] and the outline take the numbers of the corner in units of their own. A degree has nine times as
   many in the one as in the other. *)

module Nine = struct
  open Bigint
  (* [v] units of the outline are the number of the file. *)
  let (times @ total) (b : {b : binary | Stdlib.( <= ) (-100) b.e && Stdlib.( <= ) b.e 300})
      (v : {v : number | Shared_meaning.says b v}) :
      {u : unit | Shared_whole.Exact.exact (number_of b) && Shared_whole.Exact.units (number_of b) = 9Z * v} =
    let x = number_of b in
    number_of_def b; Shared_meaning.says_def b v; Outline_exact.is_binary_def b.m b.e v;
    Shared_whole.Number.binary_taken b.m b.e; Shared_whole.Exact.above_def x; Shared_whole.Exact.below_def x;
    Shared_whole.Exact.degree_def ();
    let regroup (v : Bigint.t) (p : Bigint.t) (a : Bigint.t) (d : Bigint.t) :
      {u : unit | (9Z * v) * p = 9Z * (v * p) && a * (9Z * d) = 9Z * (a * d)} = () in
    regroup v (Shared_whole.Exact.below x) (Shared_whole.Exact.above x) (Outline_exact.degree ());
    Shared_whole.Number.units_are x (9Z * v)

  (* The west and north side are those of the grid, and the width and height of a pixel are two halves of it. *)
  let[@def] same_place (c : corner) (f : Shared_whole.frame) =
    let g = grid_of c in
    Shared_whole.Exact.units f.left = 9Z * g.west && Shared_whole.Exact.units f.top = 9Z * g.north
    && Shared_whole.Exact.units f.wide = 9Z * (2Z * g.half_width) && Shared_whole.Exact.units f.high = 9Z * (2Z * g.half_height)
end

let (frame_is @ total) (c : {c : corner | good_corner c}) :
    {u : unit | Nine.same_place c (frame_of c) && Shared_whole.frame_exact (frame_of c)} =
  let f = frame_of c in let g = grid_of c in
  frame_of_def c; Nine.same_place_def c f; Shared_whole.frame_exact_def f; good_corner_def c; grid_of_def c;
  half_def c.dx; half_def c.dy; taken_def (half c.dx); taken_def (half c.dy); taken_def c.x; taken_def c.y;
  Shared_meaning.grid_is c; Shared_meaning.grid_says_def c g;
  let width : number = Bigint.mul 2Z g.half_width in let height : number = Bigint.mul 2Z g.half_height in
  Nine.times c.x g.west; Nine.times c.y g.north; Nine.times c.dx width; Nine.times c.dy height

(* {1 The list for the programs}  [a] has the areas of the [n] rows from [row] on, and each of these rows has one. *)
let[@def] rec serves (a : Zone.areas) (c : corner) (row : int) (n : int) =
  if 0 < n then
    let r = row + (n - 1) in
    Earth.has (frame_of c) r && Zone.area_at a (n - 1) = (area_in c) r && serves a c row (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

type line = {r : int | -1_000_000_000_000 <= r && r <= 1_000_000_000_000}

let rec (served @ total) (a : Zone.areas) (c : corner) (row : line) (n : {n : int | 0 <= n && n <= 40_000
    && serves a c row n}) (r : int) :
    {u : unit | cells_are a (area_in c) row n && (r < row || row + n <= r || (no_area c) r = 0)} =
  serves_def a c row n; let x = area_in c in cells_are_def a x row n; no_area_def c r;
  if n <= 0 then () else served a c row (n - 1) r
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A number of an array, as a list of areas has it. *)
let[@def] held : int iarray -> (int -> int) @ total = fun a i ->
  let v = Ground_answer.at a i in if 0 <= v && v <= 2_000_000_000 then v else 0

let rec (filled @ total) (z : Zone.areas) (c : corner) (a : int iarray) (row : line)
    (all : {n : int | 0 <= n && n <= 40_000 && cells_are z (held a) 0 n})
    (n : {n : int | 0 <= n && n <= all && Earth.holds a (frame_of c) row n}) : {u : unit | serves z c row n} =
  Earth.holds_def a (frame_of c) row n; serves_def z c row n;
  if n <= 0 then () else begin
    let r = row + (n - 1) in
    filled z c a row all (n - 1); cells_place z (held a) 0 all (n - 1); held_def a (n - 1); area_in_def c r;
    Earth.cm2_is (frame_of c) r
  end
[@@decreases let n : int = n in if 0 < n then n else 0]

type rows = Rows of Zone.areas | Lack of Earth.lack

let areas (c : {c : corner | good_corner c}) (row : line) (n : {n : int | 0 <= n && n <= 40_000}) :
    {o : rows | match o with Rows a -> Iarray.length a = n && serves a c row n | Lack l -> Earth.lacks (frame_of c) row n l} =
  let f = frame_of c in
  ghost_ (frame_is c);
  match Earth.areas f row n with
  | Lack l -> Lack l
  | Areas a ->
    let at = held a in
    let (value @ total) (i : int) : {v : Zone.pixel_area | v = at i} =
      ghost_ (held_def a i; Ground_answer.at_def a i);
      if 0 <= i && i < Iarray.length a then (let v = Iarray.Refined.get a i in if 0 <= v
        && v <= 2_000_000_000 then v else 0) else 0 in
    let z = cells at value 0 n in ghost_ (filled z c a row n n); Rows z

(* The list for no row. *)
let[@def] nothing (u : unit) : ground = let none : Zone.areas = [: :] in { first = 0; cells = none }

(* {1 The rows of an outline} *)

type window = Outline_answer.window

(* The window is the smallest that holds the outline, and [a] has the areas of its rows. *)
let[@def] ready (c : corner) (o : region) (w : window) (a : Zone.areas) =
  Outline_answer.right (grid_of c) o (Outline w) && Iarray.length a = w.height && serves a c w.row w.height

(* So it has what the programs need, and each of its rows has an area. *)
let (ready_is @ total) (c : corner) (o : region) (w : window) (a : {a : Zone.areas | ready c o w a}) (r : int) :
    {u : unit | Outline_answer.window_right (grid_of c) o w && cells_are a (area_in c) w.row w.height
      && (r < w.row || w.row + w.height <= r || (no_area c) r = 0)} =
  ready_def c o w a; Outline_answer.right_def (grid_of c) o (Outline w); Outline_answer.window_right_def (grid_of c) o w;
  served a c w.row w.height r

(* A row of the outline has no area, and why. *)
let[@def] lacks_area (c : corner) (o : region) (w : window) (l : Earth.lack) =
  Outline_answer.right (grid_of c) o (Outline w) && Earth.lacks (frame_of c) w.row w.height l

type found = Found of window * Zone.areas | Bare of window * Earth.lack | Outside of Outline_answer.answer

let find (c : {c : corner | good_corner c}) (o : region) :
    {a : found | match a with Found (w, g) -> ready c o w g | Bare (v, l) -> lacks_area c o v l
      | Outside a -> (match a with Outline _ -> false | _ -> Outline_answer.right (grid_of c) o a)} =
  let q = grid_of c in
  match Outline_kernel.outline q o with
  | Outline w ->
    ghost_ (Outline_answer.right_def q o (Outline w); Outline_answer.window_right_def q o w);
    (match areas c w.row w.height with
     | Rows g -> ghost_ (ready_def c o w g); Found (w, g)
     | Lack l -> ghost_ (lacks_area_def c o w l); Bare (w, l))
  | a -> Outside a

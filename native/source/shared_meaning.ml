(* What the definitions of [Shared_terrain] mean, in the numbers and bytes of the files. Each law is for input of any size. *)
open Outline_spec
open Shared_terrain

(* [v] is the number of the file, in units. *)
let[@def] says (b : binary) (v : number) = Outline_exact.is_binary b.m b.e v

let (unit_says @ total) (b : {b : binary | taken b}) : {u : unit | says b (units b)} = says_def b (units b); units_are b (units b)

(* {1 The outline}  Each part of the file is a part of the region, each of its rings a ring, holes too, and each corner a
   point with
   the longitude first. *)
let[@def] rec ring_says (l : (binary * binary) list) (r : ring) =
  match l, r with
  | [], [] -> true
  | (longitude, latitude) :: l, p :: r -> says longitude p.x && says latitude p.y && ring_says l r
  | _ -> false
let[@def] rec part_says (l : (binary * binary) list list) (p : part) =
  match l, p with [], [] -> true | a :: l, r :: p -> ring_says a r && part_says l p | _ -> false
let[@def] rec region_says (l : outline) (o : region) =
  match l, o with [], [] -> true | a :: l, p :: o -> part_says a p && region_says l o | _ -> false

let rec (ring_is @ total) (l : {l : (binary * binary) list | ring_taken l}) : {u : unit | ring_says l (ring_of l)} =
  ring_taken_def l; ring_of_def l; ring_says_def l (ring_of l);
  match l with [] -> () | (x, y) :: rest -> unit_says x; unit_says y; ring_is rest
let rec (part_is @ total) (l : {l : (binary * binary) list list | part_taken l}) : {u : unit | part_says l (part_of l)} =
  part_taken_def l; part_of_def l; part_says_def l (part_of l);
  match l with [] -> () | r :: rest -> ring_is r; part_is rest
let rec (region_is @ total) (l : {l : outline | all_taken l}) : {u : unit | region_says l (region_of l)} =
  all_taken_def l; region_of_def l; region_says_def l (region_of l);
  match l with [] -> () | p :: rest -> part_is p; region_is rest

(* {1 The grid}  The corner in the file is the north-west one of the first pixel, and two halves are its width and its height. *)
let[@def] grid_says (c : corner) (g : grid) =
  let w : number = g.half_width in let h : number = g.half_height in
  says c.x g.west && says c.y g.north && says c.dx (Bigint.mul 2Z w) && says c.dy (Bigint.mul 2Z h)

let (grid_is @ total) (c : {c : corner | good_corner c}) : {u : unit | grid_says c (grid_of c)} =
  good_corner_def c; grid_of_def c; grid_says_def c (grid_of c); half_def c.dx; half_def c.dy;
  taken_def (half c.dx); taken_def (half c.dy); unit_says c.x; unit_says c.y; unit_says (half c.dx); unit_says (half c.dy);
  let w : number = units (half c.dx) in let h : number = units (half c.dy) in
  says_def (half c.dx) w; says_def (half c.dy) h; says_def c.dx (Bigint.mul 2Z w); says_def c.dy (Bigint.mul 2Z h);
  Outline_exact.one_step_finer c.dx.m c.dx.e w; Outline_exact.one_step_finer c.dy.m c.dy.e h

(* Rasters on one grid have the same corner, the same width and height of a pixel, and as many rows and columns. *)
let (one_place @ total) (a : file) (b : {b : file | same_grid a b}) :
    {u : unit | units a.corner.x = units b.corner.x && units a.corner.y = units b.corner.y
      && units a.corner.dx = units b.corner.dx && units a.corner.dy = units b.corner.dy && a.across = b.across
        && a.down = b.down} =
  same_grid_def a b;
  let same (p : binary) (q : {q : binary | same_number p q}) : {u : unit | units p = units q} =
    same_number_def p q; same_units_def p q; units_def p; units_def q in
  same a.corner.x b.corner.x; same a.corner.y b.corner.y; same a.corner.dx b.corner.dx; same a.corner.dy b.corner.dy

(* {1 The values}  Byte number [r * across + c] of the file is the value in row [r] and column [c]. [Outline_map.byte_of]
   finds one for each pixel. *)
let (byte_is @ total) (f : {f : file | Outline_map.whole (raster_of f)}) (r : {r : int | 0 <= r && r < f.down})
    (c : {c : int | 0 <= c && c < f.across}) (i : {i : int | 0 <= i && i < Outline_map.size f.bytes}) :
    {u : unit | not (Bigint.( = ) (Bigint.of_int i) (Outline_map.product r f.across c))
      || value_of f { r; c } = Outline_map.code (Outline_map.byte f.bytes i)} =
  let t : Outline_map.raster = { across = f.across; down = f.down; bytes = f.bytes } in
  raster_of_def f; value_of_def f { r; c }; Outline_map.value_at_def t r c; Outline_map.start_def t r;
  let _ = Outline_map.byte_of t r c in ()

(* Beyond its rows and columns there is no value. *)
let (none_beyond @ total) (f : file) (r : int) (c : {c : int | r < 0 || f.down <= r || c < 0 || f.across <= c}) :
    {u : unit | value_of f { r; c } = 255} =
  value_of_def f { r; c }; raster_of_def f; Outline_map.value_at_def (raster_of f) r c

(* {1 Ground areas}  Number [i] of the list, from 0, is the area of row [first + i]. A row has an area when the list has one
   above 0
   for it. *)
let (ground_is @ total) (g : {g : ground | -1_000_000_000_000 <= g.first && g.first <= 1_000_000_000_000}) (i : int) :
    {u : unit | let n : int = Iarray.length g.cells in
      if 0 <= i && i < n then (ground_at g) (g.first + i) = Zone.area_at g.cells i
        && ((lacks g) (g.first + i) = 0) = (0 < Zone.area_at g.cells i)
      else not (i < 0 && -1_000_000_000_000 <= i || n <= i && i <= 1_000_000_000_000) || (lacks g) (g.first + i) = 1} =
  let r = g.first + i in ground_at_def g r; lacks_def g r; Zone.area_at_def g.cells (r - g.first)

(* Each pixel that is inside, in any place up to 10^12 rows and columns from the corner, is in a row with an area. *)
let[@def] in_plane (p : place) = -1_000_000_000_000 <= p.r && p.r < 1_000_000_000_000 && -1_000_000_000_000 <= p.c
  && p.c < 1_000_000_000_000

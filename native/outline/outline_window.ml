(* A right window has exactly the pixels of its outline, for every row and column. *)
open Outline_spec
open Outline_laws
open Outline_answer

(* {1 Centres are in order} *)

let (rows_go_south @ total) (g : grid) (r : int) (s : {s : int | r <= s}) :
    {u : unit | centre_y g s <= centre_y g r} =
  centre_y_def g r; centre_y_def g s;
  let share (a : Bigint.t) (b : Bigint.t) (h : positive) : {o : unit | a < b || Bigint.mul a h >= Bigint.mul b h} =
    let h : Bigint.t = h in
    let apart (a : Bigint.t) (b : Bigint.t) (h : Bigint.t) : {o : unit | Bigint.mul (Bigint.sub a b) h = Bigint.sub (Bigint.mul a h) (Bigint.mul b h)} = () in
    apart a b h; signs (Bigint.sub a b) h in
  share Bigint.(2Z * of_int s + 1Z) Bigint.(2Z * of_int r + 1Z) g.half_height

let (columns_go_east @ total) (g : grid) (c : int) (d : {d : int | c <= d}) :
    {u : unit | centre_x g c <= centre_x g d} =
  centre_x_def g c; centre_x_def g d;
  let share (a : Bigint.t) (b : Bigint.t) (h : positive) : {o : unit | a < b || Bigint.mul a h >= Bigint.mul b h} =
    let h : Bigint.t = h in
    let apart (a : Bigint.t) (b : Bigint.t) (h : Bigint.t) : {o : unit | Bigint.mul (Bigint.sub a b) h = Bigint.sub (Bigint.mul a h) (Bigint.mul b h)} = () in
    apart a b h; signs (Bigint.sub a b) h in
  share Bigint.(2Z * of_int d + 1Z) Bigint.(2Z * of_int c + 1Z) g.half_width

(* {1 Outside the window} *)

type place = {n : int | -2_000_000_000_000 <= n && n <= 2_000_000_000_000}
type size = {n : int | 0 <= n && n <= 40_000}

let[@def] outside (row : int) (col : int) (height : int) (width : int) (r : int) (c : int) =
  r < row || row + height <= r || c < col || col + width <= c

(* The corners of a ring are on the far side of a line that has the centre on its near
   side. Which line, depends on the side of the window on which the centre is. *)
let rec (sides @ total) (g : grid) (row : place) (col : place) (height : size) (width : size) (ps : point list)
    (r : int) (c : int) :
    {u : unit | all_framed g row col height width ps === false
      || ((row <= r || all_below (centre_y g r) ps)
        && (r < row + height || all_above (Bigint.add (centre_y g r) 1Z) ps)
        && (col <= c || all_east { x = Bigint.add (centre_x g c) 1Z; y = 0Z } { x = 0Z; y = 1Z } ps)
        && (c < col + width || all_west { x = centre_x g c; y = 0Z } { x = 0Z; y = 1Z } ps))} =
  let east = { x = Bigint.add (centre_x g c) 1Z; y = 0Z } in let west = { x = centre_x g c; y = 0Z } in
  let north : point = { x = 0Z; y = 1Z } in
  all_framed_def g row col height width ps;
  all_below_def (centre_y g r) ps; all_above_def (Bigint.add (centre_y g r) 1Z) ps;
  all_east_def east north ps; all_west_def west north ps;
  match ps with
  | [] -> ()
  | p :: rest ->
    sides g row col height width rest r c; framed_def g row col height width p;
    west_of_def east north p; west_of_def west north p;
    if r < row then rows_go_south g r (row - 1) else ();
    if row + height <= r then rows_go_south g (row + height) r else ();
    if c < col then columns_go_east g c (col - 1) else ();
    if col + width <= c then columns_go_east g (col + width) c else ()

let (ring_outside @ total) (g : grid) (row : place) (col : place) (height : size) (width : size)
    (ring : {p : point list | all_framed g row col height width p}) (r : int)
    (c : {c : int | outside row col height width r c}) :
    {u : unit | in_ring ring (centre_x g c) (centre_y g r) === false} =
  let x = centre_x g c in let y = centre_y g r in let o = { x; y } in
  let east = { x = Bigint.add x 1Z; y = 0Z } in let west = { x; y = 0Z } in
  let north : slope = { x = 0Z; y = 1Z } in
  outside_def row col height width r c; sides g row col height width ring r c;
  west_of_def east north o; west_of_def west north o;
  if r < row then ring_level y ring x y
  else if row + height <= r then ring_level (Bigint.add y 1Z) ring x y
  else if c < col then ring_east east north ring o
  else ring_west west north ring o

let rec (framed_both @ total) (g : grid) (row : int) (col : int) (height : int) (width : int) (a : point list) (b : point list) :
    {u : unit | all_framed g row col height width (both a b)
      === (all_framed g row col height width a && all_framed g row col height width b)} =
  both_def a b; all_framed_def g row col height width a; all_framed_def g row col height width (both a b);
  match a with [] -> () | _ :: rest -> framed_both g row col height width rest b

let rec (part_outside @ total) (g : grid) (row : place) (col : place) (height : size) (width : size)
    (part : {p : part | all_framed g row col height width (part_corners p)}) (r : int)
    (c : {c : int | outside row col height width r c}) :
    {u : unit | in_part part (centre_x g c) (centre_y g r) === false} =
  in_part_def part (centre_x g c) (centre_y g r); part_corners_def part;
  match part with
  | [] -> ()
  | ring :: rest ->
    framed_both g row col height width ring (part_corners rest);
    ring_outside g row col height width ring r c; part_outside g row col height width rest r c

let rec (region_outside @ total) (g : grid) (row : place) (col : place) (height : size) (width : size)
    (region : {p : region | all_framed g row col height width (corners p)}) (r : int)
    (c : {c : int | outside row col height width r c}) :
    {u : unit | in_region region (centre_x g c) (centre_y g r) === false} =
  in_region_def region (centre_x g c) (centre_y g r); corners_def region;
  match region with
  | [] -> ()
  | part :: rest ->
    framed_both g row col height width (part_corners part) (corners rest);
    part_outside g row col height width part r c; region_outside g row col height width rest r c

(* {1 The whole grid} *)

let rec (in_row @ total) (g : grid) (region : region) (s : spans) (r : int) (col : place) (n : size)
    (c : {c : int | col <= c && c < col + n}) :
    {u : unit | row_right g region s r col n === false || member s c = belongs g region r c} =
  row_right_def g region s r col n;
  if c = col + (n - 1) then () else in_row g region s r col (n - 1) c
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (in_rows @ total) (g : grid) (region : region) (rows : spans iarray) (row : place) (col : int) (width : int)
    (n : {n : size | n <= Iarray.length rows}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | rows_right g region rows row col width n === false
      || row_right g region (row_at rows i) (row + i) col width} =
  rows_right_def g region rows row col width n;
  if i = n - 1 then () else in_rows g region rows row col width (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The window has a pixel exactly when it belongs to the outline, wherever the pixel is. *)
let (exact @ total) (g : grid) (region : region) (w : {w : window | window_right g region w})
    (r : int) (c : int) : {u : unit | has w r c = belongs g region r c} =
  window_right_def g region w; has_def w r c; belongs_def g region r c;
  let height = Iarray.length w.rows in
  if w.row <= r && r < w.row + height && w.col <= c && c < w.col + w.width then begin
    let i : {i : int | 0 <= i && i < Iarray.length w.rows} = r - w.row in
    in_rows g region w.rows w.row w.col w.width height i;
    in_row g region (row_at w.rows i) r w.col w.width c
  end else begin
    outside_def w.row w.col height w.width r c;
    region_outside g w.row w.col height w.width region r c
  end

(* {1 Two outlines on two sides of a line} *)

let rec (west_both @ total) (l : point) (d : point) (a : point list) (b : point list) :
    {u : unit | all_west l d (both a b) === (all_west l d a && all_west l d b)
      && all_east l d (both a b) === (all_east l d a && all_east l d b)} =
  both_def a b; all_west_def l d a; all_west_def l d (both a b); all_east_def l d a; all_east_def l d (both a b);
  match a with [] -> () | _ :: rest -> west_both l d rest b

let rec (part_side @ total) (l : point) (d : slope) (part : part) (p : point) :
    {u : unit | in_part part p.x p.y === false
      || ((all_west l d (part_corners part) === false || 0Z < west_of l d p)
        && (all_east l d (part_corners part) === false || west_of l d p <= 0Z))} =
  in_part_def part p.x p.y; part_corners_def part;
  match part with
  | [] -> ()
  | ring :: rest ->
    west_both l d ring (part_corners rest); part_side l d rest p;
    if all_west l d ring then ring_west l d ring p else ();
    if all_east l d ring then ring_east l d ring p else ()

let rec (region_side @ total) (l : point) (d : slope) (region : region) (p : point) :
    {u : unit | in_region region p.x p.y === false
      || ((all_west l d (corners region) === false || 0Z < west_of l d p)
        && (all_east l d (corners region) === false || west_of l d p <= 0Z))} =
  in_region_def region p.x p.y; corners_def region;
  match region with
  | [] -> ()
  | part :: rest ->
    west_both l d (part_corners part) (corners rest); part_side l d part p; region_side l d rest p

(* Outlines with any number of rings and parts, one with all corners west of a line or on
   it and the other with all corners east of it or on it, share no pixel. *)
let (apart @ total) (g : grid) (l : point) (d : slope) (west : {a : region | all_west l d (corners a)})
    (east : {b : region | all_east l d (corners b)}) (r : int) (c : int) :
    {u : unit | (belongs g west r c && belongs g east r c) = false} =
  let p = { x = centre_x g c; y = centre_y g r } in
  belongs_def g west r c; belongs_def g east r c; region_side l d west p; region_side l d east p

(* A ring cut along a line from corner to corner: every pixel of the ring is in one of the
   two pieces and not in both, and no other pixel is in one. *)
let (cut_pixels @ total) (g : grid) (l : point) (d : slope) (a : point) (p : point list) (b : point) (q : point list)
    (west : {r : ring | r === (a :: join p [b]) && all_west l d r})
    (east : {r : ring | r === (b :: join q [a]) && all_east l d r}) (r : int) (c : int) :
    {u : unit | belongs g [[a :: join p (b :: q)]] r c = (belongs g [[west]] r c || belongs g [[east]] r c)
      && (belongs g [[west]] r c && belongs g [[east]] r c) = false} =
  let x = centre_x g c in let y = centre_y g r in
  let one (ring : ring) : {u : unit | belongs g [[ring]] r c === in_ring ring x y} =
    let nil : region = [] in let none : part = [] in let part = [ring] in
    belongs_def g [part] r c; in_region_def [part] x y; in_region_def nil x y; in_part_def part x y; in_part_def none x y in
  one (a :: join p (b :: q)); one west; one east; cut l d a p b q west east { x; y }

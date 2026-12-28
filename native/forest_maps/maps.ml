(* The code of program A for a file that is not refused: the new grid, the edges of the forest, the distances and the threshold. *)
open Bytes_spec
open Maps_spec
open Maps_read
open Walk_spec
module View = Vox_string_view

(* {1 What an accepted file has} *)

type accepted = {b : bytes | refused b === None}
let (accepted @ total) (b : accepted) :
    {u : unit | 168 <= Iarray.length b && 1 <= rows b && rows b <= 1_000_000 && 1 <= cols b && cols b <= 1_000_000 && 1 <= wide b && 1 <= tall b && (kind b = 1 || kind b = 2)
      && (kind b = 1 || (wide b <= 1_000_000 && tall b <= 1_000_000)) && (kind b = 2 || Side.right b)
      && yes_no (regrown b) && yes_no (border b) && yes_no (blank b) && 1 <= share b && share b <= 1_000 && length_right b
      && size_right b 0 && size_right b 1 && size_right b 2 && size_right b 3 && size_right b 4
      && map_right b 0 (pixels b) && map_right b 1 (pixels b) && map_right b 2 (pixels b) && map_right b 3 (pixels b) && map_right b 4 (pixels b) && grid_right b} =
  refused_def b; refused_maps_def b

module Count = struct
  open Bigint
  let (inside @ total) (r : {r : t | 0Z <= r}) (h : {h : t | r < h}) (d : {d : t | 0Z < d}) : {u : unit | 0Z <= r * d && r * d + d <= h * d} =
    let _ : {u : unit | 0Z <= (h - 1Z - r) * d} = () in ()
end
(* A place in a map is what it should be. *)
let (spot_is @ total) (w : {w : int | 1 <= w && w <= 16_777_216}) (h : {h : int | 1 <= h && h <= 16_777_216}) (r : {r : int | 0 <= r && r < h}) (c : {c : int | 0 <= c && c < w}) :
    {u : unit | let p = spot w r c in Bigint.of_int p = Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) (Bigint.of_int w)) (Bigint.of_int c) && 0 <= p && p < spot w h 0
      && Bigint.of_int (spot w h 0) = Bigint.( * ) (Bigint.of_int h) (Bigint.of_int w) && spot w h 0 <= 281_474_976_710_656} =
  let a = Bigint.of_int r in let b = Bigint.of_int h in let d = Bigint.of_int w in
  Count.inside a b d; Count.inside (Bigint.sub b 1Z) b d; Count.inside d 16_777_217Z b; Count.inside b 16_777_217Z 16_777_216Z;
  let _ : {u : unit | Bigint.( <= ) (Bigint.( * ) b d) 281_474_976_710_656Z} = () in
  spot_def w r c; spot_def w h 0; whole_def (Bigint.( + ) (Bigint.( * ) a d) (Bigint.of_int c)); whole_def (Bigint.( + ) (Bigint.( * ) b d) 0Z)

let (axes @ total) (b : accepted) : {u : unit | Axis.has_size (down_axis b) && Axis.has_size (across_axis b)} =
  accepted b; down_axis_def b; across_axis_def b; Axis.has_size_def (down_axis b); Axis.has_size_def (across_axis b)

let (side_above @ total) (a : Axis_spec.axis) (n : int) : {u : unit | Bigint.( <= ) 1Z (Axis_spec.side a n)} =
  Axis_spec.side_def a n; Axis_spec.at_least_one_def (Axis_spec.ceiling (Axis_spec.low a n) (Bigint.( * ) 25_000Z (Axis_spec.parts a)))
module Both = struct
  open Bigint
  let (small @ total) (h : {h : t | 1Z <= h}) (d : {d : t | 1Z <= d && h * d <= 16_777_216Z}) : {u : unit | h <= 16_777_216Z && d <= 16_777_216Z} =
    let _ : {u : unit | 0Z <= (h - 1Z) * (d - 1Z)} = () in ()
end
(* The new grid of an accepted file fits in the numbers of the machine. *)
let (new_sides @ total) (b : accepted) : {u : unit | Bigint.( <= ) 1Z (new_rows b) && Bigint.( <= ) (new_rows b) 16_777_216Z && Bigint.( <= ) 1Z (new_cols b) && Bigint.( <= ) (new_cols b) 16_777_216Z} =
  accepted b; grid_right_def b; new_rows_def b; new_cols_def b; side_above (down_axis b) (rows b); side_above (across_axis b) (cols b); Both.small (new_rows b) (new_cols b)

(* A file and its new grid. *)
type framed = {f : frame | refused f.b === None && grid_from f}
let (grid_is @ total) (f : framed) :
    {u : unit | 1 <= f.g.h && f.g.h <= 16_777_216 && 1 <= f.g.d && f.g.d <= 16_777_216 && 1 <= places f.g && places f.g <= 16_777_216
      && Bigint.of_int (places f.g) = Bigint.( * ) (Bigint.of_int f.g.h) (Bigint.of_int f.g.d)
      && Iarray.length f.g.from_rows = f.g.h && Iarray.length f.g.from_cols = f.g.d} =
  grid_from_def f; new_sides f.b; accepted f.b; grid_right_def f.b; places_def f.g; spot_is f.g.d f.g.h 0 0

(* The row and the column of a pixel. *)
let (place_is @ total) (f : framed) (p : {p : int | 0 <= p && p < places f.g}) : {u : unit | let r = row f.g.d p in let c = col f.g.d p in 0 <= r && r < f.g.h && 0 <= c && c < f.g.d
    && Bigint.of_int p = Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) (Bigint.of_int f.g.d)) (Bigint.of_int c)} =
  grid_is f; row_def f.g.d p; col_def f.g.d p;
  let r = row f.g.d p in if f.g.h <= r then begin Count.inside (Bigint.of_int f.g.h) (Bigint.( + ) (Bigint.of_int r) 1Z) (Bigint.of_int f.g.d) end else ()

(* {1 The maps on the new grid} *)

(* The place in the source of new row [r] and column [c], and -1 without one. *)
let[@def] is_origin (f : frame) (r : int) (c : int) (o : int) =
  let y = at f.g.from_rows r in let x = at f.g.from_cols c in if y = -1 || x = -1 then o = -1 else 0 <= o && o = spot (cols f.b) y x && o < pixels f.b

let (from_is @ total) (f : framed) (r : {r : int | 0 <= r && r < f.g.h}) (c : {c : int | 0 <= c && c < f.g.d}) :
    {u : unit | let y = at f.g.from_rows r in let x = at f.g.from_cols c in (y = -1 || (0 <= y && y < rows f.b)) && (x = -1 || (0 <= x && x < cols f.b))
      && Axis_spec.is_source (down_axis f.b) (rows f.b) r y && Axis_spec.is_source (across_axis f.b) (cols f.b) c x} =
  grid_is f; grid_from_def f;
  let s1 : Axis_spec.source = { a = down_axis f.b; n = rows f.b } in let s2 : Axis_spec.source = { a = across_axis f.b; n = cols f.b } in
  Fill.every_at (Axis_spec.is_from s1) f.g.from_rows r 0 f.g.h; Fill.every_at (Axis_spec.is_from s2) f.g.from_cols c 0 f.g.d;
  at_def f.g.from_rows r; at_def f.g.from_cols c; let y = at f.g.from_rows r in let x = at f.g.from_cols c in
  Axis_spec.is_from_def s1 r y; Axis_spec.is_from_def s2 c x; Axis_spec.is_source_def s1.a s1.n r y; Axis_spec.is_source_def s2.a s2.n c x

let[@inline] (origin_of @ total) (f : framed @ ghost) (g : {g : grid | g === f.g}) (w : {w : int | w = cols f.b}) (r : {r : int | 0 <= r && r < g.h}) (c : {c : int | 0 <= c && c < g.d}) :
    {o : int | is_origin f r c o && -1 <= o} =
  ghost_ (grid_is f; from_is f r c; accepted f.b; pixels_def f.b);
  let y = Iarray.Refined.get g.from_rows r in let x = Iarray.Refined.get g.from_cols c in
  ghost_ (at_def g.from_rows r; at_def g.from_cols c);
  if y = -1 || x = -1 then begin ghost_ (is_origin_def f r c (-1)); -1 end
  else begin
    ghost_ (spot_is w (rows f.b) y x; Product.fits_def y w; Count.inside (Bigint.of_int y) (Bigint.of_int (rows f.b)) (Bigint.of_int w));
    let o = Product.times y w + x in
    ghost_ (is_origin_def f r c o); o end

(* A string, the file that it is, and its job. *)
let[@inline] (taken_of @ total) (s : string) (n : {n : int | n = pixels (View.contents s)}) (f : {f : framed | f.b === View.contents s} @ ghost) (r : int @ ghost) (c : int @ ghost)
    (o : {o : int | is_origin f r c o}) (m : int) : {v : int | v = taken f m r c} =
  ghost_ (is_origin_def f r c o; taken_def f m r c);
  if o = -1 then (if m = 0 || m = 1 then 0 else -1) else cell_of s n m o

(* What is known of a pixel by the edges and the distances. *)
type states = #{ s1 : int; s2 : int; s3 : int; t1 : int; t2 : int; t3 : int }
let[@inline] (states_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (f : {f : framed | f.b === View.contents s} @ ghost) (r : int @ ghost) (c : int @ ghost)
    (o : {o : int | is_origin f r c o}) :
    {q : states | q.#s1 = taken f 2 r c && q.#s2 = taken f 3 r c && q.#s3 = taken f 4 r c && q.#t1 = state f 1 r c && q.#t2 = state f 2 r c && q.#t3 = state f 3 r c} =
  ghost_ (is_job_def (View.contents s) j; state_def f 1 r c; state_def f 2 r c; state_def f 3 r c);
  let s1 = taken_of s j.n f r c o 2 in let s2 = taken_of s j.n f r c o 3 in let s3 = taken_of s j.n f r c o 4 in
  ghost_ (counted_def j.regrown_ s1 s2 s3 1; counted_def j.regrown_ s1 s2 s3 2; counted_def j.regrown_ s1 s2 s3 3);
  if j.regrown_ = 1 then #{ s1; s2; s3; t1 = s1; t2 = s2; t3 = s3 }
  else begin let t2 = both s1 s2 in #{ s1; s2; s3; t1 = s1; t2; t3 = both t2 s3 } end

(* The state of one year. *)
type which = {y : int | 1 <= y && y <= 3}
let[@inline] (state_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (f : {f : framed | f.b === View.contents s} @ ghost) (r : int @ ghost) (c : int @ ghost)
    (o : {o : int | is_origin f r c o}) (y : which) : {v : int | v = state f y r c} =
  ghost_ (is_job_def (View.contents s) j; state_def f y r c);
  let s1 = taken_of s j.n f r c o 2 in
  if y = 1 then begin ghost_ (counted_def j.regrown_ s1 (taken f 3 r c) (taken f 4 r c) y); s1 end
  else begin
    let s2 = taken_of s j.n f r c o 3 in
    if y = 2 then begin ghost_ (counted_def j.regrown_ s1 s2 (taken f 4 r c) y); if j.regrown_ = 1 then s2 else both s1 s2 end
    else begin let s3 = taken_of s j.n f r c o 4 in ghost_ (counted_def j.regrown_ s1 s2 s3 y); if j.regrown_ = 1 then s3 else both (both s1 s2) s3 end end

(* {1 The edge pixels of a year} *)

let (marks_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (f : {f : framed | f.b === View.contents s} @ ghost) (g : {g : grid | g === f.g}) (y : which)
    (room : {r : int iarray | Iarray.length r = g.d}) (rows_room : {r : int iarray iarray | Iarray.length r = g.h}) : {l : Near_spec.layer | marks_right { f; y } l} =
  ghost_ (grid_is f; is_job_def (View.contents s) j);
  let x = ghost_ { f; y } in
  let l = Made.table is_mark_row x g.h (fun r ->
    let k = ghost_ { of_year = { f; y }; r } in
    let row = Made.table is_mark k g.d (fun c ->
      let o = origin_of f g j.cols_ r c in
      let e = is_edge j.border_ j.blank_ (taken_of s j.n f r c o 0) (state_of s j f r c o y) in
      ghost_ (edge_def f y r c; is_mark_def { of_year = { f; y }; r } c (if e then 1 else 0));
      if e then 1 else 0) room in
    ghost_ (is_mark_row_def { f; y } r row); row) rows_room in
  ghost_ (marks_right_def { f; y } l); l

(* {1 The distances of a year} *)

(* What the marks say of a pixel. *)
let (mark_is @ total) (f : framed) (y : int) (l : {l : Near_spec.layer | marks_right { f; y } l}) (r : {r : int | 0 <= r && r < f.g.h}) (c : {c : int | 0 <= c && c < f.g.d}) :
    {u : unit | Near_spec.yes l c r = edge f y r c} =
  marks_right_def { f; y } l; grid_is f; Fill.every_at (is_mark_row { f; y }) l r 0 f.g.h;
  let line = Iarray.Refined.get l r in let k = { of_year = { f; y }; r } in
  is_mark_row_def { f; y } r line; Fill.every_at (is_mark k) line c 0 f.g.d; is_mark_def k c (Iarray.Refined.get line c);
  Near_spec.yes_def l c r; Near_spec.cell_def l c r; Vox_iarray.at_get l r; Vox_iarray.at_get line c

(* A squared distance on the grid is not above this. *)
let (squares_small @ total) (l : Near_spec.layer) (x : Products.place) (y : Products.place) (h : Near_laws.natural) (w : {w : Near_laws.natural | Near_spec.smallest l x y h w <> Near_spec.nowhere}) :
    {u : unit | 0 <= Near_spec.smallest l x y h w && Near_spec.smallest l x y h w <= 562_949_953_421_312} =
  let p = Near_laws.nearest l x y h w in Products.exact (x - p.#column); Products.exact (y - p.#line)

let (distances_of @ total) (s : string) (j : {j : job | is_job (View.contents s) j}) (f : {f : framed | f.b === View.contents s} @ ghost) (g : {g : grid | g === f.g}) (y : which)
    (l : {l : Near_spec.layer | marks_right { f; y } l}) (room : {r : int iarray | Iarray.length r = g.d}) (rows_room : {r : int iarray iarray | Iarray.length r = g.h})
    (n : {n : int | n = places f.g}) (flat : {r : int iarray | Iarray.length r = n}) : {t : int iarray | distances_right { x = { f; y }; l } t} =
  ghost_ (grid_is f; marks_right_def { f; y } l);
  let near = Near_all.nearest_rows l g.h g.d room rows_room in
  let t = Made.table is_distance (ghost_ { x = { f; y }; l }) n (fun p ->
    ghost_ (place_is f p; is_job_def (View.contents s) j);
    let r = row g.d p in let c = col g.d p in
    ghost_ (mark_is f y l r c);
    let v =
      if Near_spec.yes l c r then 0
      else if state_of s j f r c (origin_of f g j.cols_ r c) y = -1 then -1
      else begin
        let m = Near.at_place Near.Each l g.h g.h g.d g.d near c r in
        if m = Near_spec.nowhere then -1 else begin ghost_ (squares_small l c r g.h g.d); Whole_root.of_square m end end in
    ghost_ (is_distance_def { x = { f; y }; l } p v; distance_right_def f l y r c v); v) flat in
  ghost_ (distances_right_def { x = { f; y }; l } t); t

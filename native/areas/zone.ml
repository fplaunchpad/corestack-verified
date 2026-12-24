(* Ground area of each class of land in a zone. Specification and its laws.

   A zone is a list of rows of pixels. All pixels of a row have the same
   ground area, in square centimetres. A pixel holds a code:
   1 to 13, a class of land; 14, inside the zone without data;
   15, outside the zone. Code 0 is not used. *)

type code = {g : int | 0 <= g && g <= 15}

type row = {r : code iarray | Iarray.length r <= 40_000}

type rows = {z : row iarray | Iarray.length z <= 40_000}

(* The ground area of one pixel, up to about 447 m wide. *)
type pixel_area = {a : int | 0 <= a && a <= 2_000_000_000}

type areas = pixel_area iarray

let[@def] pixel (row : row) (i : int) =
  if 0 <= i && i < Iarray.length row then
    let j : {i : int | 0 <= i && i < Iarray.length row} = i in
    let v : int = Iarray.Refined.get row j in
    v
  else 15

let[@def] area_at (a : areas) (r : int) =
  if 0 <= r && r < Iarray.length a then
    let j : {i : int | 0 <= i && i < Iarray.length a} = r in
    let v : int = Iarray.Refined.get a j in
    v
  else 0

(* {1 Specification} *)

(* The code of a pixel, from the value in the published raster: 1 to 13 for a
   class of land, and anything else for missing data. *)
let[@def] meaning (inside : bool) (value : int) =
  if inside then (if 1 <= value && value <= 13 then value else 14) else 15

(* The area of code [g] among the first [n] pixels of a row, for pixels of
   area [p]. *)
let[@def] rec part (row : row) (p : int) (g : int) (n : int) =
  if 0 < n then part row p g (n - 1) + (if pixel row (n - 1) = g then p else 0)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The area of code [g] in row [r]. *)
let[@def] in_row (z : rows) (a : areas) (g : int) (r : int) =
  if 0 <= r && r < Iarray.length z then
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    part v (area_at a r) g (Iarray.length v)
  else 0

(* The area of code [g] in the first [n] rows. *)
let[@def] rec area (z : rows) (a : areas) (g : int) (n : int) =
  if 0 < n then area z a g (n - 1) + in_row z a g (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Bounds} No total overflows: 40,000 rows of at most 8e13 stay below 2^62. *)

let rec (part_range @ total) (row : row) (p : pixel_area) (g : int)
    (n : {n : int | 0 <= n && n <= 40_000}) :
    {u : unit | 0 <= part row p g n && part row p g n <= n * 2_000_000_000} =
  part_def row p g n;
  if n = 0 then () else part_range row p g (n - 1)
[@@decreases let n : int = n in n]

let (area_at_range @ total) (a : areas) (r : int) :
    {u : unit | 0 <= area_at a r && area_at a r <= 2_000_000_000} =
  area_at_def a r;
  if 0 <= r && r < Iarray.length a then
    let j : {i : int | 0 <= i && i < Iarray.length a} = r in
    let v = Iarray.Refined.get a j in
    let _ : {w : int | 0 <= w && w <= 2_000_000_000} = v in
    ()
  else ()

let (in_row_range @ total) (z : rows) (a : areas) (g : int) (r : int) :
    {u : unit | 0 <= in_row z a g r && in_row z a g r <= 80_000_000_000_000} =
  in_row_def z a g r;
  if 0 <= r && r < Iarray.length z then begin
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    let n : {n : int | n = Iarray.length v && 0 <= n && n <= 40_000} = Iarray.length v in
    area_at_range a r;
    let p : {p : int | p = area_at a r && 0 <= p && p <= 2_000_000_000} = area_at a r in
    part_range v p g n
  end
  else ()

let rec (area_range @ total) (z : rows) (a : areas) (g : int)
    (n : {n : int | 0 <= n && n <= 40_000}) :
    {u : unit | 0 <= area z a g n && area z a g n <= n * 80_000_000_000_000} =
  area_def z a g n;
  if n = 0 then ()
  else begin
    area_range z a g (n - 1);
    in_row_range z a g (n - 1)
  end
[@@decreases let n : int = n in n]

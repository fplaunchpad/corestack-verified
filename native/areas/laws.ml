(* Nothing is lost or counted twice: the classes and the missing data add up to
   the zone.

   [below z a g n] is the area of all pixels with a code under [g]. It is 0 for
   [g = 0], grows by exactly the area of one code at a time, and is the area of
   the whole zone for [g = 15]. *)
open Zone

let[@def] rec part_below (row : row) (p : int) (g : int) (n : int) =
  if 0 < n then part_below row p g (n - 1) + (if pixel row (n - 1) < g then p else 0)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] row_below (z : rows) (a : areas) (g : int) (r : int) =
  if 0 <= r && r < Iarray.length z then
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    part_below v (area_at a r) g (Iarray.length v)
  else 0

let[@def] rec below (z : rows) (a : areas) (g : int) (n : int) =
  if 0 < n then below z a g (n - 1) + row_below z a g (n - 1) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let (pixel_range @ total) (row : row) (i : int) :
    {u : unit | 0 <= pixel row i && pixel row i <= 15} =
  pixel_def row i;
  if 0 <= i && i < Iarray.length row then
    let j : {i : int | 0 <= i && i < Iarray.length row} = i in
    let v = Iarray.Refined.get row j in
    let _ : {g : int | 0 <= g && g <= 15} = v in
    ()
  else ()

let (swap @ total) (a : int) (b : int) (c : int) (d : int) :
    {u : unit | (a + b) + (c + d) = (a + c) + (b + d)} = ()

type class_code = {g : int | 0 <= g && g <= 14}

let rec (part_step @ total) (row : row) (p : int) (g : class_code) (n : {n : int | 0 <= n}) :
    {u : unit | part_below row p (g + 1) n = part_below row p g n + part row p g n} =
  part_below_def row p (g + 1) n; part_below_def row p g n; part_def row p g n;
  if n = 0 then () else begin
    part_step row p g (n - 1);
    let x : {x : int | x = pixel row (n - 1)} = pixel row (n - 1) in
    let b : {b : int | b = (if x < g then p else 0)} = if x < g then p else 0 in
    let c : {c : int | c = (if x = g then p else 0)} = if x = g then p else 0 in
    swap (part_below row p g (n - 1)) (part row p g (n - 1)) b c
  end
[@@decreases let n : int = n in n]

let (row_step @ total) (z : rows) (a : areas) (g : class_code) (r : int) :
    {u : unit | row_below z a (g + 1) r = row_below z a g r + in_row z a g r} =
  row_below_def z a (g + 1) r; row_below_def z a g r; in_row_def z a g r;
  if 0 <= r && r < Iarray.length z then begin
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    let l : {l : int | l = Iarray.length v && 0 <= l} = Iarray.length v in
    part_step v (area_at a r) g l
  end else ()

(* The next class adds exactly its own area. *)
let rec (step @ total) (z : rows) (a : areas) (g : class_code) (n : {n : int | 0 <= n}) :
    {u : unit | below z a (g + 1) n = below z a g n + area z a g n} =
  below_def z a (g + 1) n; below_def z a g n; area_def z a g n;
  if n = 0 then () else begin
    step z a g (n - 1);
    row_step z a g (n - 1);
    swap (below z a g (n - 1)) (area z a g (n - 1))
      (row_below z a g (n - 1)) (in_row z a g (n - 1))
  end
[@@decreases let n : int = n in n]

let rec (part_none @ total) (row : row) (p : int) (n : {n : int | 0 <= n}) :
    {u : unit | part_below row p 0 n = 0} =
  part_below_def row p 0 n;
  if n = 0 then () else begin
    part_none row p (n - 1);
    pixel_range row (n - 1)
  end
[@@decreases let n : int = n in n]

let (row_none @ total) (z : rows) (a : areas) (r : int) :
    {u : unit | row_below z a 0 r = 0} =
  row_below_def z a 0 r;
  if 0 <= r && r < Iarray.length z then begin
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    let l : {l : int | l = Iarray.length v && 0 <= l} = Iarray.length v in
    part_none v (area_at a r) l
  end else ()

(* No class, no area. *)
let rec (none @ total) (z : rows) (a : areas) (n : {n : int | 0 <= n}) :
    {u : unit | below z a 0 n = 0} =
  below_def z a 0 n;
  if n = 0 then () else begin
    none z a (n - 1);
    row_none z a (n - 1)
  end
[@@decreases let n : int = n in n]

(* The area of codes [0] to [g - 1], added up one code at a time. *)
let[@def] rec sum (z : rows) (a : areas) (n : int) (g : int) =
  if 0 < g then sum z a n (g - 1) + area z a (g - 1) n else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

(* The areas of the 13 classes and of the missing data add up to the area of all
   pixels inside the zone. *)
let rec (sum_below @ total) (z : rows) (a : areas) (n : {n : int | 0 <= n})
    (g : {g : int | 0 <= g && g <= 15}) :
    {u : unit | sum z a n g = below z a g n} =
  sum_def z a n g;
  if g = 0 then none z a n else begin
    sum_below z a n (g - 1);
    let h : {h : int | h = g - 1 && 0 <= h && h <= 14} = g - 1 in
    step z a h n
  end
[@@decreases let g : int = g in g]

let (conserved @ total) (z : rows) (a : areas) :
    {u : unit | sum z a (Iarray.length z) 15 = below z a 15 (Iarray.length z)} =
  let n : {n : int | n = Iarray.length z && 0 <= n} = Iarray.length z in
  sum_below z a n 15

(* The area of the whole zone does not overflow either. *)
let rec (part_below_range @ total) (row : row) (p : pixel_area) (g : int)
    (n : {n : int | 0 <= n && n <= 40_000}) :
    {u : unit | 0 <= part_below row p g n && part_below row p g n <= n * 2_000_000_000} =
  part_below_def row p g n;
  if n = 0 then () else part_below_range row p g (n - 1)
[@@decreases let n : int = n in n]

let (row_below_range @ total) (z : rows) (a : areas) (g : int) (r : int) :
    {u : unit | 0 <= row_below z a g r && row_below z a g r <= 80_000_000_000_000} =
  row_below_def z a g r;
  if 0 <= r && r < Iarray.length z then begin
    let j : {i : int | 0 <= i && i < Iarray.length z} = r in
    let v : row = Iarray.Refined.get z j in
    let n : {n : int | n = Iarray.length v && 0 <= n && n <= 40_000} = Iarray.length v in
    area_at_range a r;
    let p : {p : int | p = area_at a r && 0 <= p && p <= 2_000_000_000} = area_at a r in
    part_below_range v p g n
  end
  else ()

let rec (below_range @ total) (z : rows) (a : areas) (g : int)
    (n : {n : int | 0 <= n && n <= 40_000}) :
    {u : unit | 0 <= below z a g n && below z a g n <= n * 80_000_000_000_000} =
  below_def z a g n;
  if n = 0 then ()
  else begin
    below_range z a g (n - 1);
    row_below_range z a g (n - 1)
  end
[@@decreases let n : int = n in n]

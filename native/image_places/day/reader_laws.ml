(* Laws for a reader, about the definition itself and for lists of any length: what one more image adds, which stored numbers matter, what a cell at the coast has, which zone is
   taken, when there is a figure, and how large it can be. *)
open Bigint
open Asked_spec
open Forest_spec
open Pet_asked
open Day_asked
open Place_spec
open Day_spec

(* {1 The stored numbers} *)

let[@def] rec before (l : t option list) (v : t option) (r : t option list) : t option list = match l with [] -> v :: r | w :: l -> w :: before l v r
let rec (number_behind @ total) (l : t option list) (v : t option) (r : t option list) : {u : unit | number_in (before l v r) (many_values l) === v && 0Z <= many_values l} =
  before_def l v r; many_values_def l; number_in_def (before l v r) (many_values l); match l with [] -> () | _ :: l -> number_behind l v r; Pet_format.values_up l
(* The number of a cell stands behind those of all rows above it and those to its west in its row. *)
let (stored_is @ total) (b : block) (column : t) (row : t) (l : {l : t option list | b.first_column <= column && column < b.first_column + b.width && b.first_row <= row && row < b.first_row + b.height
    && many_values l = (row - b.first_row) * b.width + (column - b.first_column)}) (v : t option) (r : t option list) : {u : unit | stored_at b (before l v r) column row === v} =
  number_behind l v r; stored_at_def b (before l v r) column row; has_cell_def b column row

(* {1 One more image} *)

(* [i] at place [n] of the list, or behind all of it. *)
let[@def] rec put_sheet (n : t) (i : sheets) (l : sheets list) : sheets list = match l with [] -> [ i ] | j :: r -> if n <= 0Z then i :: l else j :: put_sheet (n - 1Z) i r
(* Two sums of numbers as one. *)
let[@def] both_sums (y : sum) (z : sum) : sum = { over = { top = y.over.top * z.over.low + z.over.top * y.over.low; low = y.over.low * z.over.low }; images = y.images + z.images }
let[@def] sum_in (c : day) (k : t) (column : t) (row : t) (l : sheets list) : sum = sum_over c k column row l (no_sum ())
let[@def] near_sum (c : day) (k : t) (column : t) (row : t) (i : sheets) (y : sum) : sum = if is_near c.time i.at then with_mean y (number_held c (list_at k i.stored) column row) else y
let (join_tops @ total) (a : t) (d : t) (b : t) (e : t) (g : t) (f : t) : {u : unit | (a * e + b * d) * f + g * (d * e) = a * (e * f) + (b * f + g * e) * d && d * e * f = d * (e * f)} = ()
let (swap_two @ total) (a : t) (b : t) : {u : unit | a * b = b * a} = ()
let (sum_told @ total) (y : sum) (z : sum) : {u : unit | let s = both_sums y z in s.over.top = y.over.top * z.over.low + z.over.top * y.over.low && s.over.low = y.over.low * z.over.low && s.images = y.images + z.images} = both_sums_def y z
let (same_sum @ total) (y : sum) (z : {z : sum | y.over.top = z.over.top && y.over.low = z.over.low && y.images = z.images}) : {u : unit | y === z} = ()
(* It does not matter which two are taken first. *)
let (sums_join @ total) (x : sum) (y : sum) (z : sum) : {u : unit | both_sums (both_sums x y) z === both_sums x (both_sums y z)} =
  let v = both_sums x y in let w = both_sums y z in let p = both_sums v z in let q = both_sums x w in
  let a = x.over.top in let d = x.over.low in let b = y.over.top in let e = y.over.low in let g = z.over.top in let f = z.over.low in
  let vt : {t : t | t = v.over.top && t = a * e + b * d} = sum_told x y; v.over.top in let vl : {t : t | t = v.over.low && t = d * e} = sum_told x y; v.over.low in
  let wt : {t : t | t = w.over.top && t = b * f + g * e} = sum_told y z; w.over.top in let wl : {t : t | t = w.over.low && t = e * f} = sum_told y z; w.over.low in
  let pt : {t : t | t = p.over.top && t = vt * f + g * vl} = sum_told v z; p.over.top in let pl : {t : t | t = p.over.low && t = vl * f} = sum_told v z; p.over.low in
  let qt : {t : t | t = q.over.top && t = a * wl + wt * d} = sum_told x w; q.over.top in let ql : {t : t | t = q.over.low && t = d * wl} = sum_told x w; q.over.low in
  let _ : {u : unit | pt = qt && pl = ql} = join_tops a d b e g f in
  let _ : {u : unit | p.images = q.images} = sum_told x y; sum_told y z; sum_told v z; sum_told x w in same_sum p q
let (sums_swap @ total) (x : sum) (y : sum) : {u : unit | both_sums x y === both_sums y x} = both_sums_def x y; both_sums_def y x; swap_two x.over.low y.over.low
let (sum_none @ total) (y : sum) : {u : unit | both_sums (no_sum ()) y === y && both_sums y (no_sum ()) === y} = no_sum_def (); both_sums_def (no_sum ()) y; both_sums_def y (no_sum ())
let (near_adds @ total) (c : day) (k : t) (column : t) (row : t) (i : sheets) (y : sum) : {u : unit | near_sum c k column row i y === both_sums y (near_sum c k column row i (no_sum ()))} =
  near_sum_def c k column row i y; near_sum_def c k column row i (no_sum ()); let h = number_held c (list_at k i.stored) column row in with_mean_def y h; with_mean_def (no_sum ()) h; no_sum_def (); sum_none y; both_sums_def y (with_mean (no_sum ()) h)
let rec (sum_onto @ total) (c : day) (k : t) (column : t) (row : t) (l : sheets list) (y : sum) : {u : unit | sum_over c k column row l y === both_sums y (sum_in c k column row l)} =
  let o = no_sum () in sum_in_def c k column row l; sum_over_def c k column row l y; sum_over_def c k column row l o; sum_none y;
  match l with
  | [] -> ()
  | i :: r ->
    near_sum_def c k column row i y; near_sum_def c k column row i o; near_adds c k column row i y; let a = near_sum c k column row i o in let s = sum_in c k column row r in sum_onto c k column row r (near_sum c k column row i y); sum_onto c k column row r a;
    sums_join y a s
(* An image put in at any place adds to the sum of a cell what it adds alone, and one of another day adds nothing. *)
let rec (image_adds @ total) (c : day) (k : t) (column : t) (row : t) (n : t) (i : sheets) (l : sheets list) :
    {u : unit | sum_in c k column row (put_sheet n i l) === both_sums (sum_in c k column row l) (sum_in c k column row [ i ]) && has_image c.time (put_sheet n i l) === (has_image c.time l || is_near c.time i.at)} =
  let o = no_sum () in let m = put_sheet n i l in put_sheet_def n i l; sum_in_def c k column row m; sum_over_def c k column row m o; sum_in_def c k column row [ i ]; sum_over_def c k column row [ i ] o; has_image_def c.time m; has_image_def c.time l; has_image_def c.time [];
  let one = near_sum c k column row i o in near_sum_def c k column row i o; sum_over_def c k column row [] one; sum_in_def c k column row l; sum_over_def c k column row l o; sum_none one;
  match l with
  | [] -> ()
  | j :: r ->
    let a = near_sum c k column row j o in near_sum_def c k column row j o;
    if n <= 0Z then begin sum_onto c k column row l one; sums_swap one (sum_in c k column row l) end
    else begin image_adds c k column row (n - 1Z) i r; sum_onto c k column row (put_sheet (n - 1Z) i r) a; sum_onto c k column row r a; sums_join a (sum_in c k column row r) one end
let (other_day @ total) (c : day) (k : t) (column : t) (row : t) (i : {i : sheets | not (is_near c.time i.at)}) : {u : unit | sum_in c k column row [ i ] === no_sum ()} =
  let o = no_sum () in sum_in_def c k column row [ i ]; sum_over_def c k column row [ i ] o; sum_over_def c k column row [] o

(* {1 A cell of a whole degree} *)

(* A number that is there is from [low] to [high]. *)
let[@def] is_within (low : t) (high : t) (v : t option) : bool = match v with None -> true | Some v -> low <= v && v <= high
let[@def] group_within (low : t) (high : t) (b : block) (l : t option list) (column : t) (row : t) : bool =
  is_within low high (stored_at b l column row) && is_within low high (stored_at b l (column + 1Z) row) && is_within low high (stored_at b l column (row + 1Z)) && is_within low high (stored_at b l (column + 1Z) (row + 1Z))
let[@def] is_between (low : t) (high : t) (h : held) : bool = 0Z <= h.count && low * h.count <= h.total && h.total <= high * h.count
let (number_between @ total) (low : t) (high : t) (h : {h : held | is_between low high h}) (v : {v : t option | is_within low high v}) : {u : unit | let g = with_number h v in is_between low high g && h.count <= g.count && g.count <= h.count + 1Z} =
  is_between_def low high h; is_between_def low high (with_number h v); is_within_def low high v; with_number_def h v; let n = h.count in let _ : {u : unit | low * (n + 1Z) = low * n + low && high * (n + 1Z) = high * n + high} = () in ()
let (group_between @ total) (low : t) (high : t) (b : block) (l : t option list) (column : t) (row : {r : t | group_within low high b l column r}) : {u : unit | is_between low high (group_of b l column row) && (group_of b l column row).count <= 4Z} =
  group_within_def low high b l column row; group_of_def b l column row; none_held_def (); let h = none_held () in is_between_def low high h; let p = stored_at b l column row in let q = stored_at b l (column + 1Z) row in let r = stored_at b l column (row + 1Z) in
  number_between low high h p; let h = with_number h p in number_between low high h q; let h = with_number h q in number_between low high h r; let h = with_number h r in number_between low high h (stored_at b l (column + 1Z) (row + 1Z))
let (scaled_between @ total) (low : t) (high : t) (m : {m : t | 0Z <= m}) (n : t) (s : {s : t | low * n <= s && s <= high * n}) : {u : unit | low * (m * n) <= m * s && m * s <= high * (m * n)} =
  let _ : {u : unit | 0Z <= m * (s - low * n) && 0Z <= m * (high * n - s)} = () in let _ : {u : unit | low * (m * n) = m * (low * n) && high * (m * n) = m * (high * n)} = () in ()
let (added_between @ total) (low : t) (high : t) (code : bool) (y : {y : held | is_between low high y}) (g : {g : held | is_between low high g && g.count <= 4Z}) : {u : unit | is_between low high (with_group code y g)} =
  is_between_def low high y; is_between_def low high g; let z = with_group code y g in is_between_def low high z; with_group_def code y g; let n = g.count in weight_of_def code n; twelfths_def n;
  if n = 0Z then () else begin
    let m = weight_of code n * twelfths n in let _ : {u : unit | 0Z <= m && m * n = 12Z * weight_of code n} = if n = 1Z then () else if n = 2Z then () else if n = 3Z then () else () in
    scaled_between low high m n g.total; let w = ghost_ (weight_of code n) in let _ : {u : unit | w * (twelfths n * g.total) = m * g.total} = () in
    let _ : {u : unit | low * (y.count + 12Z * w) = low * y.count + low * (12Z * w) && high * (y.count + 12Z * w) = high * y.count + high * (12Z * w)} = () in () end
(* The number of a cell is from the least to the largest of the numbers that it stands on. So a cell with one number alone has this number. *)
let[@def] degree_within (low : t) (high : t) (b : block) (l : t option list) (column : t) (row : t) : bool =
  let c = 4Z * column in let r = 4Z * row in group_within low high b l c r && group_within low high b l (c + 2Z) r && group_within low high b l c (r + 2Z) && group_within low high b l (c + 2Z) (r + 2Z)
let (cell_between @ total) (low : t) (high : t) (code : bool) (b : block) (l : t option list) (column : t) (row : {r : t | degree_within low high b l column r}) : {u : unit | is_between low high (degree_held code b l column row)} =
  degree_within_def low high b l column row; degree_held_def code b l column row; none_held_def (); let h = none_held () in is_between_def low high h; let c = 4Z * column in let r = 4Z * row in
  group_between low high b l c r; group_between low high b l (c + 2Z) r; group_between low high b l c (r + 2Z); group_between low high b l (c + 2Z) (r + 2Z);
  added_between low high code h (group_of b l c r); let h = with_group code h (group_of b l c r) in added_between low high code h (group_of b l (c + 2Z) r); let h = with_group code h (group_of b l (c + 2Z) r) in
  added_between low high code h (group_of b l c (r + 2Z)); let h = with_group code h (group_of b l c (r + 2Z)) in added_between low high code h (group_of b l (c + 2Z) (r + 2Z))
(* When all 16 are there it is their mean, with both ways of [parts]. *)
let[@def] group_total (b : block) (l : t option list) (column : t) (row : t) : t option =
  match stored_at b l column row, stored_at b l (column + 1Z) row, stored_at b l column (row + 1Z), stored_at b l (column + 1Z) (row + 1Z) with Some p, Some q, Some r, Some s -> Some (p + q + r + s) | _ -> None
let (group_full @ total) (b : block) (l : t option list) (column : t) (row : {r : t | not (group_total b l column r === None)}) : {u : unit | let g = group_of b l column row in g.count = 4Z && group_total b l column row === Some g.total} =
  group_total_def b l column row; group_of_def b l column row; none_held_def (); let h = none_held () in with_number_def h (stored_at b l column row); let h = with_number h (stored_at b l column row) in with_number_def h (stored_at b l (column + 1Z) row);
  let h = with_number h (stored_at b l (column + 1Z) row) in with_number_def h (stored_at b l column (row + 1Z)); let h = with_number h (stored_at b l column (row + 1Z)) in with_number_def h (stored_at b l (column + 1Z) (row + 1Z))
let[@def] degree_total (b : block) (l : t option list) (column : t) (row : t) : t option =
  let c = 4Z * column in let r = 4Z * row in
  match group_total b l c r, group_total b l (c + 2Z) r, group_total b l c (r + 2Z), group_total b l (c + 2Z) (r + 2Z) with Some p, Some q, Some r, Some s -> Some (p + q + r + s) | _ -> None
let (cell_full @ total) (code : bool) (b : block) (l : t option list) (column : t) (row : t) : {u : unit | match degree_total b l column row with Some v -> let h = degree_held code b l column row in 0Z < h.count && 16Z * h.total = v * h.count | None -> true} =
  degree_total_def b l column row; degree_held_def code b l column row; none_held_def (); weight_of_def code 4Z; twelfths_def 4Z; let c = 4Z * column in let r = 4Z * row in
  match degree_total b l column row with
  | None -> ()
  | Some _ ->
    group_full b l c r; group_full b l (c + 2Z) r; group_full b l c (r + 2Z); group_full b l (c + 2Z) (r + 2Z); let h = none_held () in with_group_def code h (group_of b l c r); let h = with_group code h (group_of b l c r) in
    with_group_def code h (group_of b l (c + 2Z) r); let h = with_group code h (group_of b l (c + 2Z) r) in with_group_def code h (group_of b l c (r + 2Z)); let h = with_group code h (group_of b l c (r + 2Z)) in with_group_def code h (group_of b l (c + 2Z) (r + 2Z))

(* {1 The zone} *)

let[@def] rec in_front (l : zone list) (r : zone list) : zone list = match l with [] -> r | z :: l -> z :: in_front l r
let[@def] rec none_touches (area : shape) (l : zone list) : bool = match l with [] -> true | z :: r -> not (Shape_spec.touch (outline_of area) (outline_of z.outline)) && none_touches area r
let[@def] taken (area : shape) (l : zone list) : t option = zone_touched (outline_of area) l
let rec (front_passed @ total) (area : shape) (l : {l : zone list | none_touches area l}) (r : zone list) : {u : unit | taken area (in_front l r) === taken area r} =
  none_touches_def area l; in_front_def l r; taken_def area (in_front l r); zone_touched_def (outline_of area) (in_front l r); taken_def area r; match l with [] -> () | _ :: m -> front_passed area m r; taken_def area (in_front m r)
(* The first zone that the area touches is taken, whatever stands behind it. *)
let (first_taken @ total) (area : shape) (l : {l : zone list | none_touches area l}) (z : {z : zone | Shape_spec.touch (outline_of area) (outline_of z.outline)}) (r : zone list) : {u : unit | taken area (in_front l (z :: r)) === Some z.number} =
  front_passed area l (z :: r); taken_def area (z :: r); zone_touched_def (outline_of area) (z :: r)
let rec (none_taken @ total) (area : shape) (l : zone list) : {u : unit | (taken area l === None) === none_touches area l} =
  taken_def area l; none_touches_def area l; zone_touched_def (outline_of area) l; match l with [] -> () | _ :: r -> none_taken area r; taken_def area r
(* Two neighbours in the list can change places when the area does not touch both. *)
let rec (neighbours_swapped @ total) (area : shape) (l : zone list) (y : zone) (z : {z : zone | not (Shape_spec.touch (outline_of area) (outline_of y.outline) && Shape_spec.touch (outline_of area) (outline_of z.outline))}) (r : zone list) :
    {u : unit | taken area (in_front l (y :: z :: r)) === taken area (in_front l (z :: y :: r))} =
  let o = outline_of area in let a = y :: z :: r in let b = z :: y :: r in in_front_def l a; in_front_def l b; taken_def area (in_front l a); taken_def area (in_front l b); zone_touched_def o (in_front l a); zone_touched_def o (in_front l b);
  match l with
  | [] -> zone_touched_def o a; zone_touched_def o b; zone_touched_def o (z :: r); zone_touched_def o (y :: r)
  | _ :: m -> neighbours_swapped area m y z r; taken_def area (in_front m a); taken_def area (in_front m b)
(* An area in one rectangle does not touch a zone in another one when one of the two is wholly to the west or to the south of the other. *)
let (far_apart @ total) (area : shape) (z : zone) (a : {a : Shape_laws.box | Shape_laws.parts_in a (outline_of area)})
    (b : {b : Shape_laws.box | Shape_laws.parts_in b (outline_of z.outline) && Shape_laws.far a b}) :
    {u : unit | not (Shape_spec.touch (outline_of area) (outline_of z.outline))} = Shape_laws.far_touch a b (outline_of area) (outline_of z.outline)

(* {1 Which stored numbers matter} *)

let[@def] alike (v : t option) (w : t option) : bool = match v, w with None, None -> true | Some v, Some w -> v = w | _ -> false
let[@def] group_alike (b : block) (l : t option list) (m : t option list) (column : t) (row : t) : bool =
  alike (stored_at b l column row) (stored_at b m column row) && alike (stored_at b l (column + 1Z) row) (stored_at b m (column + 1Z) row)
  && alike (stored_at b l column (row + 1Z)) (stored_at b m column (row + 1Z)) && alike (stored_at b l (column + 1Z) (row + 1Z)) (stored_at b m (column + 1Z) (row + 1Z))
(* Two lists have the same numbers in a cell: with [degree] in the 16 that it stands on. *)
let[@def] cell_alike (c : day) (l : t option list) (m : t option list) (column : t) (row : t) : bool =
  if c.degree then begin
    let x = 4Z * column in let y = 4Z * row in
    group_alike c.block l m x y && group_alike c.block l m (x + 2Z) y && group_alike c.block l m x (y + 2Z) && group_alike c.block l m (x + 2Z) (y + 2Z) end
  else alike (stored_at c.block l column row) (stored_at c.block m column row)
(* The right cells count when the pixel is to the right of the left centres, and the lower ones when it is below the upper centres. *)
let[@def] counts (s : spread) (right : bool) (down : bool) : bool = (not right || s.right <> 0Z) && (not down || s.down <> 0Z)
let[@def] column_at (s : spread) (right : bool) : t = if right then s.left + 1Z else s.left
let[@def] row_at (s : spread) (down : bool) : t = if down then s.upper + 1Z else s.upper
let[@def] corner_alike (c : day) (s : spread) (l : t option list) (m : t option list) (right : bool) (down : bool) : bool = not (counts s right down) || cell_alike c l m (column_at s right) (row_at s down)
let[@def] list_alike (c : day) (s : spread) (l : t option list) (m : t option list) : bool =
  corner_alike c s l m false false && corner_alike c s l m true false && corner_alike c s l m false true && corner_alike c s l m true true
let[@def] rec lists_alike (c : day) (s : spread) (p : t option list list) (q : t option list list) : bool = match p, q with [], [] -> true | l :: p, m :: q -> list_alike c s l m && lists_alike c s p q | _ -> false
(* The same times, and in the images of the day the same numbers in the cells that count. *)
let[@def] rec weather_alike (c : day) (s : spread) (l : sheets list) (m : sheets list) : bool =
  match l, m with [], [] -> true | i :: l, j :: m -> i.at = j.at && (not (is_near c.time i.at) || lists_alike c s i.stored j.stored) && weather_alike c s l m | _ -> false

let (alike_is @ total) (v : t option) (w : t option) : {u : unit | alike v w === (v === w)} = alike_def v w; match v, w with Some _, Some _ -> () | _ -> ()
let (group_same @ total) (b : block) (l : t option list) (m : t option list) (column : t) (row : {r : t | group_alike b l m column r}) : {u : unit | group_of b l column row === group_of b m column row} =
  group_alike_def b l m column row; group_of_def b l column row; group_of_def b m column row; let one (x : t) (y : t) : {u : unit | alike (stored_at b l x y) (stored_at b m x y) === (stored_at b l x y === stored_at b m x y)} = alike_is (stored_at b l x y) (stored_at b m x y) in
  one column row; one (column + 1Z) row; one column (row + 1Z); one (column + 1Z) (row + 1Z)
let (cell_same @ total) (c : day) (l : t option list) (m : t option list) (column : t) (row : {r : t | cell_alike c l m column r}) : {u : unit | number_held c l column row === number_held c m column row} =
  cell_alike_def c l m column row; number_held_def c l column row; number_held_def c m column row; let b = c.block in
  if c.degree then begin
    let x = 4Z * column in let y = 4Z * row in degree_held_def c.code b l column row; degree_held_def c.code b m column row; group_same b l m x y; group_same b l m (x + 2Z) y; group_same b l m x (y + 2Z); group_same b l m (x + 2Z) (y + 2Z) end
  else alike_is (stored_at b l column row) (stored_at b m column row)
let (corner_same @ total) (c : day) (s : spread) (l : t option list) (m : {m : t option list | list_alike c s l m}) (right : bool) (down : {d : bool | counts s right d}) :
    {u : unit | number_held c l (column_at s right) (row_at s down) === number_held c m (column_at s right) (row_at s down)} = list_alike_def c s l m; corner_alike_def c s l m right down; cell_same c l m (column_at s right) (row_at s down)
let (nothing_alike @ total) (c : day) (l : t option list) (column : t) (row : t) : {u : unit | cell_alike c l l column row} =
  cell_alike_def c l l column row; let b = c.block in let one (x : t) (y : t) : {u : unit | group_alike b l l x y} =
    group_alike_def b l l x y; alike_is (stored_at b l x y) (stored_at b l x y); alike_is (stored_at b l (x + 1Z) y) (stored_at b l (x + 1Z) y); alike_is (stored_at b l x (y + 1Z)) (stored_at b l x (y + 1Z)); alike_is (stored_at b l (x + 1Z) (y + 1Z)) (stored_at b l (x + 1Z) (y + 1Z)) in
  let x = 4Z * column in let y = 4Z * row in one x y; one (x + 2Z) y; one x (y + 2Z); one (x + 2Z) (y + 2Z); alike_is (stored_at b l column row) (stored_at b l column row)
let rec (list_same @ total) (c : day) (s : spread) (p : t option list list) (q : {q : t option list list | lists_alike c s p q}) (k : t) : {u : unit | list_alike c s (list_at k p) (list_at k q)} =
  lists_alike_def c s p q; list_at_def k p; list_at_def k q;
  match p, q with
  | [], [] ->
    list_alike_def c s [] []; corner_alike_def c s [] [] false false; corner_alike_def c s [] [] true false; corner_alike_def c s [] [] false true; corner_alike_def c s [] [] true true;
    nothing_alike c [] (column_at s false) (row_at s false); nothing_alike c [] (column_at s true) (row_at s false); nothing_alike c [] (column_at s false) (row_at s true); nothing_alike c [] (column_at s true) (row_at s true)
  | _ :: p, _ :: q -> if k <= 0Z then () else list_same c s p q (k - 1Z)
  | _ -> ()
let[@def] with_weather (c : day) (m : sheets list) : day = { c with weather = m }
let rec (over_same @ total) (c : day) (w : sheets list) (s : spread) (k : t) (right : bool) (down : {d : bool | counts s right d}) (l : sheets list) (m : {m : sheets list | weather_alike c s l m}) (y : sum) :
    {u : unit | let d = with_weather c w in sum_over c k (column_at s right) (row_at s down) l y === sum_over d k (column_at s right) (row_at s down) m y && has_image c.time l === has_image c.time m} =
  let d = with_weather c w in with_weather_def c w; let column = column_at s right in let row = row_at s down in weather_alike_def c s l m; sum_over_def c k column row l y; sum_over_def d k column row m y; has_image_def c.time l; has_image_def c.time m;
  match l, m with
  | i :: l, j :: m ->
    (if is_near c.time i.at then begin
      list_same c s i.stored j.stored k; corner_same c s (list_at k i.stored) (list_at k j.stored) right down; number_held_def c (list_at k j.stored) column row; number_held_def d (list_at k j.stored) column row end else ());
    over_same c w s k right down l m (if is_near c.time i.at then with_mean y (number_held c (list_at k i.stored) column row) else y)
  | _ -> ()
let (mean_same @ total) (c : day) (s : spread) (m : {m : sheets list | weather_alike c s c.weather m}) (k : t) (right : bool) (down : {d : bool | counts s right d}) :
    {u : unit | mean_held c k (column_at s right) (row_at s down) === mean_held (with_weather c m) k (column_at s right) (row_at s down)} =
  let d = with_weather c m in with_weather_def c m; mean_held_def c k (column_at s right) (row_at s down); mean_held_def d k (column_at s right) (row_at s down); over_same c m s k right down c.weather m (no_sum ())
(* Cells whose weight is 0 have no part in the line. *)
let (line_same @ total) (leave : bool) (w : weights) (g : held_four) (h : {h : held_four | (w.w1 = 0Z || g.h1 === h.h1) && (w.w2 = 0Z || g.h2 === h.h2) && (w.w3 = 0Z || g.h3 === h.h3) && (w.w4 = 0Z || g.h4 === h.h4)}) :
    {u : unit | between_four leave w g === between_four leave w h} =
  between_four_def leave w g; between_four_def leave w h; let y = { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false } in with_cell_def y w.w1 g.h1; with_cell_def y w.w1 h.h1; let y = with_cell y w.w1 g.h1 in
  with_cell_def y w.w2 g.h2; with_cell_def y w.w2 h.h2; let y = with_cell y w.w2 g.h2 in with_cell_def y w.w3 g.h3; with_cell_def y w.w3 h.h3; let y = with_cell y w.w3 g.h3 in with_cell_def y w.w4 g.h4; with_cell_def y w.w4 h.h4
let[@def] weights_in (c : day) (s : spread) : weights = weights_of (arguments c s).place (pixel_of c s).x (pixel_of c s).y
let (weights_are @ total) (c : day) (s : spread) :
    {u : unit | let w = weights_in c s in w.w1 = (s.whole - s.right) * s.down && w.w2 = s.right * s.down && w.w3 = (s.whole - s.right) * (s.whole - s.down) && w.w4 = s.right * (s.whole - s.down)} =
  weights_in_def c s; arguments_def c s; pixel_of_def c s; weights_of_def (arguments c s).place (pixel_of c s).x (pixel_of c s).y
let rec (quantities_same @ total) (c : day) (s : spread) (m : {m : sheets list | weather_alike c s c.weather m}) (k : t) :
    {u : unit | quantities_at c.leave (weights_in c s) (quantities_from c s k) === quantities_at c.leave (weights_in c s) (quantities_from (with_weather c m) s k)} =
  let d = with_weather c m in let w = weights_in c s in quantities_from_def c s k; quantities_from_def d s k; quantities_at_def c.leave w (quantities_from c s k); quantities_at_def c.leave w (quantities_from d s k);
  if 17Z <= k then () else begin
    four_held_def c s k; four_held_def d s k; weights_are c s; let at (right : bool) (down : bool) : {u : unit | counts s right down === ((not right || s.right <> 0Z) && (not down || s.down <> 0Z)) && column_at s right = (if right then s.left + 1Z else s.left)
        && row_at s down = (if down then s.upper + 1Z else s.upper)} = counts_def s right down; column_at_def s right; row_at_def s down in
    at false false; at true false; at false true; at true true; mean_same c s m k false false; (if s.right <> 0Z then mean_same c s m k true false else ()); (if s.down <> 0Z then mean_same c s m k false true else ());
    (if s.right <> 0Z && s.down <> 0Z then mean_same c s m k true true else ()); line_same c.leave w (four_held c s k) (four_held d s k); quantities_same c s m (k + 1Z) end
[@@decreases if 17Z <= k then 0Z else 17Z - k]
(* So other numbers in cells that do not count, and in images of another day, change nothing. *)
let (cells_matter @ total) (c : day) (m : {m : sheets list | weather_alike c (spread_at c) c.weather m}) (zone : t option) : {u : unit | told_with (with_weather c m) zone === told_with c zone} =
  let d = with_weather c m in let s = spread_at c in with_weather_def c m; told_with_def c zone; told_with_def d zone; told_for_def c zone; told_for_def d zone; forests_said_def c; forests_said_def d; spread_at_def c; spread_at_def d; cells_in_degree_def c; cells_in_degree_def d;
  quantities_same c s m 0Z; weights_in_def c s; arguments_def c s; arguments_def d s; pixel_of_def c s; pixel_of_def d s; counts_def s false false; over_same c m s 0Z false false c.weather m (no_sum ());
  match zone with
  | None -> ()
  | Some z ->
    (match trees_for z (forests_said c) with
      | None -> ()
      | Some trees -> pixel_told_def (arguments c s) (quantities_from c s 0Z) (has_image c.time c.weather) trees (pixel_of c s); pixel_told_def (arguments d s) (quantities_from d s 0Z) (has_image d.time d.weather) trees (pixel_of d s))

(* {1 When there is a figure} *)

let[@def] is_known (v : t option) : bool = match v with None -> false | Some _ -> true
let[@def] group_knows (b : block) (l : t option list) (column : t) (row : t) : bool =
  is_known (stored_at b l column row) || is_known (stored_at b l (column + 1Z) row) || is_known (stored_at b l column (row + 1Z)) || is_known (stored_at b l (column + 1Z) (row + 1Z))
(* A cell has a number in an image: with [degree] one of its 16 is enough. *)
let[@def] cell_knows (c : day) (l : t option list) (column : t) (row : t) : bool =
  if c.degree then begin
    let x = 4Z * column in let y = 4Z * row in group_knows c.block l x y || group_knows c.block l (x + 2Z) y || group_knows c.block l x (y + 2Z) || group_knows c.block l (x + 2Z) (y + 2Z) end
  else is_known (stored_at c.block l column row)
(* It has one for quantity [k] in some image of the day. *)
let[@def] rec day_knows (c : day) (k : t) (column : t) (row : t) (l : sheets list) : bool = match l with [] -> false | i :: r -> (is_near c.time i.at && cell_knows c (list_at k i.stored) column row) || day_knows c k column row r
(* What a quantity needs: with [leave] one cell that counts and has a number, and else a number in each cell that counts. *)
let[@def] is_enough (c : day) (s : spread) (k : t) : bool =
  let one (right : bool) (down : bool) = day_knows c k (column_at s right) (row_at s down) c.weather in
  if c.leave then one false false || (s.right <> 0Z && one true false) || (s.down <> 0Z && one false true) || (s.right <> 0Z && s.down <> 0Z && one true true)
  else one false false && (s.right = 0Z || one true false) && (s.down = 0Z || one false true) && (s.right = 0Z || s.down = 0Z || one true true)
let[@def] rec all_enough (c : day) (s : spread) (k : t) : bool = 17Z <= k || (is_enough c s k && all_enough c s (k + 1Z))
[@@decreases if 17Z <= k then 0Z else 17Z - k]
let[@def] all_eight (b : stored_bands) : bool = is_known b.b1 && is_known b.b2 && is_known b.b3 && is_known b.b4 && is_known b.b5 && is_known b.b6 && is_known b.b7 && is_known b.heat
let[@def] rec some_forest (zone : t) (l : forest list) : bool = match l with [] -> false | f :: r -> f.zone = zone || some_forest zone r

let (group_there @ total) (b : block) (l : t option list) (column : t) (row : t) : {u : unit | 0Z <= (group_of b l column row).count && ((group_of b l column row).count <> 0Z) === group_knows b l column row} =
  group_of_def b l column row; group_knows_def b l column row; none_held_def (); let p = stored_at b l column row in let q = stored_at b l (column + 1Z) row in let r = stored_at b l column (row + 1Z) in let s = stored_at b l (column + 1Z) (row + 1Z) in
  is_known_def p; is_known_def q; is_known_def r; is_known_def s; let h = none_held () in with_number_def h p; let h = with_number h p in with_number_def h q; let h = with_number h q in with_number_def h r; let h = with_number h r in with_number_def h s
let (group_more @ total) (code : bool) (y : {y : held | 0Z <= y.count}) (g : {g : held | 0Z <= g.count}) : {u : unit | let z = with_group code y g in 0Z <= z.count && (z.count <> 0Z) === (y.count <> 0Z || g.count <> 0Z)} = with_group_def code y g; weight_of_def code g.count
let (cell_there @ total) (c : day) (l : t option list) (column : t) (row : t) : {u : unit | 0Z <= (number_held c l column row).count && ((number_held c l column row).count <> 0Z) === cell_knows c l column row} =
  number_held_def c l column row; cell_knows_def c l column row; none_held_def (); let b = c.block in let h = none_held () in
  if c.degree then begin
    let x = 4Z * column in let y = 4Z * row in let e = c.code in degree_held_def e b l column row; group_there b l x y; group_there b l (x + 2Z) y; group_there b l x (y + 2Z); group_there b l (x + 2Z) (y + 2Z);
    group_more e h (group_of b l x y); let h = with_group e h (group_of b l x y) in group_more e h (group_of b l (x + 2Z) y); let h = with_group e h (group_of b l (x + 2Z) y) in
    group_more e h (group_of b l x (y + 2Z)); let h = with_group e h (group_of b l x (y + 2Z)) in group_more e h (group_of b l (x + 2Z) (y + 2Z)) end
  else begin let v = stored_at b l column row in is_known_def v; with_number_def h v end
let (times_up @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b && (a * b = 0Z) === (b = 0Z)} = ()
let rec (sum_there @ total) (c : day) (k : t) (column : t) (row : t) (l : sheets list) (y : {y : sum | 0Z < y.over.low && 0Z <= y.images}) :
    {u : unit | let z = sum_over c k column row l y in 0Z < z.over.low && 0Z <= z.images && (z.images <> 0Z) === (y.images <> 0Z || day_knows c k column row l)} =
  sum_over_def c k column row l y; day_knows_def c k column row l;
  match l with
  | [] -> ()
  | i :: r ->
    let v = list_at k i.stored in let h = number_held c v column row in cell_there c v column row; with_mean_def y h; (if h.count = 0Z then () else times_up y.over.low h.count); sum_there c k column row r (if is_near c.time i.at then with_mean y h else y)
let (mean_there @ total) (c : day) (k : t) (column : t) (row : t) : {u : unit | 0Z <= (mean_held c k column row).count && ((mean_held c k column row).count = 0Z) === not (day_knows c k column row c.weather)} =
  mean_held_def c k column row; no_sum_def (); sum_there c k column row c.weather (no_sum ()); let y = sum_over c k column row c.weather (no_sum ()) in times_up y.over.low y.images
let (line_there @ total) (leave : bool) (w : {w : weights | 0Z <= w.w1 && 0Z <= w.w2 && 0Z < w.w3 && 0Z <= w.w4}) (h : held_four) :
    {u : unit | let no (w : t) (h : held) = w <> 0Z && h.count = 0Z in let yes (w : t) (h : held) = w <> 0Z && h.count <> 0Z in
      (between_four leave w h === None) === (if leave then not (yes w.w1 h.h1 || yes w.w2 h.h2 || yes w.w3 h.h3 || yes w.w4 h.h4) else no w.w1 h.h1 || no w.w2 h.h2 || no w.w3 h.h3 || no w.w4 h.h4)} =
  between_four_def leave w h; let y = { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false } in with_cell_def y w.w1 h.h1; let y = with_cell y w.w1 h.h1 in with_cell_def y w.w2 h.h2; let y = with_cell y w.w2 h.h2 in with_cell_def y w.w3 h.h3;
  let y = with_cell y w.w3 h.h3 in with_cell_def y w.w4 h.h4
let[@def] is_steady (s : spread) : bool = 0Z < s.whole && 0Z <= s.right && s.right < s.whole && 0Z <= s.down && s.down < s.whole
let (quantity_there @ total) (c : day) (s : {s : spread | is_steady s}) (k : t) : {u : unit | (between_four c.leave (weights_in c s) (four_held c s k) === None) === not (is_enough c s k)} =
  is_steady_def s; let w = weights_in c s in weights_are c s; times_up (s.whole - s.right) s.down; times_up (s.whole - s.right) (s.whole - s.down); times_up (s.whole - s.down) s.right; (if s.right = 0Z then () else times_up s.right s.down);
  let _ : {u : unit | s.right * (s.whole - s.down) = (s.whole - s.down) * s.right} = () in line_there c.leave w (four_held c s k); four_held_def c s k; is_enough_def c s k;
  column_at_def s false; column_at_def s true; row_at_def s false; row_at_def s true; mean_there c k s.left s.upper; mean_there c k (s.left + 1Z) s.upper; mean_there c k s.left (s.upper + 1Z); mean_there c k (s.left + 1Z) (s.upper + 1Z)
let rec (quantities_there @ total) (c : day) (s : {s : spread | is_steady s}) (k : t) : {u : unit | (quantities_at c.leave (weights_in c s) (quantities_from c s k) === None) === not (all_enough c s k)} =
  quantities_from_def c s k; quantities_at_def c.leave (weights_in c s) (quantities_from c s k); all_enough_def c s k; if 17Z <= k then () else begin quantity_there c s k; quantities_there c s (k + 1Z) end
[@@decreases if 17Z <= k then 0Z else 17Z - k]
(* The place of a question that is not refused is steady. *)
let (steady_is @ total) (c : {c : day | refusal c === 0Z}) : {u : unit | is_steady (spread_at c)} = refusal_def c; Day_laws.range_under c.spot; Day_weather.placed_is c; Day_weather.is_placed_def (spread_at c); is_steady_def (spread_at c)
let rec (forest_there @ total) (zone : t) (l : forest list) : {u : unit | (trees_for zone l === None) === not (some_forest zone l)} = trees_for_def zone l; some_forest_def zone l; match l with [] -> () | _ :: r -> forest_there zone r
let (land_there @ total) (c : day) (s : spread) : {u : unit | (bands_of (pixel_of c s) === None) === not (all_eight c.bands)} =
  let b = c.bands in pixel_of_def c s; bands_of_def (pixel_of c s); all_eight_def b; is_known_def b.b1; is_known_def b.b2; is_known_def b.b3; is_known_def b.b4; is_known_def b.b5; is_known_def b.b6; is_known_def b.b7; is_known_def b.heat
(* The reasons in their order, and a figure exactly when none of them holds. *)
let (when_figure @ total) (c : {c : day | is_steady (spread_at c)}) (zone : t option) :
    {u : unit | let a = told_for c zone in
      a.why = (match zone with
        | None -> 1Z
        | Some z ->
          if not (some_forest z (forests_said c)) then 2Z else if not (all_eight c.bands) then 3Z else if not (has_image c.time c.weather) then 4Z else if not (all_enough c (spread_at c) 0Z) then 5Z else 0Z)
      && (a.number === None) === (a.why <> 0Z)} =
  let s = spread_at c in told_for_def c zone; without_def 1Z; without_def 2Z; without_def 3Z; without_def 4Z; without_def 5Z;
  match zone with
  | None -> ()
  | Some z ->
    forest_there z (forests_said c); land_there c s; quantities_there c s 0Z; weights_in_def c s; arguments_def c s;
    (match trees_for z (forests_said c) with None -> () | Some trees -> pixel_told_def (arguments c s) (quantities_from c s 0Z) (has_image c.time c.weather) trees (pixel_of c s))

(* {1 How large a figure can be} *)

let[@def] rec leaves_within (low : t) (high : t) (l : node list) : bool = match l with [] -> true | Leaf v :: r -> low <= v && v <= high && leaves_within low high r | Split _ :: r -> leaves_within low high r
let[@def] rec trees_within (low : t) (high : t) (l : tree list) : bool = match l with [] -> true | v :: r -> leaves_within low high v.nodes && trees_within low high r
let rec (walk_within @ total) (low : t) (high : t) (f : feature_value list) (i : t) (k : t) (l : {l : node list | leaves_within low high l}) : {u : unit | match walk f i k l with Some v -> low <= v && v <= high | None -> true} =
  leaves_within_def low high l; walk_def f i k l;
  match l with [] -> () | v :: r -> if i < k then walk_within low high f (i + 1Z) k r else (match v with Leaf _ -> () | Split s -> walk_within low high f (i + 1Z) (if at_most_limit (feature_at s.feature f) s.limit then s.at_most else s.beyond) r)
let rec (sum_within @ total) (c : {c : day | Day_trees.is_sound_day c}) (f : {f : feature_value list | Day_trees.features_at c === Some f}) (low : t) (high : t) (l : {l : tree list | trees_within low high l && Range_spec.trees_in l}) (sum : t) :
    {u : unit | let s = over_trees f l sum in let n = many l in sum + low * n <= s && s <= sum + high * n} =
  trees_within_def low high l; Range_spec.trees_in_def l; over_trees_def f l sum; Reading_laws.many_none l;
  match l with
  | [] -> ()
  | v :: r ->
    let n = many v.nodes in Range_spec.in__def 1Z n 100_000Z; Side_laws.is_tree_def v.nodes; Named_laws.named_is n v.nodes; let _ = Day_trees.its_tree c f v.nodes in walk_within low high f 0Z 0Z v.nodes; Reading_laws.many_step v r;
    (match walk f 0Z 0Z v.nodes with Some w -> sum_within c f low high r (sum + w); let m = ghost_ (many r) in let _ : {u : unit | low * (1Z + m) = low + low * m && high * (1Z + m) = high + high * m} = () in () | None -> ())
let rec (kept_fine @ total) (zone : t) (l : {l : forest list | Range_spec.forests_in l}) : {u : unit | match trees_for zone l with Some v -> Range_spec.trees_in v && 1Z <= many v | None -> true} =
  Range_spec.forests_in_def l; trees_for_def zone l; match l with [] -> () | f :: r -> Range_spec.in__def 1Z (many f.trees) 1_000Z; kept_fine zone r
let (product_up @ total) (p : {p : t | 0Z <= p}) (q : {q : t | 0Z <= q}) : {u : unit | 0Z <= p * q} = ()
(* [p] / [q] is at most [x] / [y], so it is not rounded to more. *)
let (nearest_order @ total) (p : t) (q : {q : t | 0Z < q}) (r : {r : t | Plain.is_nearest p q r}) (x : t) (y : {y : t | 0Z < y && p * y <= x * q}) (s : {s : t | Plain.is_nearest x y s}) : {u : unit | r <= s} =
  Plain.is_nearest_def p q r; Plain.is_nearest_def x y s;
  if s < r then begin
    let a = 2Z * p + q - 2Z * (r * q) in let b = ghost_ (2Z * (s * y) - 2Z * x + y) in times_up q y; product_up a y; product_up (r - s - 1Z) (q * y); let _ : {u : unit | 0Z < b * q} = () in
    let _ : {u : unit | a * y = 2Z * (p * y) + q * y - 2Z * (r * (q * y))} = () in let _ : {u : unit | b * q = 2Z * (s * (q * y)) - 2Z * (x * q) + q * y} = () in let _ : {u : unit | (r - s - 1Z) * (q * y) = r * (q * y) - s * (q * y) - q * y} = () in () end else ()
let (times_over @ total) (n : {n : t | 0Z <= n}) (s : t) (h : {h : t | s <= h * n}) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | s * a * b <= h * a * (n * b)} =
  product_up (h * n - s) a; product_up ((h * n - s) * a) b; let _ : {u : unit | (h * n - s) * a * b = h * a * (n * b) - s * a * b} = () in ()
let (times_under @ total) (n : {n : t | 0Z <= n}) (s : t) (h : {h : t | h * n <= s}) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | h * a * (n * b) <= s * a * b} =
  product_up (s - h * n) a; product_up ((s - h * n) * a) b; let _ : {u : unit | (s - h * n) * a * b = s * a * b - h * a * (n * b)} = () in ()
(* A figure is from the lowest to the highest leaf of the trees of its zone, each scaled and rounded. *)
let (figure_between @ total) (c : {c : day | refusal c === 0Z}) (z : t) (low : t) (high : {h : t | match trees_for z (forests_said c) with Some v -> trees_within low h v | None -> true}) :
    {u : unit | match (told_for c (Some z)).number with Some n -> Cell_spec.nearest (low * c.scale.a) c.scale.b <= n && n <= Cell_spec.nearest (high * c.scale.a) c.scale.b | None -> true} =
  Day_laws.refusal_is c; Day_laws.is_accepted_def c; Day_trees.is_sound_day_def c; told_for_def c (Some z); without_def 2Z; without_def 3Z; without_def 4Z; without_def 5Z; let f = forests_said c in kept_fine z f; let a = c.scale.a in let b = c.scale.b in
  match trees_for z f with
  | None -> ()
  | Some trees ->
    let s = spread_at c in let q = arguments c s in let p = pixel_of c s in let day = quantities_from c s 0Z in pixel_told_def q day (has_image c.time c.weather) trees p; arguments_def c s; Day_trees.features_at_def c; Day_weather.weights_at_def c;
    (match bands_of p with
      | None -> ()
      | Some v ->
        (match quantities_at c.leave (Day_weather.weights_at c) day with
          | None -> ()
          | Some l ->
            let g = nine v l in sum_within c g low high trees 0Z; let m = over_trees g trees 0Z in let n = many trees in Forest_laws.denominator n b; Place_laws.nearest_is (m * a) (n * b); Place_laws.nearest_is (low * a) b; Place_laws.nearest_is (high * a) b;
            times_over n m high a b; times_under n m low a b; nearest_order (m * a) (n * b) (Cell_spec.nearest (m * a) (n * b)) (high * a) b (Cell_spec.nearest (high * a) b);
            nearest_order (low * a) b (Cell_spec.nearest (low * a) b) (m * a) (n * b) (Cell_spec.nearest (m * a) (n * b))))

(* {1 What a stored number is worth}  In plain sums, so that a number that is cut off, or an image that counts for less in some rare case, breaks a law. *)

(* A place in degrees: [left] whole cells and [right] / [whole] of one from the centre of the first column, and so for the rows from the north. A cell has 1 / [per] of a degree. *)
let (place_is @ total) (c : {c : day | refusal c === 0Z}) :
    {u : unit | let p = place_of c.spot in let s = spread_at c in let per = if c.degree then 1Z else 4Z in
      1Z <= p.under && s.whole = 2Z * p.under && 0Z <= s.right && s.right < s.whole && 0Z <= s.down && s.down < s.whole
      && s.left * s.whole + s.right = 2Z * per * (180Z * p.under + p.x) - p.under && s.upper * s.whole + s.down = 2Z * per * (90Z * p.under - p.y) - p.under} =
  steady_is c; is_steady_def (spread_at c); refusal_def c; Day_laws.range_under c.spot; spread_at_def c; cells_in_degree_def c; spread_of_def (cells_in_degree c) (place_of c.spot)
(* The centre of a pixel of a grid is midway between its two sides. *)
let (centre_between @ total) (west : t) (north : t) (size : t) (under : t) (column : t) (row : t) :
    {u : unit | let p = place_of (Grid (west, north, size, under, column, row)) in
      p.under = 2Z * under && p.x = (west + column * size) + (west + (column + 1Z) * size) && p.y = (north - row * size) + (north - (row + 1Z) * size)} = place_of_def (Grid (west, north, size, under, column, row))
(* A question that is not refused has each cell that counts in its block, whatever its images are, also when it has none. *)
let[@def] is_stored (c : day) (column : t) (row : t) : bool =
  let b = c.block in if c.degree then has_cell b (4Z * column) (4Z * row) && has_cell b (4Z * column + 3Z) (4Z * row + 3Z) else has_cell b column row
let (cells_there @ total) (c : {c : day | refusal c === 0Z}) :
    {u : unit | let s = spread_at c in is_stored c s.left s.upper && (s.right = 0Z || is_stored c (s.left + 1Z) s.upper) && (s.down = 0Z || is_stored c s.left (s.upper + 1Z)) && (s.right = 0Z || s.down = 0Z || is_stored c (s.left + 1Z) (s.upper + 1Z))} =
  let s = spread_at c in refusal_def c; has_all_def c s; let one (x : t) (y : t) : {u : unit | is_stored c x y === has_whole c x y} = is_stored_def c x y; has_whole_def c x y in
  one s.left s.upper; one (s.left + 1Z) s.upper; one s.left (s.upper + 1Z); one (s.left + 1Z) (s.upper + 1Z)
(* With `degree` these are all its 16. *)
let (sixteen_there @ total) (c : {c : day | c.degree}) (column : t) (row : {r : t | is_stored c column r}) (i : {i : t | 0Z <= i && i <= 3Z}) (j : {j : t | 0Z <= j && j <= 3Z}) : {u : unit | has_cell c.block (4Z * column + i) (4Z * row + j)} =
  is_stored_def c column row; let b = c.block in has_cell_def b (4Z * column) (4Z * row); has_cell_def b (4Z * column + 3Z) (4Z * row + 3Z); has_cell_def b (4Z * column + i) (4Z * row + j)

let[@def] ones (v : t option) : t = match v with None -> 0Z | Some _ -> 1Z
let[@def] value (v : t option) : t = match v with None -> 0Z | Some v -> v
(* How many of the 2 by 2 numbers are there, and their sum. *)
let[@def] group_many (b : block) (l : t option list) (column : t) (row : t) : t = ones (stored_at b l column row) + ones (stored_at b l (column + 1Z) row) + ones (stored_at b l column (row + 1Z)) + ones (stored_at b l (column + 1Z) (row + 1Z))
let[@def] group_sum (b : block) (l : t option list) (column : t) (row : t) : t = value (stored_at b l column row) + value (stored_at b l (column + 1Z) row) + value (stored_at b l column (row + 1Z)) + value (stored_at b l (column + 1Z) (row + 1Z))
(* What each of the [n] numbers of a group counts for: 12, or 12 times 64, 128 / 2, 191 / 3 and 255 / 4. *)
let[@def] each_counts (code : bool) (n : t) : t = if not code then 12Z else if n = 4Z then 765Z else if n = 3Z then 764Z else 768Z
let (group_told @ total) (code : bool) (y : held) (b : block) (l : t option list) (column : t) (row : t) :
    {u : unit | let z = with_group code y (group_of b l column row) in let n = group_many b l column row in let e = each_counts code n in z.total = y.total + e * group_sum b l column row && z.count = y.count + e * n} =
  group_of_def b l column row; none_held_def (); group_many_def b l column row; group_sum_def b l column row; let p = stored_at b l column row in let q = stored_at b l (column + 1Z) row in let r = stored_at b l column (row + 1Z) in let s = stored_at b l (column + 1Z) (row + 1Z) in
  ones_def p; ones_def q; ones_def r; ones_def s; value_def p; value_def q; value_def r; value_def s; let h = none_held () in with_number_def h p; let h = with_number h p in with_number_def h q; let h = with_number h q in with_number_def h r; let h = with_number h r in with_number_def h s;
  let g = group_of b l column row in with_group_def code y g; let n = g.count in each_counts_def code n; weight_of_def code n; twelfths_def n; if n = 0Z then () else if n = 1Z then () else if n = 2Z then () else if n = 3Z then () else ()
(* The number of a whole degree in one image is the sum of its stored numbers, each as often as it counts, over the sum of these counts. *)
let (degree_told @ total) (code : bool) (b : block) (l : t option list) (column : t) (row : t) :
    {u : unit | let c = 4Z * column in let r = 4Z * row in let h = degree_held code b l column row in let n (i : t) (j : t) = group_many b l (c + i) (r + j) in let s (i : t) (j : t) = group_sum b l (c + i) (r + j) in let e (i : t) (j : t) = each_counts code (n i j) in
      h.total = e 0Z 0Z * s 0Z 0Z + e 2Z 0Z * s 2Z 0Z + e 0Z 2Z * s 0Z 2Z + e 2Z 2Z * s 2Z 2Z && h.count = e 0Z 0Z * n 0Z 0Z + e 2Z 0Z * n 2Z 0Z + e 0Z 2Z * n 0Z 2Z + e 2Z 2Z * n 2Z 2Z} =
  degree_held_def code b l column row; none_held_def (); let c = 4Z * column in let r = 4Z * row in let _ : {u : unit | c + 0Z = c && r + 0Z = r} = () in let h = none_held () in group_told code h b l c r; let h = with_group code h (group_of b l c r) in
  group_told code h b l (c + 2Z) r; let h = with_group code h (group_of b l (c + 2Z) r) in group_told code h b l c (r + 2Z); let h = with_group code h (group_of b l c (r + 2Z)) in group_told code h b l (c + 2Z) (r + 2Z)
(* An image alone. With `quarter` it adds the stored number itself, and with `degree` the number of the cell. It adds nothing when it is not of the 24 hours or has no number. *)
let (alone_adds @ total) (c : day) (k : t) (column : t) (row : t) (i : sheets) :
    {u : unit | let y = sum_in c k column row [ i ] in let l = list_at k i.stored in
      if not (c.time - 43_200_000Z <= i.at && i.at < c.time + 43_200_000Z) then y.over.top = 0Z && y.over.low = 1Z && y.images = 0Z
      else if c.degree then (let h = degree_held c.code c.block l column row in if h.count = 0Z then y.over.top = 0Z && y.over.low = 1Z && y.images = 0Z else y.over.top = h.total && y.over.low = h.count && y.images = 1Z)
      else match stored_at c.block l column row with None -> y.over.top = 0Z && y.over.low = 1Z && y.images = 0Z | Some v -> y.over.top = v && y.over.low = 1Z && y.images = 1Z} =
  let n = no_sum () in no_sum_def (); sum_in_def c k column row [ i ]; sum_over_def c k column row [ i ] n; is_near_def c.time i.at; let l = list_at k i.stored in let h = number_held c l column row in with_mean_def n h;
  sum_over_def c k column row [] (if is_near c.time i.at then with_mean n h else n); number_held_def c l column row; none_held_def (); with_number_def (none_held ()) (stored_at c.block l column row)

(* {1 A quantity at the pixel} *)

(* A cell counts when its weight [w] is not 0 and it has a number. *)
let[@def] is_heard (w : t) (h : held) : bool = w <> 0Z && h.count <> 0Z
let[@def] heard_weight (w : t) (h : held) : t = if is_heard w h then w else 0Z
let[@def] heard_top (w : t) (h : held) : t = if is_heard w h then w * h.total else 0Z
let[@def] heard_low (w : t) (h : held) : t = if is_heard w h then h.count else 1Z
let (cell_heard @ total) (y : line) (w : t) (h : held) :
    {u : unit | let z = with_cell y w h in z.sum.top = y.sum.top * heard_low w h + heard_top w h * y.sum.low && z.sum.low = y.sum.low * heard_low w h && z.weight = y.weight + heard_weight w h} =
  with_cell_def y w h; is_heard_def w h; heard_weight_def w h; heard_top_def w h; heard_low_def w h
let (four_over @ total) (t1 : t) (n1 : t) (t2 : t) (n2 : t) (t3 : t) (n3 : t) (t4 : t) (n4 : t) :
    {u : unit | let a = t1 * n2 + t2 * n1 in let b = a * n3 + t3 * (n1 * n2) in b * n4 + t4 * (n1 * n2 * n3) = t1 * n2 * n3 * n4 + n1 * t2 * n3 * n4 + n1 * n2 * t3 * n4 + n1 * n2 * n3 * t4} = ()
(* The four cells in their order, one step for each. *)
let (one_heard @ total) (w1 : t) (h1 : held) : {u : unit | let z = with_cell { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false } w1 h1 in z.sum.top = heard_top w1 h1 && z.sum.low = heard_low w1 h1 && z.weight = heard_weight w1 h1} =
  cell_heard { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false } w1 h1
let (next_heard @ total) (y : line) (w : t) (h : held) (a : t) (b : t) (v : t) (_ : {u : unit | y.sum.top = a && y.sum.low = b && y.weight = v}) :
    {u : unit | let z = with_cell y w h in z.sum.top = a * heard_low w h + heard_top w h * b && z.sum.low = b * heard_low w h && z.weight = v + heard_weight w h} = cell_heard y w h
let (four_heard @ total) (w1 : t) (h1 : held) (w2 : t) (h2 : held) (w3 : t) (h3 : held) (w4 : t) (h4 : held) :
    {u : unit | let z = with_cell (with_cell (with_cell (with_cell { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false } w1 h1) w2 h2) w3 h3) w4 h4 in
      let t1 = heard_top w1 h1 in let t2 = heard_top w2 h2 in let t3 = heard_top w3 h3 in let t4 = heard_top w4 h4 in let n1 = heard_low w1 h1 in let n2 = heard_low w2 h2 in let n3 = heard_low w3 h3 in let n4 = heard_low w4 h4 in
      z.sum.top = t1 * n2 * n3 * n4 + n1 * t2 * n3 * n4 + n1 * n2 * t3 * n4 + n1 * n2 * n3 * t4 && z.sum.low = n1 * n2 * n3 * n4 && z.weight = heard_weight w1 h1 + heard_weight w2 h2 + heard_weight w3 h3 + heard_weight w4 h4} =
  let y1 = with_cell { sum = { top = 0Z; low = 1Z }; weight = 0Z; lost = false } w1 h1 in let y2 = with_cell y1 w2 h2 in let y3 = with_cell y2 w3 h3 in
  let t1 = heard_top w1 h1 in let t2 = heard_top w2 h2 in let t3 = heard_top w3 h3 in let t4 = heard_top w4 h4 in let n1 = heard_low w1 h1 in let n2 = heard_low w2 h2 in let n3 = heard_low w3 h3 in let n4 = heard_low w4 h4 in
  let v1 = heard_weight w1 h1 in let v2 = heard_weight w2 h2 in let v3 = heard_weight w3 h3 in
  one_heard w1 h1; next_heard y1 w2 h2 t1 n1 v1 (); next_heard y2 w3 h3 (t1 * n2 + t2 * n1) (n1 * n2) (v1 + v2) (); next_heard y3 w4 h4 ((t1 * n2 + t2 * n1) * n3 + t3 * (n1 * n2)) (n1 * n2 * n3) (v1 + v2 + v3) (); four_over t1 n1 t2 n2 t3 n3 t4 n4
(* The value is the sum of weight times mean over the cells that count, over the sum of their weights. The mean of a cell is [total] / [count], and all four are brought over one line. *)
let (value_on_line @ total) (c : day) (s : spread) (k : t) :
    {u : unit | let h = four_held c s k in let left = s.whole - s.right in let up = s.whole - s.down in
      let w1 = left * s.down in let w2 = s.right * s.down in let w3 = left * up in let w4 = s.right * up in
      let n1 = heard_low w1 h.h1 in let n2 = heard_low w2 h.h2 in let n3 = heard_low w3 h.h3 in let n4 = heard_low w4 h.h4 in
      match between_four c.leave (weights_in c s) h with
      | None -> true
      | Some f ->
        f.top = heard_top w1 h.h1 * n2 * n3 * n4 + n1 * heard_top w2 h.h2 * n3 * n4 + n1 * n2 * heard_top w3 h.h3 * n4 + n1 * n2 * n3 * heard_top w4 h.h4
        && f.low = n1 * n2 * n3 * n4 * (heard_weight w1 h.h1 + heard_weight w2 h.h2 + heard_weight w3 h.h3 + heard_weight w4 h.h4)} =
  let h = four_held c s k in let w = weights_in c s in weights_are c s; between_four_def c.leave w h; four_heard w.w1 h.h1 w.w2 h.h2 w.w3 h.h3 w.w4 h.h4
(* Which four cells these are. *)
let (four_are @ total) (c : day) (s : spread) (k : t) :
    {u : unit | let h = four_held c s k in h.h1 === mean_held c k s.left (s.upper + 1Z) && h.h2 === mean_held c k (s.left + 1Z) (s.upper + 1Z) && h.h3 === mean_held c k s.left s.upper && h.h4 === mean_held c k (s.left + 1Z) s.upper} = four_held_def c s k
(* Feature 9 + [n] is quantity [n]. *)
let rec (feature_from @ total) (c : day) (s : spread) (k : {k : t | 0Z <= k}) (n : {n : t | 0Z <= n && k + n < 17Z}) :
    {u : unit | match quantities_at c.leave (weights_in c s) (quantities_from c s k), between_four c.leave (weights_in c s) (four_held c s (k + n)) with Some l, Some f -> feature_at n l === Part f | Some _, None -> false | None, _ -> true} =
  let w = weights_in c s in let q = quantities_from c s k in quantities_from_def c s k; quantities_at_def c.leave w q;
  match q with
  | [] -> ()
  | h :: r -> (match between_four c.leave w h, quantities_at c.leave w r with Some f, Some m -> feature_at_def n (Part f :: m); if n = 0Z then () else feature_from c s (k + 1Z) (n - 1Z) | _ -> ())
[@@decreases n]
(* The figure is the mean of the leaves that the eight stored numbers and these quantities lead to, times the scale, rounded. *)
let (figure_is @ total) (c : day) (z : t) :
    {u : unit | match (told_for c (Some z)).number with
      | None -> true
      | Some n ->
        (match trees_for z (forests_said c), c.bands, quantities_at c.leave (weights_in c (spread_at c)) (quantities_from c (spread_at c) 0Z) with
          | Some trees, { b1 = Some v1; b2 = Some v2; b3 = Some v3; b4 = Some v4; b5 = Some v5; b6 = Some v6; b7 = Some v7; heat = Some v8 }, Some l ->
            n = Cell_spec.nearest (over_trees (nine { v1; v2; v3; v4; v5; v6; v7; v8 } l) trees 0Z * c.scale.a) (many trees * c.scale.b)
          | _ -> false)} =
  let s = spread_at c in told_for_def c (Some z); without_def 2Z; without_def 3Z; without_def 4Z; without_def 5Z; weights_in_def c s; arguments_def c s; pixel_of_def c s; bands_of_def (pixel_of c s);
  match trees_for z (forests_said c) with None -> () | Some trees -> pixel_told_def (arguments c s) (quantities_from c s 0Z) (has_image c.time c.weather) trees (pixel_of c s)

(* {1 The corners} *)

(* A corner that is not refused stands in the outlines of native/places with its own two numbers. *)
let (corner_is @ total) (c : {c : mark | -180_000_000_000_000_000Z <= c.east && c.east <= 180_000_000_000_000_000Z && -60_000_000_000_000_000Z <= c.north && c.north <= 60_000_000_000_000_000Z}) :
    {u : unit | let p = corner_of c in of_int p.Form_spec.x = c.east && of_int p.Form_spec.y = c.north} = corner_of_def c; int_of_def c.east; int_of_def c.north

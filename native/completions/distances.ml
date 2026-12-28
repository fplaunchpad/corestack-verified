(* The distance in whole millimetres from the centre of every pixel to that of the nearest marked one. The squared
   distances in pixels are those of [Near.nearest_rows]. Two entries use this: [To_target] and [To_feature]. *)
open Spec
open Near_laws

(* {1 The size of a pixel} *)

(* Pixels are taken as squares. [Side w]: every pixel is [w] millimetres wide. [Ground a]: a pixel of row [y] has
   [a.(y)] square centimetres, and its width is the root of that. *)
type size = Side of int | Ground of int iarray

let[@def] ground_fits (_ : int) (a : int) = 1 <= a && a <= 2_000_000_000

(* For a map with [h] rows. *)
let[@def] good_size (s : size) (h : int) =
  match s with
  | Side w -> 1 <= w && w <= 1_000_000
  | Ground a -> Iarray.length a = h && Fill.every ground_fits a 0 h

(* The square millimetres of a pixel of row [y]. *)
module Exact = struct
  open Bigint
  let[@def] square_mm (s : size) (y : int) : Bigint.t =
    match s with Side w -> of_int w * of_int w | Ground a -> 100Z * of_int (Values.item a y)

  (* [d] is the root of [x], rounded down: the root is at least [d] and less than [d + 1]. *)
  let[@def] is_root (x : Bigint.t) (d : int) = 0Z <= of_int d && of_int d * of_int d <= x && x < (of_int d + 1Z) * (of_int d + 1Z)

  (* The square of the distance in millimetres between the pixels [(x, y)] and [(i, j)], when a pixel has [a] square millimetres. *)
  let[@def] apart (a : Bigint.t) (x : int) (y : int) (i : int) (j : int) =
    a * ((of_int x - of_int i) * (of_int x - of_int i) + (of_int y - of_int j) * (of_int y - of_int j))
end

(* {1 Definition}  -1 when no pixel is marked. *)

let[@def] is_distance (l : layer) (s : size) (h : int) (w : int) (y : int) (x : int) (d : int) =
  if smallest l x y h w = nowhere then d = -1
  else Exact.is_root (Bigint.mul (Bigint.of_int (smallest l x y h w)) (Exact.square_mm s y)) d

let[@def] is_row (l : layer) (s : size) (h : int) (w : int) (y : int) (r : int iarray) =
  Iarray.length r = w && Fill.every (is_distance l s h w y) r 0 w

(* {1 The root} *)

module Squares = struct
  open Bigint
  let (sign @ total) (p : {p : Bigint.t | 0Z <= p}) (q : {q : Bigint.t | 0Z <= q}) : {u : unit | 0Z <= p * q} = ()
  let (grows @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | a <= b}) : {u : unit | a * a <= b * b} =
    let _ : {u : unit | b * b - a * a = (b - a) * (b + a)} = () in sign (b - a) (b + a)
  let (product_small @ total) (n : {n : Bigint.t | 0Z <= n && n <= 4_000_000_000_000Z}) (a : {a : Bigint.t | 0Z <= a && a <= 1_000_000_000_000Z}) :
      {u : unit | 0Z <= n * a && n * a < 2_000_000_000_001Z * 2_000_000_000_001Z} =
    sign n a; sign (4_000_000_000_000Z - n) a;
    let _ : {u : unit | (4_000_000_000_000Z - n) * a = 4_000_000_000_000Z * a - n * a} = () in ()
end

let rec (root @ total) (x : Bigint.t) (low : {l : int | 0 <= l && Bigint.mul (Bigint.of_int l) (Bigint.of_int l) <= x})
    (high : {h : int | low < h && h <= 2_000_000_000_001 && x < Bigint.mul (Bigint.of_int h) (Bigint.of_int h)}) : {d : int | 0 <= d && Exact.is_root x d} =
  if high = low + 1 then begin ghost_ (Exact.is_root_def x low); low end
  else begin
    let m = low + Int.Refined.div (high - low) 2 in
    if Bigint.( <= ) (Bigint.mul (Bigint.of_int m) (Bigint.of_int m)) x then root x m high else root x low m
  end
[@@decreases let low : int = low in let high : int = high in high - low]

let (pixel @ total) (s : size) (h : natural) (y : {y : int | 0 <= y && y < h && good_size s h}) :
    {a : Bigint.t | a = Exact.square_mm s y && 0Z < a && a <= 1_000_000_000_000Z} =
  ghost_ (good_size_def s h; Exact.square_mm_def s y;
    match s with
    | Side w -> Squares.grows (Bigint.of_int w) 1_000_000Z; Squares.grows 1Z (Bigint.of_int w)
    | Ground a -> Fill.every_at ground_fits a y 0 h; ground_fits_def y (Iarray.Refined.get a y); Values.item_def a y);
  match s with
  | Side w -> let w = Bigint.of_int w in Bigint.mul w w
  | Ground a -> Bigint.mul 100Z (Bigint.of_int (Values.get a y))

let (distance @ total) (l : layer) (s : size) (h : natural) (w : natural) (y : {y : int | 0 <= y && y < h && good_size s h})
    (x : {x : int | 0 <= x && x < w}) (a : {a : Bigint.t | a = Exact.square_mm s y && 0Z < a && a <= 1_000_000_000_000Z})
    (n : {n : int | n = smallest l x y h w}) : {d : int | is_distance l s h w y x d} =
  ghost_ (smallest_range l x y h w);
  if n = nowhere then begin ghost_ (is_distance_def l s h w y x (-1)); -1 end
  else begin
    ghost_ (Squares.product_small (Bigint.of_int n) a);
    let d = root (Bigint.mul (Bigint.of_int n) a) 0 2_000_000_000_001 in
    ghost_ (is_distance_def l s h w y x d);
    d
  end

(* {1 The map of distances} *)

(* [line] and [all] are arrays to start from, of the right length. Their values are not read. *)
let (distances @ total) (l : layer) (s : size) (h : natural) (w : {w : natural | good_size s h})
    (line : {r : int iarray | Iarray.length r = w}) (all : {g : int iarray iarray | Iarray.length g = h}) :
    {r : int iarray iarray | Iarray.length r = h && Fill.every (is_row l s h w) r 0 h} =
  let near = Near.nearest_rows Near.Each l h h w w { answers = line; wide = line; all } in
  Fill.tabulate (is_row l s h w) h (fun y ->
    let a = pixel s h y in
    let row = Fill.tabulate (is_distance l s h w y) w (fun x -> distance l s h w y x a (Near.at_place Near.Each l h h w w near x y)) line in
    ghost_ (is_row_def l s h w y row);
    row) all

(* {1 The distance a second time}  In terms of the marked pixels themselves. *)

let (gap @ total) (a : Products.place) (b : Products.place) :
    {u : unit | Bigint.of_int ((a - b) * (a - b)) = Bigint.mul (Bigint.sub (Bigint.of_int a) (Bigint.of_int b)) (Bigint.sub (Bigint.of_int a) (Bigint.of_int b))
      && 0 <= (a - b) * (a - b) && (a - b) * (a - b) <= 1_000_000_000_000} = Products.exact (a - b)
type spot = #{ column : int; line : int }

(* A distance is that to a marked pixel, to less than a millimetre. *)
let (is_reached @ total) (l : layer) (s : size) (h : natural) (w : natural) (y : {y : int | 0 <= y && y < h})
    (x : {x : int | 0 <= x && x < w}) (d : {d : int | is_distance l s h w y x d && d <> -1}) :
    {p : spot | 0 <= p.#column && p.#column < w && 0 <= p.#line && p.#line < h && yes l p.#column p.#line && 0 <= d
      && Exact.is_root (Exact.apart (Exact.square_mm s y) x y p.#column p.#line) d} =
  is_distance_def l s h w y x d;
  let p = Near_laws.nearest l x y h w in
  let a = Exact.square_mm s y in
  Exact.apart_def a x y p.#column p.#line; gap x p.#column; gap y p.#line;
  Exact.is_root_def (Bigint.mul (Bigint.of_int (smallest l x y h w)) a) d; Exact.is_root_def (Exact.apart a x y p.#column p.#line) d;
  #{ column = p.#column; line = p.#line }

(* No marked pixel is nearer, and where there is one there is a distance. *)
let (none_nearer @ total) (l : layer) (s : size) (h : natural) (w : {w : natural | good_size s h}) (y : {y : int | 0 <= y && y < h})
    (x : {x : int | 0 <= x && x < w}) (d : {d : int | is_distance l s h w y x d})
    (i : {i : int | 0 <= i && i < w}) (j : {j : int | 0 <= j && j < h && yes l i j}) :
    {u : unit | 0 <= d && Bigint.mul (Bigint.of_int d) (Bigint.of_int d) <= Exact.apart (Exact.square_mm s y) x y i j} =
  is_distance_def l s h w y x d; Near_laws.none_nearer l x y h w i j; smallest_range l x y h w;
  let a = pixel s h y in
  gap x i; gap y j; Exact.apart_def a x y i j;
  Exact.is_root_def (Bigint.mul (Bigint.of_int (smallest l x y h w)) a) d;
  let n = Bigint.of_int (smallest l x y h w) in
  let m = Bigint.of_int ((x - i) * (x - i) + (y - j) * (y - j)) in
  Squares.sign (Bigint.sub m n) a;
  let _ : {u : unit | Bigint.mul (Bigint.sub m n) a = Bigint.sub (Bigint.mul m a) (Bigint.mul n a)} = () in ()

(* {1 Marking the pixels of a map} *)

(* A map: rows of one length, at most a million each way. *)
let[@def] columns_in (m : grid) =
  if 0 < Iarray.length m then
    let j : {i : int | 0 <= i && i < Iarray.length m} = 0 in
    let r : int iarray = Iarray.Refined.get m j in
    Iarray.length r
  else 0
let[@def] row_fits (w : int) (_ : int) (r : int iarray) = Iarray.length r = w
let[@def] is_map (m : grid) =
  Iarray.length m <= 1_000_000 && columns_in m <= 1_000_000 && Fill.every (row_fits (columns_in m)) m 0 (Iarray.length m)

let (count_columns @ total) (m : grid) : {w : int | w = columns_in m && 0 <= w} =
  ghost_ (columns_in_def m); if 0 < Iarray.length m then Iarray.length (Iarray.Refined.get m 0) else 0

let (first_row @ total) (m : grid) : {r : int iarray | Iarray.length r = columns_in m} =
  ghost_ (columns_in_def m); if 0 < Iarray.length m then Iarray.Refined.get m 0 else [: :]

let (check_map @ total) (m : grid) : {b : bool | b = is_map m} =
  ghost_ (is_map_def m);
  let w = count_columns m in
  Iarray.length m <= 1_000_000 && w <= 1_000_000
  && Helpers.check (row_fits w) m (fun i -> let r = Iarray.Refined.get m i in ghost_ (row_fits_def w i r); Iarray.length r = w) 0

let (check_size @ total) (s : size) (h : int) : {b : bool | b = good_size s h} =
  ghost_ (good_size_def s h);
  match s with
  | Side w -> 1 <= w && w <= 1_000_000
  | Ground a -> Iarray.length a = h && Helpers.check ground_fits a (fun i -> let v = Iarray.Refined.get a i in ghost_ (ground_fits_def i v); 1 <= v && v <= 2_000_000_000) 0

(* The marked pixels have a value from [low] to [high]. A pixel with the value [gap] has no data and is never marked. *)
type wanted = { low : int; high : int; gap : int option }
let[@def] is_wanted (k : wanted) (v : int) = k.low <= v && v <= k.high && (match k.gap with None -> true | Some g -> v <> g)

let[@def] mark (k : wanted) (r : int iarray) (i : int) (v : int) = v = (if is_wanted k (Values.item r i) then 1 else 0)
let[@def] mark_row (k : wanted) (m : grid) (y : int) (r : int iarray) =
  if 0 <= y && y < Iarray.length m then
    let j : {i : int | 0 <= i && i < Iarray.length m} = y in
    let a : int iarray = Iarray.Refined.get m j in
    Iarray.length r = Iarray.length a && Fill.every (mark k a) r 0 (Iarray.length a)
  else false
let[@def] is_mask (k : wanted) (m : grid) (z : grid) = Iarray.length z = Iarray.length m && Fill.every (mark_row k m) z 0 (Iarray.length m)

let (mask @ total) (k : wanted) (m : {m : grid | is_map m}) : {z : grid | is_mask k m z} =
  let w = count_columns m in
  let h = Iarray.length m in
  let line = first_row m in
  ghost_ (is_map_def m);
  let z = Fill.tabulate (mark_row k m) h (fun y ->
    let a = Iarray.Refined.get m y in
    ghost_ (Fill.every_at (row_fits w) m y 0 h; row_fits_def w y a);
    let r = Fill.tabulate (mark k a) w (fun i ->
      let v = Values.get a i in
      let b = if k.low <= v && v <= k.high && (match k.gap with None -> true | Some g -> v <> g) then 1 else 0 in
      ghost_ (mark_def k a i b; is_wanted_def k v); b) line in
    ghost_ (mark_row_def k m y r);
    r) m in
  ghost_ (is_mask_def k m z);
  z

(* A pixel of the mask is marked exactly when its value is wanted. *)
let (marked_says @ total) (k : wanted) (m : grid) (z : {z : grid | is_mask k m z && is_map m}) (i : {i : int | 0 <= i && i < columns_in m})
    (j : {j : int | 0 <= j && j < Iarray.length m}) : {u : unit | yes (Marked z) i j = is_wanted k (cell m i j)} =
  is_mask_def k m z; is_map_def m; yes_def (Marked z) i j; cell_def z i j; cell_def m i j;
  let a = Iarray.Refined.get m j in let r = Iarray.Refined.get z j in
  Fill.every_at (row_fits (columns_in m)) m j 0 (Iarray.length m); row_fits_def (columns_in m) j a;
  Fill.every_at (mark_row k m) z j 0 (Iarray.length m); mark_row_def k m j r;
  Fill.every_at (mark k a) r i 0 (Iarray.length a); mark_def k a i (Iarray.Refined.get r i); Values.item_def r i

(* {1 The refusals a second time}  What can be wrong with a map and with the size of its pixels, each with its place. They
   are refused when, and only when, one of these is so. *)

type map_fault =
  | Rows            (* more than 1,000,000 rows *)
  | Columns         (* more than 1,000,000 columns *)
  | Length of int   (* this row has another length than the first *)

type size_fault =
  | Width           (* a width below 1 mm or above 1,000,000 mm *)
  | Grounds         (* not one ground area for each row *)
  | Ground_of of int   (* the ground area of this row is below 1 or above 2,000,000,000 square centimetres *)

let[@def] length_of (m : grid) (y : int) = match Vox_iarray.at m y with Some r -> Iarray.length r | None -> 0

let[@def] is_map_fault (m : grid) (f : map_fault) =
  match f with
  | Rows -> 1_000_000 < Iarray.length m
  | Columns -> 1_000_000 < length_of m 0
  | Length y -> 0 <= y && y < Iarray.length m && length_of m y <> length_of m 0

let[@def] is_size_fault (s : size) (h : int) (f : size_fault) =
  match s, f with
  | Side w, Width -> w <= 0 || 1_000_000 < w
  | Ground a, Grounds -> Iarray.length a <> h
  | Ground a, Ground_of y -> 0 <= y && y < Iarray.length a && (Values.item a y <= 0 || 2_000_000_000 < Values.item a y)
  | _ -> false

(* The number of columns is the length of the first row, and all rows have it. *)
let (columns_say @ total) (m : grid) : {u : unit | columns_in m = length_of m 0} =
  columns_in_def m; length_of_def m 0; if 0 < Iarray.length m then Vox_iarray.at_get m 0 else Vox_iarray.at_outside m 0
let (rows_say @ total) (m : {m : grid | is_map m}) (y : {y : int | 0 <= y && y < Iarray.length m}) :
    {u : unit | length_of m y = length_of m 0 && columns_in m = length_of m 0} =
  is_map_def m; columns_say m; length_of_def m y; Vox_iarray.at_get m y;
  Fill.every_at (row_fits (columns_in m)) m y 0 (Iarray.length m); row_fits_def (columns_in m) y (Iarray.Refined.get m y)

let (no_map_fault @ total) (m : {m : grid | is_map m}) (f : map_fault) : {u : unit | not (is_map_fault m f)} =
  is_map_fault_def m f; is_map_def m; columns_say m;
  match f with Length y when 0 <= y && y < Iarray.length m -> rows_say m y | _ -> ()
let (map_fault @ total) (m : {m : grid | not (is_map m)}) : {f : map_fault | is_map_fault m f} =
  is_map_def m; columns_say m;
  let f = if 1_000_000 < Iarray.length m then Rows else if 1_000_000 < columns_in m then Columns
    else begin
      let y = Fill.place (row_fits (columns_in m)) m 0 in
      Vox_iarray.at_get m y; row_fits_def (columns_in m) y (Iarray.Refined.get m y); length_of_def m y; Length y
    end in
  is_map_fault_def m f; f

let (no_size_fault @ total) (s : size) (h : {h : int | good_size s h}) (f : size_fault) : {u : unit | not (is_size_fault s h f)} =
  is_size_fault_def s h f; good_size_def s h;
  match s, f with
  | Ground a, Ground_of y when 0 <= y && y < Iarray.length a ->
    Fill.every_at ground_fits a y 0 h; ground_fits_def y (Iarray.Refined.get a y); Values.item_def a y
  | _ -> ()
let (size_fault @ total) (s : size) (h : {h : int | not (good_size s h)}) : {f : size_fault | is_size_fault s h f} =
  good_size_def s h;
  let f = match s with
    | Side _ -> Width
    | Ground a ->
      if Iarray.length a <> h then Grounds
      else begin let y = Fill.place ground_fits a 0 in Vox_iarray.at_get a y; ground_fits_def y (Iarray.Refined.get a y); Values.item_def a y; Ground_of y end in
  is_size_fault_def s h f; f

(* The map that [native/areas] reads: the pixels of a window with the codes of a raster,
   and code 15 outside the outline. *)
open Outline_spec
open Outline_answer
open Outline_kernel

(* {1 The raster} *)

(* Library functions on strings, declared here as total. That they always give the same
   answer for the same string and place is trusted. *)
external size : string -> int @@ total = "%string_length"
external byte : (s : string) -> {i : int | 0 <= i && i < size s} -> char @@ total = "%string_safe_get"
external code : char -> int @@ total = "%identity"

(* A value of 0 to 255 for each pixel, row by row from the north, starting with pixel
   (0, 0) of the grid. *)
type raster = { across : int; down : int; bytes : string }

(* The value of a pixel, and 255 for one beyond the raster. *)
let[@def] value_at (t : raster) (r : int) (c : int) =
  let i = r * t.across + c in
  if 0 <= r && r < t.down && 0 <= c && c < t.across && 0 <= i && i < size t.bytes then
    let i : {i : int | 0 <= i && i < size t.bytes} = i in
    code (byte t.bytes i)
  else 255

(* A raster is made only from as many bytes as it has pixels. *)
let (raster @ total) (across : int) (down : int) (bytes : string) :
    {o : raster option | match o with
      | Some t -> t.across = across && t.down = down && t.bytes === bytes && size bytes = across * down
      | None -> across < 0 || across > 1_000_000_000 || down < 0 || down > 1_000_000_000
        || size bytes <> across * down} =
  if across < 0 || across > 1_000_000_000 || down < 0 || down > 1_000_000_000 || size bytes <> across * down then None
  else Some { across; down; bytes }

(* {1 A right map} *)

(* The first [n] pixels of [a] are those of row [r] from column [col] on. *)
let[@def] rec cells_right (g : grid) (region : region) (t : raster) (a : Zone.row) (r : int) (col : int) (n : int) =
  if 0 < n then
    Zone.pixel a (n - 1) = Zone.meaning (belongs g region r (col + (n - 1))) (value_at t r (col + (n - 1)))
    && cells_right g region t a r col (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] map_row (z : Zone.rows) (i : int) : Zone.row option =
  if 0 <= i && i < Iarray.length z then
    let j : {i : int | 0 <= i && i < Iarray.length z} = i in
    Some (Iarray.Refined.get z j)
  else None

(* The first [n] rows of [z] have [width] pixels each, and are the rows of the grid from
   [row] on. *)
let[@def] rec map_right (g : grid) (region : region) (t : raster) (z : Zone.rows) (row : int) (col : int) (width : int) (n : int) =
  if 0 < n then
    (match map_row z (n - 1) with
     | Some a -> Iarray.length a = width && cells_right g region t a (row + (n - 1)) col width
     | None -> false)
    && map_right g region t z row col width (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Painting a row} *)

let[@def] rec painted (a : Zone.row) (s : spans) (t : raster) (r : int) (col : int) (n : int) =
  if 0 < n then
    Zone.pixel a (n - 1) = Zone.meaning (member s (col + (n - 1))) (value_at t r (col + (n - 1)))
    && painted a s t r col (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The spans that have a column from [lo] up to and without [hi]. *)
let[@def] rec narrow (s : spans) (lo : int) (hi : int) : spans =
  match s with
  | [] -> []
  | p :: rest -> if p.from < hi && lo < p.upto then p :: narrow rest lo hi else narrow rest lo hi

let rec (narrow_right @ total) (s : spans) (lo : int) (hi : int) (c : {c : int | lo <= c && c < hi}) :
    {u : unit | member (narrow s lo hi) c = member s c} =
  narrow_def s lo hi; member_def s c; member_def (narrow s lo hi) c;
  match s with [] -> () | _ :: rest -> narrow_right rest lo hi c

let rec (widen @ total) (a : Zone.row) (s : spans) (t : raster) (r : int) (col : near)
    (hi : {hi : int | hi <= 1_000_000_000_000}) (n : {n : int | 0 <= n && col + n <= hi && n <= 40_000}) :
    {u : unit | painted a s t r col n || painted a (narrow s col hi) t r col n = false} =
  painted_def a s t r col n; painted_def a (narrow s col hi) t r col n;
  if n = 0 then () else begin narrow_right s col hi (col + (n - 1)); widen a s t r col hi (n - 1) end
[@@decreases let n : int = n in n]

(* The proof that [ab], which has the pixels of [a] and then those of [b], is painted. *)
let rec (cells_joined @ total) (a : {a : Zone.row | true}) (b : {b : Zone.row | true})
    (ab : {ab : Zone.row | Iarray.length ab = Iarray.length a + Iarray.length b})
    (same : ((i : int) -> {u : unit | Zone.pixel ab i = (if i < Iarray.length a then Zone.pixel a i else Zone.pixel b (i - Iarray.length a))}) @ total)
    (s : spans) (t : raster) (r : int) (col : near) (n : {n : int | 0 <= n && n <= Iarray.length a + Iarray.length b}) :
    {u : unit | painted ab s t r col n
      || (n <= Iarray.length a && painted a s t r col n = false)
      || (n > Iarray.length a && (painted a s t r col (Iarray.length a) = false
          || painted b s t r (col + Iarray.length a) (n - Iarray.length a) = false))} =
  let la = Iarray.length a in
  painted_def ab s t r col n;
  if n = 0 then ()
  else begin
    same (n - 1); cells_joined a b ab same s t r col (n - 1);
    if n <= la then painted_def a s t r col n
    else begin painted_def b s t r (col + la) (n - la); painted_def b s t r (col + la) 0 end
  end
[@@decreases let n : int = n in n]

let rec paint (s : spans) (t : raster) (r : int) (col : near)
    (n : {n : int | 1 <= n && n <= 40_000 && col + n <= 1_000_000_000_000}) :
    {a : Zone.row | Iarray.length a = n && painted a s t r col n} =
  let near_ = narrow s col (col + n) in
  if n = 1 then begin
    let v = Kernel.code (member near_ col) (value_at t r col) in
    let a : Zone.row = [: v :] in
    ghost_ (Zone.pixel_def a 0; painted_def a s t r col 1; painted_def a s t r col 0; narrow_right s col (col + n) col);
    a
  end else begin
    let half = Int.Refined.div n 2 in
    let a : Zone.row = paint near_ t r col half in
    let b : Zone.row = paint near_ t r (col + half) (n - half) in
    let ab = Iarray.append a b in
    let c : Zone.row = ab in
    ghost_ (let same (i : int) : {u : unit | Zone.pixel c i = (if i < Iarray.length a then Zone.pixel a i else Zone.pixel b (i - Iarray.length a))} =
              Zone.pixel_def c i; Zone.pixel_def a i; Zone.pixel_def b (i - Iarray.length a) in
            cells_joined a b c same near_ t r col n; widen c s t r col (col + n) n);
    c
  end
[@@decreases let n : int = n in n]

(* {1 The map} *)

let rec (row_painted @ total) (g : grid) (region : region) (t : raster) (a : Zone.row) (s : spans) (r : int) (col : near)
    (n : size) :
    {u : unit | cells_right g region t a r col n || row_right g region s r col n = false || painted a s t r col n = false} =
  cells_right_def g region t a r col n; row_right_def g region s r col n; painted_def a s t r col n;
  if n = 0 then () else row_painted g region t a s r col (n - 1)
[@@decreases let n : int = n in n]

let rec (maps_joined @ total) (g : grid) (region : region) (t : raster) (a : {a : Zone.rows | true}) (b : {b : Zone.rows | true})
    (ab : {ab : Zone.rows | Iarray.length ab = Iarray.length a + Iarray.length b})
    (same : ((i : int) -> {u : unit | map_row ab i === (if i < Iarray.length a then map_row a i else map_row b (i - Iarray.length a))}) @ total)
    (row : near) (col : int) (width : int) (n : {n : int | 0 <= n && n <= Iarray.length a + Iarray.length b}) :
    {u : unit | map_right g region t ab row col width n
      || (n <= Iarray.length a && map_right g region t a row col width n = false)
      || (n > Iarray.length a && (map_right g region t a row col width (Iarray.length a) = false
          || map_right g region t b (row + Iarray.length a) col width (n - Iarray.length a) = false))} =
  let la = Iarray.length a in
  map_right_def g region t ab row col width n;
  if n = 0 then ()
  else begin
    same (n - 1); maps_joined g region t a b ab same row col width (n - 1);
    if n <= la then map_right_def g region t a row col width n
    else begin
      map_right_def g region t b (row + la) col width (n - la); map_right_def g region t b (row + la) col width 0
    end
  end
[@@decreases let n : int = n in n]

(* The rows of the window from the [first] on, painted. *)
let rec paint_rows (g : grid) (region : region) (t : raster) (w : {w : window | window_right g region w})
    (first : {i : int | 0 <= i && i <= 40_000})
    (n : {n : int | 1 <= n && n <= 40_000 && first + n <= Iarray.length w.rows}) :
    {z : Zone.rows | Iarray.length z = n && map_right g region t z (w.row + first) w.col w.width n} =
  ghost_ (window_right_def g region w);
  if n = 1 then begin
    let s = row_at w.rows first in
    let r = w.row + first in
    let a : {a : Zone.row | Iarray.length a = w.width && painted a s t r w.col w.width} =
      if w.width = 0 then begin let none : Zone.row = [: :] in ghost_ (painted_def none s t r w.col 0); none end
      else paint s t r w.col w.width in
    let z : Zone.rows = [: a :] in
    ghost_ (Outline_window.in_rows g region w.rows w.row w.col w.width (Iarray.length w.rows) first;
            if w.width = 0 then cells_right_def g region t a r w.col 0 else row_painted g region t a s r w.col w.width;
            map_row_def z 0;
            map_right_def g region t z r w.col w.width 1; map_right_def g region t z r w.col w.width 0);
    z
  end else begin
    let half = Int.Refined.div n 2 in
    let a : Zone.rows = paint_rows g region t w first half in
    let b : Zone.rows = paint_rows g region t w (first + half) (n - half) in
    let ab = Iarray.append a b in
    let c : Zone.rows = ab in
    ghost_ (let same (i : int) : {u : unit | map_row c i === (if i < Iarray.length a then map_row a i else map_row b (i - Iarray.length a))} =
              map_row_def c i; map_row_def a i; map_row_def b (i - Iarray.length a) in
            maps_joined g region t a b c same (w.row + first) w.col w.width n);
    c
  end
[@@decreases let n : int = n in n]

(* The map of a window: as many rows as the window has, each as wide as the window, with
   the code that [Zone.meaning] gives for the value of the raster in the same place. *)
let map (g : grid) (region : region) (t : raster) (w : {w : window | window_right g region w}) :
    {z : Zone.rows | Iarray.length z = Iarray.length w.rows
      && map_right g region t z w.row w.col w.width (Iarray.length z)} =
  ghost_ (window_right_def g region w);
  let n = Iarray.length w.rows in
  if n = 0 then begin
    let none : Zone.rows = [: :] in ghost_ (map_right_def g region t none w.row w.col w.width 0); none
  end else paint_rows g region t w 0 n

(* {1 What a map says about each pixel} *)

let rec (cell_is @ total) (g : grid) (region : region) (t : raster) (a : Zone.row) (r : int) (col : near) (n : size)
    (k : {k : int | 0 <= k && k < n}) :
    {u : unit | cells_right g region t a r col n = false
      || Zone.pixel a k = Zone.meaning (belongs g region r (col + k)) (value_at t r (col + k))} =
  cells_right_def g region t a r col n;
  if k = n - 1 then () else cell_is g region t a r col (n - 1) k
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The code of the map for row [r] and column [c] of the grid, and 15 outside the map. *)
let[@def] map_code (z : Zone.rows) (w : window) (r : int) (c : int) =
  if w.row <= r && r < w.row + Iarray.length w.rows && w.col <= c && c < w.col + w.width then
    match map_row z (r - w.row) with Some a -> Zone.pixel a (c - w.col) | None -> 15
  else 15

let rec (row_is @ total) (g : grid) (region : region) (t : raster) (z : Zone.rows) (row : near) (col : int) (width : int)
    (n : size) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | map_right g region t z row col width n = false
      || (match map_row z i with
          | Some a -> Iarray.length a = width && cells_right g region t a (row + i) col width
          | None -> false)} =
  map_right_def g region t z row col width n;
  if i = n - 1 then () else row_is g region t z row col width (n - 1) i
[@@decreases let n : int = n in if 0 < n then n else 0]

(* For every row and column of the grid: the code of the value there when the pixel
   belongs to the outline, and 15 when it does not, also beyond the map. *)
let (every_pixel @ total) (g : grid) (region : region) (t : raster) (w : {w : window | window_right g region w})
    (z : {z : Zone.rows | Iarray.length z = Iarray.length w.rows
      && map_right g region t z w.row w.col w.width (Iarray.length z)}) (r : int) (c : int) :
    {u : unit | map_code z w r c = Zone.meaning (belongs g region r c) (value_at t r c)} =
  map_code_def z w r c; window_right_def g region w; Zone.meaning_def (belongs g region r c) (value_at t r c);
  if w.row <= r && r < w.row + Iarray.length w.rows && w.col <= c && c < w.col + w.width then begin
    row_is g region t z w.row w.col w.width (Iarray.length z) (r - w.row);
    match map_row z (r - w.row) with
    | Some a -> cell_is g region t a r w.col w.width (c - w.col)
    | None -> ()
  end else begin Outline_window.exact g region w r c; has_def w r c end

(* What the joins from raw data to figures share: numbers of files as whole numbers, maps that are filled in
   place by place, and sums over all pixels of the plane. *)
open Outline_spec

(* {1 Numbers of the files} *)

(* The number m * 2^e, as a shapefile or a GeoTIFF holds it. *)
type binary = { m : int; e : int }

(* [Outline_exact.of_binary] takes it. *)
let[@def] taken (b : binary) = -100 <= b.e && b.e <= 100

(* The same number in units of 1 / (2^100 * 5^20) of a degree, and 0 for one that is not taken. *)
let[@def] units (b : binary) : number = match Outline_exact.of_binary b.m b.e with Some v -> v | None -> 0Z

(* It is not rounded, and there is one such number. *)
let (units_are @ total) (b : {b : binary | taken b}) (v : number) :
    {u : unit | Outline_exact.is_binary b.m b.e v === (v = units b)} =
  taken_def b; units_def b;
  match Outline_exact.of_binary b.m b.e with
  | Some w -> if Outline_exact.is_binary b.m b.e v then Outline_exact.same_value b.m b.e v w else ()
  | None -> ()

(* The west and north side of a raster in degrees, and the width and height of a pixel. *)
type corner = { x : binary; y : binary; dx : binary; dy : binary }

(* Half of a number has an exponent one lower. *)
let[@def] half (b : binary) : binary = { m = b.m; e = b.e - 1 }

let[@def] good_corner (c : corner) =
  taken c.x && taken c.y && taken (half c.dx) && taken (half c.dy)
  && Bigint.( < ) 0Z (units (half c.dx)) && Bigint.( < ) 0Z (units (half c.dy))

type good_corner = {c : corner | good_corner c}

let[@def] grid_of (c : corner) : grid =
  let w : number = units (half c.dx) in let h : number = units (half c.dy) in
  if Bigint.( < ) 0Z w && Bigint.( < ) 0Z h then { west = units c.x; north = units c.y; half_width = w; half_height = h }
  else { west = 0Z; north = 0Z; half_width = 1Z; half_height = 1Z }

(* An outline: parts, each with an outer ring and its holes, each a list of corners (x, y). *)
type outline = (binary * binary) list list list

let[@def] rec ring_taken (l : (binary * binary) list) =
  match l with [] -> true | (x, y) :: rest -> taken x && taken y && ring_taken rest
let[@def] rec part_taken (l : (binary * binary) list list) = match l with [] -> true | r :: rest -> ring_taken r
    && part_taken rest
let[@def] rec all_taken (l : outline) = match l with [] -> true | p :: rest -> part_taken p && all_taken rest

let[@def] rec ring_of (l : (binary * binary) list) : ring =
  match l with [] -> [] | (x, y) :: rest -> { x = units x; y = units y } :: ring_of rest
let[@def] rec part_of (l : (binary * binary) list list) : part = match l with [] -> [] | r :: rest -> ring_of r :: part_of rest
let[@def] rec region_of (l : outline) : region = match l with [] -> [] | p :: rest -> part_of p :: region_of rest

(* {1 Maps that are filled in}  [at] says what a place has to hold, and the function next to it works that out. Arrays are joined
   with [Iarray.append], which is not known to be total, so neither are [row] and [rows]. *)

(* Row and column of the grid. *)
type place = { r : int; c : int }

type few = {n : int | 0 <= n && n <= 40_000}

(* The first [n] pixels of [a] are those of row [r] from column [from] on. *)
let[@def] rec row_is (a : Zone.row) (at : (place -> int) @ total) (r : int) (from : int) (n : int) =
  if 0 < n then Zone.pixel a (n - 1) = at { r; c = from + (n - 1) } && row_is a at r from (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (row_place @ total) (a : Zone.row) (at : (place -> int) @ total) (r : int) (from : int) (n : {n : int | 0 <= n
    && row_is a at r from n})
    (i : {i : int | 0 <= i && i < n}) : {u : unit | Zone.pixel a i = at { r; c = from + i }} =
  row_is_def a at r from n; if i = n - 1 then () else row_place a at r from (n - 1) i
[@@decreases let n : int = n in n]

(* A row made of two. *)
let rec (joined @ total) (at : (place -> int) @ total) (r : int) (from : int) (a : Zone.row) (b : Zone.row)
    (ab : {c : Zone.row | Iarray.length c = Iarray.length a + Iarray.length b && row_is a at r from (Iarray.length a)
      && row_is b at r (from + Iarray.length a) (Iarray.length b)})
    (same : ((i : int) -> {u : unit | Zone.pixel ab i = (if i < Iarray.length a then Zone.pixel a i else Zone.pixel b (i -
      Iarray.length a))}) @ total)
    (n : {n : int | 0 <= n && n <= Iarray.length ab}) : {u : unit | row_is ab at r from n} =
  row_is_def ab at r from n;
  if n = 0 then () else begin
    let i = n - 1 in let p = Iarray.length a in
    joined at r from a b ab same i; same i;
    if i < p then row_place a at r from p i else row_place b at r (from + p) (Iarray.length b) (i - p)
  end
[@@decreases let n : int = n in n]

let rec row (at : (place -> int) @ total) (value : ((p : place) -> {v : Zone.code | v = at p}) @ total) (r : int) (from : int)
    (n : few) :
    {a : Zone.row | Iarray.length a = n && row_is a at r from n} =
  if n <= 1 then begin
    let a : Zone.row = if n = 1 then [: value { r; c = from } :] else [: :] in
    ghost_ (row_is_def a at r from n; row_is_def a at r from 0; Zone.pixel_def a 0); a
  end else begin
    let half = Int.Refined.div n 2 in
    let a : Zone.row = row at value r from half in let b : Zone.row = row at value r (from + half) (n - half) in
    let codes : Zone.code iarray = Iarray.append (a :> Zone.code iarray) (b :> Zone.code iarray) in
    let ab : Zone.row = codes in
    ghost_ (let same (i : int) : {u : unit | Zone.pixel ab i = (if i < Iarray.length a then Zone.pixel a i else Zone.pixel b
      (i - Iarray.length a))} =
              Zone.pixel_def ab i; Zone.pixel_def a i; Zone.pixel_def b (i - Iarray.length a) in
            joined at r from a b ab same n);
    ab
  end
[@@decreases let n : int = n in n]

(* The first [n] rows of [z] have [width] pixels each. They are those of the grid from row [row] and column [col] on. *)
let[@def] rec rows_are (z : Zone.rows) (at : (place -> int) @ total) (row : int) (col : int) (width : int) (n : int) =
  if 0 < n then
    (match Outline_map.item z (n - 1) with
     | Some a -> Iarray.length a = width && row_is a at (row + (n - 1)) col width
     | None -> false)
    && rows_are z at row col width (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (rows_place @ total) (z : Zone.rows) (at : (place -> int) @ total) (row : int) (col : int) (width : int)
    (n : {n : int | 0 <= n && rows_are z at row col width n}) (r : {r : int | 0 <= r && r < n}) :
    {u : unit | match Outline_map.item z r with
      | Some a -> Iarray.length a = width && row_is a at (row + r) col width | None -> false} =
  rows_are_def z at row col width n; if r = n - 1 then () else rows_place z at row col width (n - 1) r
[@@decreases let n : int = n in n]

let rec (rows_joined @ total) (at : (place -> int) @ total) (row : int) (col : int) (width : int) (a : Zone.rows) (b : Zone.rows)
    (ab : {c : Zone.rows | Iarray.length c = Iarray.length a + Iarray.length b && rows_are a at row col width (Iarray.length a)
      && rows_are b at (row + Iarray.length a) col width (Iarray.length b)})
    (same : ((i : int) -> {u : unit | Outline_map.item ab i
      === (if i < Iarray.length a then Outline_map.item a i else Outline_map.item b (i - Iarray.length a))}) @ total)
    (n : {n : int | 0 <= n && n <= Iarray.length ab}) : {u : unit | rows_are ab at row col width n} =
  rows_are_def ab at row col width n;
  if n = 0 then () else begin
    let i = n - 1 in let p = Iarray.length a in
    rows_joined at row col width a b ab same i; same i;
    if i < p then rows_place a at row col width p i else rows_place b at (row + p) col width (Iarray.length b) (i - p)
  end
[@@decreases let n : int = n in n]

let rec rows (at : (place -> int) @ total) (value : ((p : place) -> {v : Zone.code | v = at p}) @ total)
    (row_ : int) (col : int) (width : few) (n : few) : {z : Zone.rows | Iarray.length z = n && rows_are z at row_ col width n} =
  if n <= 1 then begin
    let z : Zone.rows =
      if n = 1 then [: row at value row_ col width :] else [: :] in
    ghost_ (rows_are_def z at row_ col width n; rows_are_def z at row_ col width 0; Outline_map.item_def z 0); z
  end else begin
    let half = Int.Refined.div n 2 in
    let a : Zone.rows = rows at value row_ col width half in let b : Zone.rows = rows at value (row_ + half) col width (n -
      half) in
    let lines : Zone.row iarray = Iarray.append (a :> Zone.row iarray) (b :> Zone.row iarray) in
    let ab : Zone.rows = lines in
    ghost_ (let same (i : int) : {u : unit | Outline_map.item ab i
                === (if i < Iarray.length a then Outline_map.item a i else Outline_map.item b (i - Iarray.length a))} =
              Outline_map.item_def ab i; Outline_map.item_def a i; Outline_map.item_def b (i - Iarray.length a) in
            rows_joined at row_ col width a b ab same n);
    ab
  end
[@@decreases let n : int = n in n]

(* {1 Sums over the plane}  [ground r] is the area of a pixel of row [r] of the grid. *)

(* The pixels with code [g]. With 15 for [g], all pixels that are inside: those with a code below 15. *)
let[@def] meant (g : int) (v : int) = if g = 15 then v < 15 else v = g

let[@def] weight (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (p : place) =
  if meant g (at p) then ground p.r else 0

let[@def] rec along (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (r : int) (from : int) (n : int) =
  if 0 < n then along at ground g r from (n - 1) + weight at ground g { r; c = from + (n - 1) } else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec over (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (row : int) (n : int) (col : int)
    (width : int) =
  if 0 < n then over at ground g row (n - 1) col width + along at ground g (row + (n - 1)) col width else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Every pixel of the grid within 10^12 rows and columns of its corner. An outline that goes further is refused. *)
let[@def] everywhere (at : (place -> int) @ total) (ground : (int -> int) @ total)
    (g : int) = over at ground g (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000

type long = {n : int | 0 <= n && n <= 2_000_000_000_000}
type far = {n : int | -1_000_000_000_000 <= n && n <= 1_000_000_000_000}

let rec (along_split @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (r : int) (from : far)
    (m : long) (n : long) :
    {u : unit | along at ground g r from (m + n) = along at ground g r from m + along at ground g r (from + m) n} =
  along_def at ground g r from (m + n); along_def at ground g r (from + m) n;
    if n = 0 then () else along_split at ground g r from m (n - 1)
[@@decreases let n : int = n in n]

let rec (along_none @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (r : int) (from : far)
    (n : long)
    (none : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | meant g (at { r; c = from + i }) = false}) @ total) :
      {u : unit | along at ground g r from n = 0} =
  along_def at ground g r from n;
  if n = 0 then () else begin
    let k : {k : long | k = n - 1} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | meant g (at { r; c = from + i }) = false} = none i in
    along_none at ground g r from k fewer; none k; weight_def at ground g { r; c = from + k }
  end
[@@decreases let n : int = n in n]

let rec (over_split @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (row : far) (m : long)
    (n : long) (col : int) (width : int) :
    {u : unit | over at ground g row (m + n) col width = over at ground g row m col width + over at ground g (row + m) n col
      width} =
  over_def at ground g row (m + n) col width; over_def at ground g (row + m) n col width;
    if n = 0 then () else over_split at ground g row m (n - 1) col width
[@@decreases let n : int = n in n]

let rec (over_none @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (row : far) (n : long)
    (col : far) (width : long)
    (none : ((r : {r : int | 0 <= r && r < n}) -> (c : {c : int | 0 <= c
      && c < width}) -> {u : unit | meant g (at { r = row + r; c = col + c }) = false}) @ total) :
    {u : unit | over at ground g row n col width = 0} =
  over_def at ground g row n col width;
  if n = 0 then () else begin
    let k : {k : long | k = n - 1} = n - 1 in
    let (fewer @ total) (r : {r : int | 0 <= r && r < k}) (c : {c : int | 0 <= c && c < width}) :
      {u : unit | meant g (at { r = row + r; c = col + c }) = false} = none r c in
    let h = row + k in
    let (here @ total) (c : {c : int | 0 <= c && c < width}) : {u : unit | meant g (at { r = h;
      c = col + c }) = false} = none k c in
    over_none at ground g row k col width fewer; along_none at ground g h col width here
  end
[@@decreases let n : int = n in n]

(* A window that has all pixels with a number, and the places outside it. *)
let[@def] out (row : int) (n : int) (col : int) (width : int) (r : int) (c : int) =
  r < row || row + n <= r || c < col || col + width <= c

let (along_window @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (r : int) (col : far)
    (width : {n : long | col + n <= 1_000_000_000_000})
    (none : ((c : {c : int | c < col || col + width <= c}) -> {u : unit | meant g (at { r; c }) = false}) @ total) :
    {u : unit | along at ground g r (-1_000_000_000_000) 2_000_000_000_000 = along at ground g r col width} =
  let west : {n : long | n = col + 1_000_000_000_000} = col + 1_000_000_000_000 in
  let east : {n : long | n = 1_000_000_000_000 - col - width} = 1_000_000_000_000 - col - width in
  let start : {n : far | n = col + width} = col + width in
  let (before @ total) (i : {i : int | 0 <= i && i < west}) : {u : unit | meant g (at { r;
    c = -1_000_000_000_000 + i }) = false} = none (-1_000_000_000_000 + i) in
  let (after @ total) (i : {i : int | 0 <= i && i < east}) : {u : unit | meant g (at { r;
    c = start + i }) = false} = none (start + i) in
  along_split at ground g r (-1_000_000_000_000) west (width + east); along_split at ground g r col width east;
  along_none at ground g r (-1_000_000_000_000) west before; along_none at ground g r start east after

let rec (over_window @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (row : far)
    (n : {n : long | row + n <= 1_000_000_000_000}) (col : far)
    (width : {n : long | col + n <= 1_000_000_000_000})
    (none : ((r : int) -> (c : {c : int | c < col || col + width <= c}) -> {u : unit | meant g (at { r; c }) = false}) @ total) :
    {u : unit | over at ground g row n (-1_000_000_000_000) 2_000_000_000_000 = over at ground g row n col width} =
  over_def at ground g row n (-1_000_000_000_000) 2_000_000_000_000; over_def at ground g row n col width;
  if n = 0 then () else begin
    let r = row + (n - 1) in
    let (here @ total) (c : {c : int | c < col || col + width <= c}) : {u : unit | meant g (at { r; c }) = false} = none r c in
    over_window at ground g row (n - 1) col width none; along_window at ground g r col width here
  end
[@@decreases let n : int = n in n]

(* The sum over the plane is that over the window. *)
let (window @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (row : far)
    (n : {n : long | row + n <= 1_000_000_000_000}) (col : far)
    (width : {n : long | col + n <= 1_000_000_000_000})
    (none : ((r : int) -> (c : {c : int | out row n col width r c}) -> {u : unit | meant g (at { r; c }) = false}) @ total) :
    {u : unit | everywhere at ground g = over at ground g row n col width} =
  let north : {n : long | n = row + 1_000_000_000_000} = row + 1_000_000_000_000 in
  let south : {k : long | k = 1_000_000_000_000 - row - n} = 1_000_000_000_000 - row - n in
  let start : {k : far | k = row + n} = row + n in
  let all : {n : long | n = 2_000_000_000_000} = 2_000_000_000_000 in
  let first : {n : far | n = -1_000_000_000_000} = -1_000_000_000_000 in
  let (before @ total) (r : {r : int | 0 <= r && r < north}) (c : {c : int | 0 <= c && c < all}) :
      {u : unit | meant g (at { r = first + r; c = first + c }) = false} =
    out_def row n col width (first + r) (first + c); none (first + r) (first + c) in
  let (after @ total) (r : {r : int | 0 <= r && r < south}) (c : {c : int | 0 <= c && c < all}) :
      {u : unit | meant g (at { r = start + r; c = first + c }) = false} =
    out_def row n col width (start + r) (first + c); none (start + r) (first + c) in
  let (beside @ total) (r : int) (c : {c : int | c < col || col + width <= c}) : {u : unit | meant g (at { r; c }) = false} =
    out_def row n col width r c; none r c in
  everywhere_def at ground g; over_split at ground g first north (n + south) first all;
    over_split at ground g row n south first all;
  over_none at ground g first north first all before; over_none at ground g start south first all after;
    over_window at ground g row n col width beside

(* The sum is 0 when no pixel in it has a weight. *)
let rec (along_zero @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (r : int) (from : int)
    (n : {n : int | 0 <= n})
    (zero : ((p : place) -> {u : unit | weight at ground g p = 0}) @ total) : {u : unit | along at ground g r from n = 0} =
  along_def at ground g r from n; if n = 0 then () else begin along_zero at ground g r from (n - 1) zero; zero { r;
    c = from + (n - 1) } end
[@@decreases let n : int = n in n]

let rec (over_zero @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (g : int) (row : int)
    (n : {n : int | 0 <= n}) (col : int)
    (width : {n : int | 0 <= n}) (zero : ((p : place) -> {u : unit | weight at ground g p = 0}) @ total) :
      {u : unit | over at ground g row n col width = 0} =
  over_def at ground g row n col width;
  if n = 0 then () else begin over_zero at ground g row (n - 1) col width zero;
    along_zero at ground g (row + (n - 1)) col width zero end
[@@decreases let n : int = n in n]

(* {1 The areas of a zone as sums over the plane} *)

let rec (row_area @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (a : Zone.row)
    (g : {g : int | g <> 15}) (r : int)
    (col : int) (n : {n : int | 0 <= n && row_is a at r col n}) :
    {u : unit | Zone.part a (ground r) g n = along at ground g r col n
      && Laws.part_below a (ground r) 15 n = along at ground 15 r col n} =
  Zone.part_def a (ground r) g n; Laws.part_below_def a (ground r) 15 n;
  along_def at ground g r col n; along_def at ground 15 r col n; row_is_def a at r col n;
  if n = 0 then () else begin
    let p = { r; c = col + (n - 1) } in
    weight_def at ground g p; weight_def at ground 15 p; meant_def g (at p); meant_def 15 (at p);
    row_area at ground a g r col (n - 1)
  end
[@@decreases let n : int = n in n]

(* [cells] has the areas of the rows from [row] on. *)
let[@def] rec cells_are (cells : Zone.areas) (ground : (int -> int) @ total) (row : int) (n : int) =
  if 0 < n then Zone.area_at cells (n - 1) = ground (row + (n - 1)) && cells_are cells ground row (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (rows_area @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (z : Zone.rows) (cells : Zone.areas)
    (g : {g : int | g <> 15})
    (row : int) (col : int) (width : {n : int | 0 <= n})
    (n : {n : int | 0 <= n && n <= Iarray.length z && rows_are z at row col width n && cells_are cells ground row n}) :
    {u : unit | Zone.area z cells g n = over at ground g row n col width
      && Laws.below z cells 15 n = over at ground 15 row n col width} =
  Zone.area_def z cells g n; Laws.below_def z cells 15 n; rows_are_def z at row col width n; cells_are_def cells ground row n;
  over_def at ground g row n col width; over_def at ground 15 row n col width;
  if n = 0 then () else begin
    let i = n - 1 in
    rows_area at ground z cells g row col width i;
    Zone.in_row_def z cells g i; Laws.row_below_def z cells 15 i; Outline_map.item_def z i;
    row_area at ground (Iarray.Refined.get z i) g (row + i) col width
  end
[@@decreases let n : int = n in n]

(* When every pixel outside the window has code 15, the areas of the map are those of the plane. *)
let (plane @ total) (at : (place -> int) @ total) (ground : (int -> int) @ total) (z : Zone.rows) (cells : Zone.areas)
    (g : {g : int | g <> 15}) (row : far) (col : far) (width : {n : long | col + n <= 1_000_000_000_000})
    (n : {n : long | n = Iarray.length z && row + n <= 1_000_000_000_000 && rows_are z at row col width n
      && cells_are cells ground row n})
    (outside : ((r : int) -> (c : {c : int | out row n col width r c}) -> {u : unit | at { r; c } = 15}) @ total) :
    {u : unit | Zone.area z cells g n = everywhere at ground g && Laws.below z cells 15 n = everywhere at ground 15} =
  let (no_code @ total) (r : int) (c : {c : int | out row n col width r c}) : {u : unit | meant g (at { r; c }) = false} =
    meant_def g (at { r; c }); outside r c in
  let (none @ total) (r : int) (c : {c : int | out row n col width r c}) : {u : unit | meant 15 (at { r; c }) = false} =
    meant_def 15 (at { r; c }); outside r c in
  rows_area at ground z cells g row col width n; window at ground g row n col width no_code;
    window at ground 15 row n col width none

(* {1 Some place}  Within 10^12 rows and columns of the corner, as in [everywhere]. *)

let[@def] rec in_row (at : (place -> bool) @ total) (r : int) (from : int) (n : int) =
  if 0 < n then at { r; c = from + (n - 1) } || in_row at r from (n - 1) else false
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec in_rows (at : (place -> bool) @ total) (row : int) (n : int) (col : int) (width : int) =
  if 0 < n then in_row at (row + (n - 1)) col width || in_rows at row (n - 1) col width else false
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] some (at : (place -> bool) @ total) =
  in_rows at (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000

let rec (row_has @ total) (at : (place -> bool) @ total) (r : int) (from : int) (n : {n : int | 0 <= n && n <= 2_000_000_000_000})
    (i : {i : int | 0 <= i && i < n && at { r; c = from + i }}) : {u : unit | in_row at r from n} =
  in_row_def at r from n; if i = n - 1 then () else row_has at r from (n - 1) i
[@@decreases let n : int = n in n]

let rec (rows_have @ total) (at : (place -> bool) @ total) (row : int) (n : {n : int | 0 <= n && n <= 2_000_000_000_000})
    (col : int) (width : {n : int | 0 <= n && n <= 2_000_000_000_000}) (i : {i : int | 0 <= i && i < n})
    (j : {j : int | 0 <= j && j < width && at { r = row + i; c = col + j }}) : {u : unit | in_rows at row n col width} =
  in_rows_def at row n col width;
  if i = n - 1 then row_has at (row + (n - 1)) col width j else rows_have at row (n - 1) col width i j
[@@decreases let n : int = n in n]

let rec (row_none @ total) (at : (place -> bool) @ total) (r : int) (from : int) (n : {n : int | 0 <= n
    && n <= 2_000_000_000_000})
    (none : ((p : place) -> {u : unit | at p = false}) @ total) : {u : unit | in_row at r from n = false} =
  in_row_def at r from n; if n = 0 then () else begin none { r; c = from + (n - 1) }; row_none at r from (n - 1) none end
[@@decreases let n : int = n in n]

let rec (rows_none @ total) (at : (place -> bool) @ total) (row : int) (n : {n : int | 0 <= n && n <= 2_000_000_000_000})
    (col : int) (width : {n : int | 0 <= n && n <= 2_000_000_000_000})
    (none : ((p : place) -> {u : unit | at p = false}) @ total) : {u : unit | in_rows at row n col width = false} =
  in_rows_def at row n col width;
  if n = 0 then () else begin row_none at (row + (n - 1)) col width none; rows_none at row (n - 1) col width none end
[@@decreases let n : int = n in n]

(* There is one when a place is one, and none when no place is. *)
let (there_is @ total) (at : (place -> bool) @ total) (p : {p : place | -1_000_000_000_000 <= p.r && p.r < 1_000_000_000_000
      && -1_000_000_000_000 <= p.c && p.c < 1_000_000_000_000 && at p}) : {u : unit | some at} =
  some_def at;
  rows_have at (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000 (p.r + 1_000_000_000_000)
    (p.c + 1_000_000_000_000)

let (there_is_none @ total) (at : (place -> bool) @ total) (none : ((p : place) -> {u : unit | at p = false}) @ total) :
    {u : unit | some at = false} =
  some_def at; rows_none at (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000 none

(* A place of a window with [at], or none. *)
let rec (find_in_row @ total) (at : (place -> bool) @ total) (value : ((p : place) -> {b : bool | b = at p}) @ total) (r : int)
    (from : int) (n : {n : int | 0 <= n && n <= 40_000}) :
    {a : place option | match a with None -> in_row at r from n = false | Some p -> at p} =
  ghost_ (in_row_def at r from n);
  if n = 0 then None else begin
    let p = { r; c = from + (n - 1) } in if value p then Some p else find_in_row at value r from (n - 1)
  end
[@@decreases let n : int = n in n]

let rec (find @ total) (at : (place -> bool) @ total) (value : ((p : place) -> {b : bool | b = at p}) @ total) (row : int)
    (n : {n : int | 0 <= n && n <= 40_000}) (col : int) (width : {n : int | 0 <= n && n <= 40_000}) :
    {a : place option | match a with None -> in_rows at row n col width = false | Some p -> at p} =
  ghost_ (in_rows_def at row n col width);
  if n = 0 then None else match find_in_row at value (row + (n - 1)) col width with
    | Some p -> Some p | None -> find at value row (n - 1) col width
[@@decreases let n : int = n in n]

(* {1 Ground areas}  [cells] has the area of a pixel in square centimetres for each row of the grid from row [first] on. An area
   of 0 is none. *)
type ground = { first : int; cells : Zone.areas }

let[@def] ground_at (g : ground) (r : int) = Zone.area_at g.cells (r - g.first)

(* 1 for a row without an area. *)
let[@def] lacks : ground -> (int -> int) @ total = fun g r -> if 0 < (ground_at g) r then 0 else 1

(* There is an area for each of the [n] rows from [row] on. *)
let[@def] rec has_ground (g : ground) (row : int) (n : int) =
  if 0 < n then (lacks g) (row + (n - 1)) = 0 && has_ground g row (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let rec (row_has_ground @ total) (g : ground) (row : int) (n : {n : int | 0 <= n && has_ground g row n})
    (i : {i : int | 0 <= i && i < n}) : {u : unit | (lacks g) (row + i) = 0} =
  has_ground_def g row n; if i = n - 1 then () else row_has_ground g row (n - 1) i
[@@decreases let n : int = n in n]

(* No pixel that is inside is in a row without an area. *)
let[@def] all_have_ground (at : (place -> int) @ total) (g : ground) = everywhere at (lacks g) 15 = 0

(* This is so when each row of a window has one, and all pixels that are inside are in the window. *)
let (window_has_ground @ total) (at : (place -> int) @ total) (g : ground) (row : int) (n : int) (col : int)
    (width : {w : int | 0 <= n && has_ground g row n})
    (outside : ((r : int) -> (c : {c : int | out row n col width r c}) -> {u : unit | at { r; c } = 15}) @ total) :
      {u : unit | all_have_ground at g} =
  all_have_ground_def at g;
  let ground = lacks g in
  let (zero @ total) (p : place) : {u : unit | weight at ground 15 p = 0} =
    weight_def at ground 15 p; meant_def 15 (at p); out_def row n col width p.r p.c;
    if out row n col width p.r p.c then outside p.r p.c else row_has_ground g row n (p.r - row) in
  everywhere_def at ground 15; over_zero at ground 15 (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000)
    2_000_000_000_000 zero

let rec (cells_place @ total) (cells : Zone.areas) (ground : (int -> int) @ total) (row : int) (n : {n : int | 0 <= n
    && cells_are cells ground row n})
    (i : {i : int | 0 <= i && i < n}) : {u : unit | Zone.area_at cells i = ground (row + i)} =
  cells_are_def cells ground row n; if i = n - 1 then () else cells_place cells ground row (n - 1) i
[@@decreases let n : int = n in n]

let rec (cells_joined @ total) (ground : (int -> int) @ total) (row : int) (a : Zone.areas) (b : Zone.areas)
    (ab : {c : Zone.areas | Iarray.length c = Iarray.length a + Iarray.length b && cells_are a ground row (Iarray.length a)
      && cells_are b ground (row + Iarray.length a) (Iarray.length b)})
    (same : ((i : int) -> {u : unit | Zone.area_at ab i = (if i < Iarray.length a then Zone.area_at a i else Zone.area_at b (i
      - Iarray.length a))}) @ total)
    (n : {n : int | 0 <= n && n <= Iarray.length ab}) : {u : unit | cells_are ab ground row n} =
  cells_are_def ab ground row n;
  if n = 0 then () else begin
    let i = n - 1 in let p = Iarray.length a in
    cells_joined ground row a b ab same i; same i;
    if i < p then cells_place a ground row p i else cells_place b ground (row + p) (Iarray.length b) (i - p)
  end
[@@decreases let n : int = n in n]

(* A list with [ground row], [ground (row + 1)] and so on. *)
let rec cells (ground : (int -> int) @ total) (value : ((r : int) -> {v : Zone.pixel_area | v = ground r}) @ total)
    (row : int) (n : few) :
    {a : Zone.areas | Iarray.length a = n && cells_are a ground row n} =
  if n <= 1 then begin
    let a : Zone.areas = if n = 1 then [: value row :] else [: :] in
    ghost_ (cells_are_def a ground row n; cells_are_def a ground row 0; Zone.area_at_def a 0); a
  end else begin
    let half = Int.Refined.div n 2 in
    let a = cells ground value row half in let b = cells ground value (row + half) (n - half) in
    let ab : Zone.areas = Iarray.append a b in
    ghost_ (let same (i : int) : {u : unit | Zone.area_at ab i = (if i < Iarray.length a then Zone.area_at a i else
      Zone.area_at b (i - Iarray.length a))} =
              Zone.area_at_def ab i; Zone.area_at_def a i; Zone.area_at_def b (i - Iarray.length a) in
            cells_joined ground row a b ab same n);
    ab
  end
[@@decreases let n : int = n in n]

(* The areas of the [n] rows from [row] on. *)
let part_of_ground (g : ground) (row : int) (n : few) : {a : Zone.areas | Iarray.length a = n
    && cells_are a (ground_at g) row n} =
  let at = ground_at g in
  let (value @ total) (r : int) : {v : Zone.pixel_area | v = at r} =
    ghost_ (ground_at_def g r; Zone.area_at_def g.cells (r - g.first));
    let i = r - g.first in if 0 <= i && i < Iarray.length g.cells then Iarray.Refined.get g.cells i else 0 in
  cells at value row n

(* {1 Rasters} *)

(* A raster as it is in its file, with the year that it is of. [bytes] has a byte for each pixel, row by row from the north. *)
type file = { year : int; corner : corner; across : int; down : int; bytes : string }

let[@def] raster_of (f : file) : Outline_map.raster = { across = f.across; down = f.down; bytes = f.bytes }

let[@def] same_units (a : binary) (b : binary) = taken a && taken b && Bigint.equal (units a) (units b)

(* The same number, also when it is written in two ways, such as 1 * 2^1 and 2 * 2^0. *)
let[@def] same_number (a : binary) (b : binary) = (a.m = b.m && a.e = b.e) || same_units a b

(* A year is from 0 to 9999, so that the next one is a larger number. *)
let[@def] good_year (y : int) = 0 <= y && y <= 9999

(* The pixels of the two are in the same places. *)
let[@def] same_grid (a : file) (b : file) =
  same_number a.corner.x b.corner.x && same_number a.corner.y b.corner.y && same_number a.corner.dx b.corner.dx
  && same_number a.corner.dy b.corner.dy && a.across = b.across && a.down = b.down

(* The value of the raster in a place, and 255 beyond it. *)
let[@def] value_of (f : file) (p : place) = Outline_map.value_at (raster_of f) p.r p.c

(* The code of the value for a pixel whose centre is in the outline, and 15 for any other. *)
let[@def] code_of (g : grid) (region : region) (f : file) (p : place) =
  Zone.meaning (belongs g region p.r p.c) (value_of f p)

(* {1 The map of a raster, read by places of the grid} *)

(* [z] is the map of [f] in the window [w] of the outline. *)
let[@def] map_of (g : grid) (region : region) (f : file) (w : Outline_answer.window) (z : Zone.rows) =
  Iarray.length z = w.height && Outline_map.map_right g region (raster_of f) z w.row w.col w.width 0

let[@inline] (look @ total) (g : grid) (region : region) (f : file)
    (w : {w : Outline_answer.window | Outline_answer.window_right g region w})
    (z : {z : Zone.rows | map_of g region f w z}) (p : place) : {v : Zone.code | v = code_of g region f p} =
  ghost_ (map_of_def g region f w z; code_of_def g region f p; value_of_def f p;
          Outline_map.every_pixel g region (raster_of f) w z p.r p.c);
  let v = Outline_map.map_code z w p.r p.c in
  ghost_ (Zone.meaning_def (belongs g region p.r p.c) (value_of f p)); v

(* A map of the raster, for a file with as many bytes as pixels. *)
let map (g : grid) (region : region) (f : {f : file | Outline_map.whole (raster_of f)})
    (w : {w : Outline_answer.window | Outline_answer.window_right g region w}) : {z : Zone.rows | map_of g region f w z} =
  let t : Outline_map.raster = { across = f.across; down = f.down; bytes = f.bytes } in
  ghost_ (raster_of_def f);
  let z = Outline_map.map g region t w in ghost_ (map_of_def g region f w z); z

(* It has the width of the window in each row, and the code of its place in each pixel. *)
let (at_place @ total) (g : grid) (region : region) (f : file) (w : {w : Outline_answer.window | Outline_answer.window_right g
    region w})
    (z : {z : Zone.rows | map_of g region f w z}) (i : {i : int | 0 <= i && i < w.height}) (j : {j : int | 0 <= j
      && j < w.width}) :
    {u : unit | match Outline_map.item z i with
      | Some a -> Iarray.length a = w.width && Zone.pixel a j = code_of g region f { r = w.row + i;
        c = w.col + j } | None -> false} =
  let p = { r = w.row + i; c = w.col + j } in
  map_of_def g region f w z; code_of_def g region f p; value_of_def f p; Outline_answer.window_right_def g region w;
  Outline_map.row_is g region (raster_of f) z w.row w.col w.width 0 i;
  Outline_map.every_pixel g region (raster_of f) w z p.r p.c; Outline_map.map_code_def z w p.r p.c

(* Outside the window no pixel is in the outline. *)
let (beyond @ total) (g : grid) (region : region) (w : {w : Outline_answer.window | Outline_answer.window_right g region w})
    (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | belongs g region r c = false} =
  out_def w.row w.height w.col w.width r c; Outline_window.exact g region w r c; Outline_answer.has_def w r c

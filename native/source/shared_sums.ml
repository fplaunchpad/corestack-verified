(* Sums over pixels. The ground area of a class or of all land is a sum over all pixels of the plane, whatever a pixel
   counts for, and that is the sum over any window that has all pixels that count. *)

(* Row and column of the grid. *)
type place = { r : int; c : int }

(* {1 Definition}  [at] is what a map holds in a place, and [cm2] the area of a pixel of each row. From these two [f] says
   what the pixel counts for. *)
let[@def] value (f : (int -> int -> int) @ total) (at : (place -> int) @ total) (cm2 : (int -> int) @ total) (p : place) =
  f (at p) (cm2 p.r)

(* The [n] places of row [r] from column [from] on. *)
let[@def] rec along (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (r : int) (from : int) (n : int) =
  if 0 < n then along f at cm2 r from (n - 1) + value f at cm2 { r; c = from + (n - 1) } else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The [n] rows from [row] on, each with [width] places from column [col] on. *)
let[@def] rec over (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (row : int) (n : int) (col : int) (width : int) =
  if 0 < n then over f at cm2 row (n - 1) col width + along f at cm2 (row + (n - 1)) col width else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* Every pixel of the grid within 10^12 rows and columns of its corner. An outline that goes further is refused. *)
let[@def] everywhere (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) =
  over f at cm2 (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000

(* The places outside a window. *)
let[@def] out (row : int) (n : int) (col : int) (width : int) (r : int) (c : int) =
  r < row || row + n <= r || c < col || col + width <= c

(* {1 A window with all places that count} *)

type long = {n : int | 0 <= n && n <= 2_000_000_000_000}
type far = {n : int | -1_000_000_000_000 <= n && n <= 1_000_000_000_000}

let rec (along_split @ total) (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (r : int) (from : far) (m : long) (n : long) :
    {u : unit | along f at cm2 r from (m + n) = along f at cm2 r from m + along f at cm2 r (from + m) n} =
  along_def f at cm2 r from (m + n); along_def f at cm2 r (from + m) n;
  if n = 0 then () else along_split f at cm2 r from m (n - 1)
[@@decreases let n : int = n in n]

let rec (over_split @ total) (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (row : far) (m : long) (n : long) (col : int) (width : int) :
    {u : unit | over f at cm2 row (m + n) col width = over f at cm2 row m col width + over f at cm2 (row + m) n col width} =
  over_def f at cm2 row (m + n) col width; over_def f at cm2 (row + m) n col width;
  if n = 0 then () else over_split f at cm2 row m (n - 1) col width
[@@decreases let n : int = n in n]

let rec (along_none @ total) (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (r : int) (from : far) (n : long)
    (none : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | value f at cm2 { r; c = from + i } = 0}) @ total) :
    {u : unit | along f at cm2 r from n = 0} =
  along_def f at cm2 r from n;
  if n = 0 then () else begin
    let k : {k : long | k = n - 1} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | value f at cm2 { r; c = from + i } = 0} = none i in
    along_none f at cm2 r from k fewer; none k
  end
[@@decreases let n : int = n in n]

let rec (over_none @ total) (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (row : far) (n : long) (col : far) (width : long)
    (none : ((i : {i : int | 0 <= i && i < n}) -> (k : {k : int | 0 <= k && k < width}) ->
      {u : unit | value f at cm2 { r = row + i; c = col + k } = 0}) @ total) : {u : unit | over f at cm2 row n col width = 0} =
  over_def f at cm2 row n col width;
  if n = 0 then () else begin
    let k : {k : long | k = n - 1} = n - 1 in let r = row + k in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) (c : {c : int | 0 <= c && c < width}) :
      {u : unit | value f at cm2 { r = row + i; c = col + c } = 0} = none i c in
    let (here @ total) (c : {c : int | 0 <= c && c < width}) : {u : unit | value f at cm2 { r; c = col + c } = 0} = none k c in
    over_none f at cm2 row k col width fewer; along_none f at cm2 r col width here
  end
[@@decreases let n : int = n in n]

let rec (over_window @ total) (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (row : far) (n : {n : long | row + n <= 1_000_000_000_000}) (col : far)
    (width : {n : long | col + n <= 1_000_000_000_000})
    (none : ((r : int) -> (c : {c : int | c < col || col + width <= c}) -> {u : unit | value f at cm2 { r; c } = 0}) @ total) :
    {u : unit | over f at cm2 row n (-1_000_000_000_000) 2_000_000_000_000 = over f at cm2 row n col width} =
  over_def f at cm2 row n (-1_000_000_000_000) 2_000_000_000_000; over_def f at cm2 row n col width;
  if n = 0 then () else begin
    let r = row + (n - 1) in let first : {n : far | n = -1_000_000_000_000} = -1_000_000_000_000 in
    let west : {n : long | n = col + 1_000_000_000_000} = col + 1_000_000_000_000 in
    let east : {n : long | n = 1_000_000_000_000 - col - width} = 1_000_000_000_000 - col - width in
    let start : {n : far | n = col + width} = col + width in
    let (before @ total) (i : {i : int | 0 <= i && i < west}) : {u : unit | value f at cm2 { r; c = first + i } = 0} =
      none r (first + i) in
    let (after @ total) (i : {i : int | 0 <= i && i < east}) : {u : unit | value f at cm2 { r; c = start + i } = 0} =
      none r (start + i) in
    over_window f at cm2 row (n - 1) col width none; along_split f at cm2 r first west (width + east);
    along_split f at cm2 r col width east; along_none f at cm2 r first west before;
    along_none f at cm2 r start east after
  end
[@@decreases let n : int = n in n]

(* The sum over the plane is that over the window. *)
let (window @ total) (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (row : far) (n : {n : long | row + n <= 1_000_000_000_000}) (col : far)
    (width : {n : long | col + n <= 1_000_000_000_000})
    (none : ((r : int) -> (c : {c : int | out row n col width r c}) -> {u : unit | value f at cm2 { r; c } = 0}) @ total) :
    {u : unit | everywhere f at cm2 = over f at cm2 row n col width} =
  let north : {n : long | n = row + 1_000_000_000_000} = row + 1_000_000_000_000 in
  let south : {k : long | k = 1_000_000_000_000 - row - n} = 1_000_000_000_000 - row - n in
  let start : {k : far | k = row + n} = row + n in let first : {n : far | n = -1_000_000_000_000} = -1_000_000_000_000 in
  let all : {n : long | n = 2_000_000_000_000} = 2_000_000_000_000 in
  let (before @ total) (i : {i : int | 0 <= i && i < north}) (k : {k : int | 0 <= k && k < all}) :
      {u : unit | value f at cm2 { r = first + i; c = first + k } = 0} =
    out_def row n col width (first + i) (first + k); none (first + i) (first + k) in
  let (after @ total) (i : {i : int | 0 <= i && i < south}) (k : {k : int | 0 <= k && k < all}) :
      {u : unit | value f at cm2 { r = start + i; c = first + k } = 0} =
    out_def row n col width (start + i) (first + k); none (start + i) (first + k) in
  let (beside @ total) (r : int) (c : {c : int | c < col || col + width <= c}) : {u : unit | value f at cm2 { r; c } = 0} =
    out_def row n col width r c; none r c in
  everywhere_def f at cm2; over_split f at cm2 first north (n + south) first all; over_split f at cm2 row n south first all;
  over_none f at cm2 first north first all before; over_none f at cm2 start south first all after;
  over_window f at cm2 row n col width beside

(* {1 Two sums}  They are equal when each place counts for the same in both. *)

let rec (along_same @ total) (f : (int -> int -> int) @ total) (a : (place -> int) @ total) (b : (place -> int) @ total)
    (x : (int -> int) @ total) (y : (int -> int) @ total) (r : int) (from : int) (n : {n : int | 0 <= n})
    (same : ((p : place) -> {u : unit | value f a x p = value f b y p}) @ total) :
    {u : unit | along f a x r from n = along f b y r from n} =
  along_def f a x r from n; along_def f b y r from n;
  if n = 0 then () else begin along_same f a b x y r from (n - 1) same; same { r; c = from + (n - 1) } end
[@@decreases let n : int = n in n]

let rec (over_same @ total) (f : (int -> int -> int) @ total) (a : (place -> int) @ total) (b : (place -> int) @ total)
    (x : (int -> int) @ total) (y : (int -> int) @ total) (row : int) (n : {n : int | 0 <= n}) (col : int)
    (width : {n : int | 0 <= n}) (same : ((p : place) -> {u : unit | value f a x p = value f b y p}) @ total) :
    {u : unit | over f a x row n col width = over f b y row n col width} =
  over_def f a x row n col width; over_def f b y row n col width;
  if n = 0 then () else begin
    over_same f a b x y row (n - 1) col width same; along_same f a b x y (row + (n - 1)) col width same
  end
[@@decreases let n : int = n in n]

let (everywhere_same @ total) (f : (int -> int -> int) @ total) (a : (place -> int) @ total) (b : (place -> int) @ total)
    (x : (int -> int) @ total) (y : (int -> int) @ total)
    (same : ((p : place) -> {u : unit | value f a x p = value f b y p}) @ total) :
    {u : unit | everywhere f a x = everywhere f b y} =
  everywhere_def f a x; everywhere_def f b y;
  over_same f a b x y (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000 same

(* {1 An area is a number of pixels times their area, row by row}  With nothing lost to the size of a machine number.
   native/source/grounded/lean/Sums.lean has the error of such a sum. *)

(* A place counts for the area of a pixel or for nothing. *)
let[@def] counts (f : (int -> int -> int) @ total) (at : (place -> int) @ total) (cm2 : (int -> int) @ total) (p : place) =
  (f (at p) 1 = 0 && f (at p) (cm2 p.r) = 0) || (f (at p) 1 = 1 && f (at p) (cm2 p.r) = cm2 p.r)

(* The number of places that count among the [n] of row [r] from column [from] on. *)
let[@def] rec number (f : (int -> int -> int) @ total) (at : (place -> int) @ total) (r : int) (from : int) (n : int) =
  if 0 < n then number f at r from (n - 1) + f (at { r; c = from + (n - 1) }) 1 else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

module Sum = struct
  open Bigint
  (* Over [n] rows: the number of pixels times the area of a pixel. *)
  let[@def] rec area (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (row : int) (n : int) (col : int) (width : int) =
    if Stdlib.( < ) 0 n then
      let r = Stdlib.( + ) row (Stdlib.( - ) n 1) in
      area f at cm2 row (Stdlib.( - ) n 1) col width + of_int (number f at r col width) * of_int (cm2 r)
    else 0Z
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]

  (* Over [n] rows: the number of pixels. *)
  let[@def] rec pixels (f : (int -> int -> int) @ total) (at : (place -> int) @ total) (row : int) (n : int) (col : int)
      (width : int) =
    if Stdlib.( < ) 0 n then pixels f at row (Stdlib.( - ) n 1) col width
      + of_int (number f at (Stdlib.( + ) row (Stdlib.( - ) n 1)) col width) else 0Z
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]

  let (more @ total) (k : Bigint.t) (a : Bigint.t) : {u : unit | (k + 1Z) * a = k * a + a && 0Z * a = 0Z} = ()
  let (most @ total) (k : {k : Bigint.t | 0Z <= k && k <= 40_000Z}) (a : {a : Bigint.t | 0Z <= a && a <= 2_000_000_000Z}) :
      {u : unit | 0Z <= k * a && k * a <= 80_000_000_000_000Z} =
    let (split @ total) (k : Bigint.t) (a : Bigint.t) : {u : unit | (40_000Z - k) * a = 40_000Z * a - k * a} = () in
    let (sign @ total) (k : {k : Bigint.t | 0Z <= k}) (a : {a : Bigint.t | 0Z <= a}) : {u : unit | 0Z <= k * a} = () in
    split k a; sign k a; sign (40_000Z - k) a
end

type side = {n : int | 0 <= n && n <= 40_000}

let rec (along_counts @ total) (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (r : int) (from : int) (n : side)
    (bounds : ((r : int) -> {u : unit | 0 <= cm2 r && cm2 r <= 2_000_000_000}) @ total)
    (is : ((p : place) -> {u : unit | counts f at cm2 p}) @ total) :
    {u : unit | 0 <= number f at r from n && number f at r from n <= n
      && Bigint.( = ) (Bigint.of_int (along f at cm2 r from n))
          (Bigint.mul (Bigint.of_int (number f at r from n)) (Bigint.of_int (cm2 r)))} =
  let a = cm2 r in let k = number f at r from (n - 1) in
  along_def f at cm2 r from n; number_def f at r from n; bounds r; Sum.more (Bigint.of_int k) (Bigint.of_int a);
  if n = 0 then () else begin
    let p = { r; c = from + (n - 1) } in along_counts f at cm2 r from (n - 1) bounds is; is p;
    counts_def f at cm2 p; value_def f at cm2 p; Sum.most (Bigint.of_int k) (Bigint.of_int a)
  end
[@@decreases let n : int = n in n]

let rec (over_counts @ total) (f : (int -> int -> int) @ total) (at : (place -> int) @ total)
    (cm2 : (int -> int) @ total) (row : int) (n : side) (col : int) (width : side)
    (bounds : ((r : int) -> {u : unit | 0 <= cm2 r && cm2 r <= 2_000_000_000}) @ total)
    (is : ((p : place) -> {u : unit | counts f at cm2 p}) @ total) :
    {u : unit | Bigint.( = ) (Bigint.of_int (over f at cm2 row n col width)) (Sum.area f at cm2 row n col width)
      && 0 <= over f at cm2 row n col width
      && Bigint.( <= ) (Bigint.of_int (over f at cm2 row n col width)) (Bigint.mul 80_000_000_000_000Z (Bigint.of_int n))
      && Bigint.( <= ) 0Z (Sum.pixels f at row n col width)} =
  over_def f at cm2 row n col width; Sum.area_def f at cm2 row n col width; Sum.pixels_def f at row n col width;
  if n = 0 then () else begin
    let r = row + (n - 1) in
    over_counts f at cm2 row (n - 1) col width bounds is; along_counts f at cm2 r col width bounds is; bounds r;
    Sum.most (Bigint.of_int (number f at r col width)) (Bigint.of_int (cm2 r))
  end
[@@decreases let n : int = n in n]

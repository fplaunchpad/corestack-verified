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

(* [a * b + c] without a bound. *)
let[@def transparent] product (a : int) (b : int) (c : int) =
  Bigint.add (Bigint.mul (Bigint.of_int a) (Bigint.of_int b)) (Bigint.of_int c)

(* It has as many bytes as pixels, and at most a thousand million rows and columns. *)
let[@def] whole (t : raster) =
  0 <= t.across && t.across <= 1_000_000_000 && 0 <= t.down && t.down <= 1_000_000_000
  && Bigint.( = ) (Bigint.of_int (size t.bytes)) (product t.down t.across 0)

type whole_raster = {t : raster | whole t}

(* The place in the file of the first pixel of row [r]. *)
let[@def] start (t : raster) (r : int) =
  match Bigint.to_int_opt (product r t.across 0) with Some i -> i | None -> -1

(* The value of a pixel, and 255 for one beyond the raster. *)
let[@def] value_at (t : raster) (r : int) (c : int) =
  let i = start t r + c in
  if 0 <= r && r < t.down && 0 <= c && c < t.across && 0 <= i && i < size t.bytes then
    let i : {i : int | 0 <= i && i < size t.bytes} = i in
    code (byte t.bytes i)
  else 255

let (raster @ total) (across : int) (down : int) (bytes : string) :
    {o : whole_raster option | let t = { across; down; bytes } in match o with Some u -> (let u : raster = u in u === t) | None -> whole t = false} =
  let t = { across; down; bytes } in if whole t then Some t else None

(* The same value, with [start t r] worked out before. *)
let[@inline] (value @ total) (t : raster) (r : int) (first : {i : int | i = start t r}) (c : int) : {v : int | v = value_at t r c} =
  let i = first + c in
  ghost_ (value_at_def t r c);
  if 0 <= r && r < t.down && 0 <= c && c < t.across && 0 <= i && i < size t.bytes then
    let i : {i : int | 0 <= i && i < size t.bytes} = i in
    code (byte t.bytes i)
  else 255

(* Every byte of the file is the value of a pixel of the raster. Its place divided by the number
   of columns gives the row, and what is left over the column. *)
let (byte_order @ total) (t : whole_raster) (i : {i : int | 0 <= i && i < size t.bytes}) :
    {p : int * int | let (r, c) = p in 0 <= r && r < t.down && 0 <= c && c < t.across
      && Bigint.of_int i = product r t.across c && value_at t r c = code (byte t.bytes i)} =
  let n = Bigint.of_int i in
  ghost_ (whole_def t; Outline_laws.signs (Bigint.of_int t.down) (Bigint.of_int t.across));
  let a : positive = Bigint.of_int t.across in
  let q, m = Outline_index.divided n a in
  match Bigint.to_int_opt q, Bigint.to_int_opt m with
  | Some r, Some c ->
    ghost_ (Outline_laws.fewer q a m (Bigint.of_int t.down); value_at_def t r c; start_def t r); (r, c)
  | _ -> (let _never : {u : unit | false} = () in (0, 0))

(* And every pixel of the raster has a byte. *)
let (byte_of @ total) (t : whole_raster) (r : {r : int | 0 <= r && r < t.down}) (c : {c : int | 0 <= c && c < t.across}) :
    {i : int | 0 <= i && i < size t.bytes && Bigint.of_int i = product r t.across c} =
  ghost_ (whole_def t; Outline_laws.fewer (Bigint.of_int r) (Bigint.of_int t.across) (Bigint.of_int c) (Bigint.of_int t.down); start_def t r); start t r + c

(* A pixel beyond one of the four sides has no data. *)
let (beyond @ total) (t : raster) (r : int) (c : {c : int | r < 0 || t.down <= r || c < 0 || t.across <= c}) (inside : bool) :
    {u : unit | Zone.meaning inside (value_at t r c) = (if inside then 14 else 15)} =
  value_at_def t r c; Zone.meaning_def inside (value_at t r c)

(* {1 A right map} *)

(* The pixels of [a] from pixel [i] on are those of row [r], with pixel 0 in column [col]. *)
let[@def] rec cells_right (g : grid) (region : region) (t : raster) (a : Zone.row) (r : int) (col : int) (i : int) =
  if 0 <= i && i < Iarray.length a then
    Zone.pixel a i = Zone.meaning (belongs g region r (col + i)) (value_at t r (col + i))
    && cells_right g region t a r col (i + 1)
  else true
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length a then Iarray.length a - i else 0]

let[@def] item (a : ('a : immutable_data) iarray) (i : int) : 'a option =
  if 0 <= i && i < Iarray.length a then
    let j : {i : int | 0 <= i && i < Iarray.length a} = i in Some (Iarray.Refined.get a j)
  else None

(* The rows of [z] from row [i] on have [width] pixels each, and are those of the grid, with
   row 0 in row [row]. *)
let[@def] rec map_right (g : grid) (region : region) (t : raster) (z : Zone.rows) (row : int) (col : int) (width : int) (i : int) =
  if 0 <= i && i < Iarray.length z then
    (match item z i with
     | Some a -> Iarray.length a = width && cells_right g region t a (row + i) col 0
     | None -> false)
    && map_right g region t z row col width (i + 1)
  else true
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length z then Iarray.length z - i else 0]

(* {1 The codes of a row, as a list} *)

(* The codes of the [n] pixels of row [r] from column [c] on. *)
let[@def] rec codes_right (g : grid) (region : region) (t : raster) (l : Zone.code list) (r : int) (c : int) (n : int) =
  match l with
  | [] -> n = 0
  | v :: rest -> 0 < n && v = Zone.meaning (belongs g region r c) (value_at t r c) && codes_right g region t rest r (c + 1) (n - 1)

(* A span that begins at column [col + n] or further east has none of the [n] columns from [col]. *)
let rec (passed @ total) (g : grid) (region : region) (p : span) (s : spans) (r : int) (col : near)
    (n : {n : size | col + n <= p.from}) :
    {u : unit | row_right g region (p :: s) r col n = row_right g region s r col n} =
  row_right_def g region s r col n; row_right_def g region (p :: s) r col n; member_def (p :: s) (col + (n - 1));
  if n = 0 then () else passed g region p s r col (n - 1)
[@@decreases let n : int = n in n]

let[@def] begins_before (s : spans) (c : int) = match s with [] -> true | p :: _ -> p.from < c

(* Goes from the east to the west, through the spans as well. [l] has the [m] codes further east. *)
let rec (paint @ total) (g : grid) (region : region) (t : raster) (s : spans) (r : int) (first : {i : int | i = start t r}) (col : near)
    (upto : {n : int | n <= 1_000_000_000_000})
    (n : {n : size | col + n <= 1_000_000_000_000 && row_right g region s r col n && in_order s col upto && begins_before s (col + n)})
    (m : {m : size | n + m <= 40_000}) (l : {l : Zone.code list | codes_right g region t l r (col + n) m}) :
    {l : Zone.code list | codes_right g region t l r col (n + m)} =
  if n = 0 then l
  else begin
    let c = col + (n - 1) in
    ghost_ (row_right_def g region s r col n; in_order_def s col upto; member_def s c; begins_before_def s (col + n); begins_before_def s c);
    let inside = match s with [] -> false | p :: _ -> c < p.upto in
    ghost_ (match s with [] -> () | p :: rest -> Outline_window.none_from rest col (p.from - 1) c);
    let v = Kernel.code inside (value t r first c) in
    let more : Zone.code list = v :: l in
    ghost_ (codes_right_def g region t more r c (m + 1));
    match s with
    | p :: rest when p.from = c ->
      ghost_ (passed g region p rest r col (n - 1); in_order_def rest col (p.from - 1); begins_before_def rest c);
      paint g region t rest r first col (p.from - 1) (n - 1) (m + 1) more
    | _ -> paint g region t s r first col upto (n - 1) (m + 1) more
  end
[@@decreases let n : int = n in n]

(* {1 Copying to arrays} *)

(* The items of [a] from item [i] on, and then [rest]. *)
let[@def] rec put (a : ('a : immutable_data) iarray) (i : int) (rest : 'a list) : 'a list =
  if 0 <= i && i < Iarray.length a then
    let j : {i : int | 0 <= i && i < Iarray.length a} = i in Iarray.Refined.get a j :: put a (i + 1) rest
  else rest
[@@decreases let i : int = i in if 0 <= i && i < Iarray.length a then Iarray.length a - i else 0]

let rec (put_joined @ total) (a : {a : ('a : immutable_data) iarray | true}) (b : {b : 'a iarray | true})
    (ab : {ab : 'a iarray | Iarray.length ab = Iarray.length a + Iarray.length b && Iarray.length a <= 40_000 && Iarray.length b <= 40_000})
    (same : ((i : int) -> {u : unit | item ab i === (if i < Iarray.length a then item a i else item b (i - Iarray.length a))}) @ total)
    (rest : 'a list) (i : {i : int | 0 <= i && i <= Iarray.length ab}) :
    {u : unit | put ab i rest === (if i < Iarray.length a then put a i (put b 0 rest) else put b (i - Iarray.length a) rest)} =
  let more = put b 0 rest in
  put_def ab i rest; put_def a i more; put_def a (i + 1) more; put_def b (i - Iarray.length a) rest; same i;
  item_def ab i; item_def a i; item_def b (i - Iarray.length a);
  if i < Iarray.length ab then put_joined a b ab same rest (i + 1) else ()
[@@decreases let i : int = i in Iarray.length ab - i]

(* The first [n] items of a list, or all when it has fewer, and the others. *)
let rec copy (l : ('a : immutable_data) list) (n : size) :
    {o : 'a iarray * 'a list | let (a, rest) = o in l === put a 0 rest && Iarray.length a <= n && (Iarray.length a = n || rest === [])} =
  if n <= 1 then
    match l with
    | v :: rest when n = 1 ->
      let a : 'a iarray = [: v :] in ghost_ (put_def a 0 rest; put_def a 1 rest); (a, rest)
    | _ -> let a : 'a iarray = [: :] in ghost_ (put_def a 0 l); (a, l)
  else begin
    let half = Int.Refined.div n 2 in
    let a, more = copy l half in
    let b, rest = copy more (n - half) in
    let ab = Iarray.append a b in
    ghost_ (let same (i : int) : {u : unit | item ab i === (if i < Iarray.length a then item a i else item b (i - Iarray.length a))} =
              item_def ab i; item_def a i; item_def b (i - Iarray.length a) in
            put_joined a b ab same rest 0; put_def a 0 more; put_def b 0 rest);
    (ab, rest)
  end
[@@decreases let n : int = n in n]

let rec (row_copied @ total) (g : grid) (region : region) (t : raster) (a : {a : Zone.row | true}) (rest : Zone.code list) (r : int)
    (col : near) (width : {w : size | Iarray.length a = w || (Iarray.length a <= w && rest === [])})
    (i : {i : int | 0 <= i && i <= Iarray.length a}) :
    {u : unit | codes_right g region t (put a i rest) r (col + i) (width - i) = false
      || (Iarray.length a = width && cells_right g region t a r col i)} =
  let codes : Zone.code iarray = a in
  put_def codes i rest; codes_right_def g region t (put a i rest) r (col + i) (width - i); cells_right_def g region t a r col i;
  Zone.pixel_def a i;
  if i < Iarray.length a then row_copied g region t a rest r col width (i + 1) else ()
[@@decreases let i : int = i in Iarray.length a - i]

(* {1 The map} *)

let[@def] rec lines_right (g : grid) (region : region) (t : raster) (l : Zone.row list) (row : int) (col : int) (width : int) (n : int) =
  match l with
  | [] -> n = 0
  | a :: rest -> 0 < n && Iarray.length a = width && cells_right g region t a row col 0
    && lines_right g region t rest (row + 1) col width (n - 1)

let rec lines (g : grid) (region : region) (t : raster) (row : near) (col : near)
    (width : {w : size | col + w <= 999_999_999_999}) (n : {n : size | row + n <= 999_999_999_999})
    (rows : {rows : spans list | rows_right g region rows row col n width}) :
    {l : Zone.row list | lines_right g region t l row col width n} =
  ghost_ (rows_right_def g region rows row col n width);
  match rows with
  | [] -> let none : Zone.row list = [] in ghost_ (lines_right_def g region t none row col width n); none
  | s :: more ->
    let none : Zone.code list = [] in
    ghost_ (codes_right_def g region t none row (col + width) 0; begins_before_def s (col + width); in_order_def s col (col + width));
    let codes = paint g region t s row (start t row) col (col + width) width 0 none in
    let codes_array, rest = copy codes width in
    let a : Zone.row = codes_array in
    ghost_ (row_copied g region t a rest row col width 0);
    let l : Zone.row list = a :: lines g region t (row + 1) col width (n - 1) more in
    ghost_ (lines_right_def g region t l row col width n); l

let rec (map_copied @ total) (g : grid) (region : region) (t : raster) (z : {z : Zone.rows | true}) (rest : Zone.row list)
    (row : near) (col : near) (width : int) (n : {n : size | Iarray.length z = n || (Iarray.length z <= n && rest === [])})
    (i : {i : int | 0 <= i && i <= Iarray.length z}) :
    {u : unit | lines_right g region t (put z i rest) (row + i) col width (n - i) = false
      || (Iarray.length z = n && map_right g region t z row col width i)} =
  let rows : Zone.row iarray = z in
  put_def rows i rest; lines_right_def g region t (put z i rest) (row + i) col width (n - i); map_right_def g region t z row col width i;
  item_def rows i;
  if i < Iarray.length z then map_copied g region t z rest row col width n (i + 1) else ()
[@@decreases let i : int = i in Iarray.length z - i]

(* The map of a window: as many rows as the window has, each as wide as the window, with
   the code that [Zone.meaning] gives for the value of the raster in the same place. *)
let map (g : grid) (region : region) (t : whole_raster) (w : {w : window | window_right g region w}) :
    {z : Zone.rows | Iarray.length z = w.height && map_right g region t z w.row w.col w.width 0} =
  ghost_ (window_right_def g region w);
  let rows, rest = copy (lines g region t w.row w.col w.width w.height w.rows) w.height in
  let z : Zone.rows = rows in
  ghost_ (map_copied g region t z rest w.row w.col w.width w.height 0);
  z

(* {1 What a map says about each pixel} *)

let rec (cell_is @ total) (g : grid) (region : region) (t : raster) (a : Zone.row) (r : int) (col : near)
    (i : {i : int | 0 <= i}) (k : {k : int | i <= k && k < Iarray.length a}) :
    {u : unit | cells_right g region t a r col i = false
      || Zone.pixel a k = Zone.meaning (belongs g region r (col + k)) (value_at t r (col + k))} =
  cells_right_def g region t a r col i;
  if k = i then () else cell_is g region t a r col (i + 1) k
[@@decreases let i : int = i in k - i]

let rec (row_is @ total) (g : grid) (region : region) (t : raster) (z : Zone.rows) (row : near) (col : int) (width : int)
    (i : {i : int | 0 <= i}) (k : {k : int | i <= k && k < Iarray.length z}) :
    {u : unit | map_right g region t z row col width i = false
      || (match item z k with
          | Some a -> Iarray.length a = width && cells_right g region t a (row + k) col 0
          | None -> false)} =
  map_right_def g region t z row col width i;
  if k = i then () else row_is g region t z row col width (i + 1) k
[@@decreases let i : int = i in k - i]

(* The code of the map for row [r] and column [c] of the grid, and 15 outside the map. *)
let[@def] map_code (z : Zone.rows) (w : window) (r : int) (c : int) =
  if w.row <= r && r < w.row + w.height && w.col <= c && c < w.col + w.width then
    match item z (r - w.row) with Some a -> Zone.pixel a (c - w.col) | None -> 15
  else 15

(* For every row and column of the grid: the code of the value there when the pixel
   belongs to the outline, and 15 when it does not, also beyond the map. *)
let (every_pixel @ total) (g : grid) (region : region) (t : raster) (w : {w : window | window_right g region w})
    (z : {z : Zone.rows | Iarray.length z = w.height && map_right g region t z w.row w.col w.width 0}) (r : int) (c : int) :
    {u : unit | map_code z w r c = Zone.meaning (belongs g region r c) (value_at t r c)} =
  map_code_def z w r c; window_right_def g region w; Zone.meaning_def (belongs g region r c) (value_at t r c);
  if w.row <= r && r < w.row + w.height && w.col <= c && c < w.col + w.width then begin
    row_is g region t z w.row w.col w.width 0 (r - w.row);
    match item z (r - w.row) with
    | Some a -> cell_is g region t a r w.col 0 (c - w.col)
    | None -> ()
  end else begin Outline_window.exact g region w r c; has_def w r c end

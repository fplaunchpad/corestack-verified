(* The code that reads the question of a file, the string [s]: each function of read_spec.ml with the numbers taken from the string. *)
open Bytes_spec
open Form_spec
open Read_spec
module View = Vox_string_view

let[@inline] (at_of @ total) (s : string) (i : int) : {v : int | v = at (View.contents s) i} =
  ghost_ (at_def (View.contents s) i; Vox_iarray.at_outside (View.contents s) i);
  if 0 <= i && i < View.length s then (let v = Maps_spec.code_of (View.get s i) in if 0 <= v && v < 256 then v else 0) else -1
let (eight_of @ total) (s : string) (i : int) : {v : int | v = eight (View.contents s) i} =
  ghost_ (eight_def (View.contents s) i);
  let top = at_of s (i + 7) in
  if 64 <= top && top < 128 then largest
  else if 128 <= top && top < 192 then lowest
  else at_of s i + 256 * at_of s (i + 1) + 65_536 * at_of s (i + 2) + 16_777_216 * at_of s (i + 3)
    + 4_294_967_296 * at_of s (i + 4) + 1_099_511_627_776 * at_of s (i + 5) + 281_474_976_710_656 * at_of s (i + 6)
    + 72_057_594_037_927_936 * (if top < 128 then top else top - 256)
let (count_of @ total) (s : string) : {n : int | n = count (View.contents s)} = ghost_ (count_def (View.contents s)); Int.Refined.div (View.length s) 8
let (number_of @ total) (s : string) (k : int) : {v : int | v = number (View.contents s) k} =
  ghost_ (number_def (View.contents s) k); if 0 <= k && k < count_of s then eight_of s (8 * k) else 0

let rec (chars_of @ total) (s : string) (k : int) (n : int) : {r : int list got | r === chars (View.contents s) k n} =
  ghost_ (chars_def (View.contents s) k n);
  if n <= 0 then Got ([], k) else if k < 0 || count_of s <= k then Not
  else match chars_of s (k + 1) (n - 1) with Not -> Not | Got (l, j) -> Got (number_of s k :: l, j)
[@@decreases let n : int = n in if 0 < n then n else 0]
let (row_of @ total) (s : string) (k : int) : {r : row got | r === row (View.contents s) k} =
  ghost_ (row_def (View.contents s) k);
  if k < 0 || count_of s <= k then Not
  else let n = number_of s k in if n = -1 then Got (None, k + 1) else if n < 0 then Not else match chars_of s (k + 1) n with Not -> Not | Got (l, j) -> Got (Some l, j)
let rec (rows_of @ total) (s : string) (k : int) (n : int) : {r : row list got | r === rows (View.contents s) k n} =
  ghost_ (rows_def (View.contents s) k n);
  if n <= 0 then Got ([], k) else match row_of s k with Not -> Not | Got (r, i) -> (match rows_of s i (n - 1) with Not -> Not | Got (l, j) -> Got (r :: l, j))
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (corners_of @ total) (s : string) (k : int) (n : int) : {r : corner list got | r === corners (View.contents s) k n} =
  ghost_ (corners_def (View.contents s) k n);
  if n <= 0 then Got ([], k) else if k < 0 || count_of s - 1 <= k then Not
  else match corners_of s (k + 2) (n - 1) with Not -> Not | Got (l, j) -> Got ({ x = number_of s k; y = number_of s (k + 1) } :: l, j)
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (rings_of @ total) (s : string) (k : int) (n : int) : {r : corner list list got | r === rings (View.contents s) k n} =
  ghost_ (rings_def (View.contents s) k n);
  if n <= 0 then Got ([], k) else if k < 0 || count_of s <= k || number_of s k < 0 then Not
  else match corners_of s (k + 1) (number_of s k) with Not -> Not | Got (r, i) -> (match rings_of s i (n - 1) with Not -> Not | Got (l, j) -> Got (r :: l, j))
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (parts_of @ total) (s : string) (k : int) (n : int) : {r : outline got | r === parts (View.contents s) k n} =
  ghost_ (parts_def (View.contents s) k n);
  if n <= 0 then Got ([], k) else if k < 0 || count_of s <= k || number_of s k < 0 then Not
  else match rings_of s (k + 1) (number_of s k) with Not -> Not | Got (p, i) -> (match parts_of s i (n - 1) with Not -> Not | Got (l, j) -> Got (p :: l, j))
[@@decreases let n : int = n in if 0 < n then n else 0]
let (number_at_of @ total) (s : string) (k : int) : {r : int option got | r === number_at (View.contents s) k} =
  ghost_ (number_at_def (View.contents s) k);
  if k < 0 || count_of s <= k then Not else if number_of s k = 0 then Got (None, k + 1)
  else if number_of s k = 1 && k < count_of s - 1 then Got (Some (number_of s (k + 1)), k + 2) else Not
let (place_at_of @ total) (s : string) (k : int) : {r : place got | r === place_at (View.contents s) k} =
  ghost_ (place_at_def (View.contents s) k);
  if k < 0 || count_of s <= k then Not else if number_of s k = 0 then Got (Nowhere, k + 1)
  else if number_of s k = 1 then (if k < count_of s - 2 then Got (At { x = number_of s (k + 1); y = number_of s (k + 2) }, k + 3) else Not)
  else if number_of s k = 2 && k < count_of s - 1 && 0 <= number_of s (k + 1) then (match parts_of s (k + 2) (number_of s (k + 1)) with Not -> Not | Got (o, j) -> Got (Shape o, j))
  else Not
let (line_at_of @ total) (s : string) (k : int) : {r : line got | r === line_at (View.contents s) k} =
  ghost_ (line_at_def (View.contents s) k);
  match number_at_of s k with
  | Not -> Not
  | Got (number_, i) ->
    if i < 0 || count_of s <= i || number_of s i < 0 then Not
    else match rows_of s (i + 1) (number_of s i) with
      | Not -> Not
      | Got (r, j) -> (match place_at_of s j with Not -> Not | Got (place, m) -> Got ({ number = number_; rows = r; place }, m))
let rec (lines_of @ total) (s : string) (k : int) (n : int) : {r : line list got | r === lines (View.contents s) k n} =
  ghost_ (lines_def (View.contents s) k n);
  if n <= 0 then Got ([], k) else match line_at_of s k with Not -> Not | Got (h, i) -> (match lines_of s i (n - 1) with Not -> Not | Got (l, j) -> Got (h :: l, j))
[@@decreases let n : int = n in if 0 < n then n else 0]
let (list_at_of @ total) (s : string) (k : int) : {r : line list got | r === list_at (View.contents s) k} =
  ghost_ (list_at_def (View.contents s) k);
  if k < 0 || count_of s <= k || number_of s k < 0 then Not else lines_of s (k + 1) (number_of s k)
let (read_of @ total) (s : string) : {r : question option | r === read (View.contents s)} =
  ghost_ (read_def (View.contents s));
  if count_of s < 5 || number_of s 4 < 0 || View.length s <> 8 * count_of s then None
  else match rows_of s 5 (number_of s 4) with
    | Not -> None
    | Got (asked, i) ->
      (match list_at_of s i with
       | Not -> None
       | Got (one, j) ->
         (match list_at_of s j with
          | Not -> None
          | Got (two, m) ->
            if m <> count_of s then None
            else Some { section = number_of s 0; a = number_of s 1; b = number_of s 2; c = number_of s 3; asked; one; two }))

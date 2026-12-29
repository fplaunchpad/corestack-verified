(* The question of a file, read from its front. Each function begins at number [k] and says at which number the next thing begins. *)
open Bytes_spec
open Form_spec

type 'a got = Not | Got of 'a * int

let[@def] rec chars (b : bytes) (k : int) (n : int) : int list got =
  if n <= 0 then Got ([], k) else if k < 0 || count b <= k then Not
  else match chars b (k + 1) (n - 1) with Not -> Not | Got (l, j) -> Got (number b k :: l, j)
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] row (b : bytes) (k : int) : row got =
  if k < 0 || count b <= k then Not
  else let n = number b k in if n = -1 then Got (None, k + 1) else if n < 0 then Not else match chars b (k + 1) n with Not -> Not | Got (l, j) -> Got (Some l, j)
let[@def] rec rows (b : bytes) (k : int) (n : int) : row list got =
  if n <= 0 then Got ([], k) else match row b k with Not -> Not | Got (r, i) -> (match rows b i (n - 1) with Not -> Not | Got (l, j) -> Got (r :: l, j))
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec corners (b : bytes) (k : int) (n : int) : corner list got =
  if n <= 0 then Got ([], k) else if k < 0 || count b - 1 <= k then Not
  else match corners b (k + 2) (n - 1) with Not -> Not | Got (l, j) -> Got ({ x = number b k; y = number b (k + 1) } :: l, j)
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec rings (b : bytes) (k : int) (n : int) : corner list list got =
  if n <= 0 then Got ([], k) else if k < 0 || count b <= k || number b k < 0 then Not
  else match corners b (k + 1) (number b k) with Not -> Not | Got (r, i) -> (match rings b i (n - 1) with Not -> Not | Got (l, j) -> Got (r :: l, j))
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec parts (b : bytes) (k : int) (n : int) : outline got =
  if n <= 0 then Got ([], k) else if k < 0 || count b <= k || number b k < 0 then Not
  else match rings b (k + 1) (number b k) with Not -> Not | Got (p, i) -> (match parts b i (n - 1) with Not -> Not | Got (l, j) -> Got (p :: l, j))
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] number_at (b : bytes) (k : int) : int option got =
  if k < 0 || count b <= k then Not else if number b k = 0 then Got (None, k + 1)
  else if number b k = 1 && k < count b - 1 then Got (Some (number b (k + 1)), k + 2) else Not
let[@def] place_at (b : bytes) (k : int) : place got =
  if k < 0 || count b <= k then Not else if number b k = 0 then Got (Nowhere, k + 1)
  else if number b k = 1 then (if k < count b - 2 then Got (At { x = number b (k + 1); y = number b (k + 2) }, k + 3) else Not)
  else if number b k = 2 && k < count b - 1 && 0 <= number b (k + 1) then (match parts b (k + 2) (number b (k + 1)) with Not -> Not | Got (o, j) -> Got (Shape o, j))
  else Not
let[@def] line_at (b : bytes) (k : int) : line got =
  match number_at b k with
  | Not -> Not
  | Got (number_, i) ->
    if i < 0 || count b <= i || number b i < 0 then Not
    else match rows b (i + 1) (number b i) with
      | Not -> Not
      | Got (r, j) -> (match place_at b j with Not -> Not | Got (place, m) -> Got ({ number = number_; rows = r; place }, m))
let[@def] rec lines (b : bytes) (k : int) (n : int) : line list got =
  if n <= 0 then Got ([], k) else match line_at b k with Not -> Not | Got (h, i) -> (match lines b i (n - 1) with Not -> Not | Got (l, j) -> Got (h :: l, j))
[@@decreases let n : int = n in if 0 < n then n else 0]
(* A list with its count in front. *)
let[@def] list_at (b : bytes) (k : int) : line list got = if k < 0 || count b <= k || number b k < 0 then Not else lines b (k + 1) (number b k)

let[@def] read (b : bytes) : question option =
  if count b < 5 || number b 4 < 0 || Iarray.length b <> 8 * count b then None
  else match rows b 5 (number b 4) with
    | Not -> None
    | Got (asked, i) ->
      (match list_at b i with
       | Not -> None
       | Got (one, j) ->
         (match list_at b j with
          | Not -> None
          | Got (two, m) ->
            if m <> count b then None
            else Some { section = number b 0; a = number b 1; b = number b 2; c = number b 3; asked; one; two }))

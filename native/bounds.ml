(* Vox checks these contracts at compile time. The wrappers validate file input. *)
let (tile_end @ total) (width : {w : int | w > 0})
    (start : {s : int | 0 <= s && s < width})
    (size : {n : int | n > 0})
    : {e : int | start < e && e <= width &&
        e - start <= size && (e = width || e - start = size)} =
  if size <= width - start then start + size else width

let tile width start size =
  if width <= 0 || start < 0 || start >= width || size <= 0 then
    invalid_arg "tile bounds"
  else tile_end width start size

let (span_end @ total) (length : {x : int | x >= 0})
    (offset : {x : int | x >= 0 && x <= length})
    (count : {x : int | x >= 0 && x <= length - offset}) :
    {e : int | offset <= e && e <= length && e - offset = count} =
  offset + count

let span length offset count =
  if length < 0 || offset < 0 || offset > length || count < 0 ||
     count > length - offset then invalid_arg "invalid TIFF byte range"
  else span_end length offset count

let (categories @ total) (code : {x : int | 0 <= x && x <= 13 || x = 255}) :
    {r : int | 0 <= r && r <= 3 &&
      (r = 0 || (8 <= code && code <= 11)) &&
      (r <> 0 || code < 8 || code > 11) &&
      (r <> 3 || code = 11) && (r <> 2 || code = 10) &&
      (r <> 1 || code = 8 || code = 9)} =
  if code = 8 || code = 9 then 1 else if code = 10 then 2
  else if code = 11 then 3 else 0

let weight code =
  if code < 0 || (code > 13 && code <> 255) then invalid_arg "unknown class"
  else categories code

let (remaining @ total) (total : {n : int | n >= 0})
    (missing : {m : int | m >= 0 && m <= total}) :
    {r : int | r >= 0 && r <= total && r + missing = total} =
  total - missing

let valid total missing =
  if total < 0 || missing < 0 || missing > total then invalid_arg "missing count"
  else remaining total missing

(* The witness is rechecked for each row. No product of unchecked
   dimensions occurs in this offset calculation. *)
let (within_row @ total) (length : {l : int | l > 0})
    (base : {b : int | 0 <= b && b < length})
    (width : {w : int | w > 0 && w <= length - base})
    (col : {c : int | 0 <= c && c < width}) :
    {i : int | base <= i && i < length && i - base = col} =
  base + col

let index length base width col =
  if length <= 0 || base < 0 || base >= length || width <= 0 ||
     width > length - base || col < 0 || col >= width then invalid_arg "row"
  else within_row length base width col

(* If at most 3 units can be added per history, guard the accumulator
   before adding. This property concerns machine arithmetic. *)
let (add_weight @ total) (n : {x : int | 0 <= x && x <= 4611686018427387900})
    (w : {x : int | 0 <= x && x <= 3}) :
    {m : int | n <= m && m - n = w && m <= 4611686018427387903} =
  n + w

let accumulate n w =
  if n < 0 || n > 4611686018427387900 || w < 0 || w > 3 then invalid_arg "weight"
  else add_weight n w

(* One axis. Each finite float is split into two integer words by the
   adapter. This contract requires identity of every supplied component. *)
let (aligned_axis @ total) (n : int) (o1 : int) (o2 : int) (s1 : int) (s2 : int)
    (m : int) (p1 : int) (p2 : int) (t1 : int) (t2 : int) :
    {ok : bool | ok = (n = m && o1 = p1 && o2 = p2 && s1 = t1 && s2 = t2)} =
  n = m && o1 = p1 && o2 = p2 && s1 = t1 && s2 = t2

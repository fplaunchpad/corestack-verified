(* `pet of a month` of rule_11.md a second time: where the pixel is, which stored numbers are its four cells, which images count for a window, and what its figure is. Of the
   definition only the types of the question and the bounds of the column are used. How many days of an image count is said by the second statement of native/images. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Asked_spec
open Pet_asked
open Line_plain

(* {1 The place}  In parts of [under] for a point, and in halves of them for a cell of a grid: its centre is half a cell from each of its sides. *)

let[@def] pixel (s : spot) : Bounds_spec.site =
  match s with
  | Point (x, y, under) -> { Bounds_spec.x; y; under }
  | Grid (west, north, size, under, column, row) ->
    { Bounds_spec.x = 2Z * (west + column * size) + size; y = 2Z * (north - row * size) - size; under = under + under }
let[@def] beside (low : t) (v : t) (high : t) (whole : t) : bool = v < low * whole || high * whole < v
let[@def] bad_spot (s : spot) : bool =
  let p = pixel s in
  (match s with
    | Point (_, _, under) -> outside 1Z under 1_000_000_000_000_000_000Z
    | Grid (_, _, size, under, column, row) ->
      outside 1Z size 1_000_000_000_000_000_000Z || outside 1Z under 1_000_000_000_000_000_000Z || outside 0Z column 10_000_000Z || outside 0Z row 10_000_000Z)
  || beside (-180Z) p.Bounds_spec.x 180Z p.Bounds_spec.under || beside (-60Z) p.Bounds_spec.y 60Z p.Bounds_spec.under

(* {1 The cells}  The numbers of an image go from cell to cell to the east, and from the end of a row to the beginning of the next one. *)

let[@def] rec number_of (b : block) (l : t option list) (at_column : t) (at_row : t) (column : t) (row : t) : t option =
  match l with
  | [] -> None
  | v :: r ->
    if at_column = column && at_row = row then v
    else if at_column + 1Z = b.first_column + b.width then number_of b r b.first_column (at_row + 1Z) column row
    else number_of b r (at_column + 1Z) at_row column row
let[@def] is_there (b : block) (column : t) (row : t) : bool = not (outside b.first_column column (b.first_column + b.width - 1Z)) && not (outside b.first_row row (b.first_row + b.height - 1Z))
let[@def] bad_block (b : block) : bool =
  outside 1Z b.width 400Z || outside 1Z b.height 400Z || outside 0Z b.first_column (86_400Z - b.width) || outside 0Z b.first_row (43_200Z - b.height)
(* The stored number of a cell, when it is there and from [lo] to [hi]. *)
let[@def] valid_at (c : pet) (l : t option list) (column : t) (row : t) : t option =
  if not (is_there c.block column row) then None
  else match number_of c.block l c.block.first_column c.block.first_row column row with None -> None | Some v -> if outside c.lo v c.hi then None else Some v
let[@def] way_with (p : Bounds_spec.site) (right : t) : way = { right; whole = Bounds_spec.column_whole p; down = Bounds_spec.down_part p; tall = Bounds_spec.row_whole p }
let[@def] low_way (p : Bounds_spec.site) : way = way_with p (Bounds_spec.right_low p)
let[@def] high_way (p : Bounds_spec.site) : way = way_with p (Bounds_spec.right_high p)
let[@def] share_of (c : pet) (p : Bounds_spec.site) (s : shot) (days : t) : share =
  let k = Bounds_spec.left_column p in let r = Bounds_spec.upper_row p in
  { lower_left = valid_at c s.stored k (r + 1Z); lower_right = valid_at c s.stored (k + 1Z) (r + 1Z); upper_left = valid_at c s.stored k r; upper_right = valid_at c s.stored (k + 1Z) r; days; span = s.span }
(* A cell that counts lies outside the block. *)
let[@def] lacks_cell (b : block) (p : Bounds_spec.site) : bool =
  let k = Bounds_spec.left_column p in let r = Bounds_spec.upper_row p in let right = 1Z <= Bounds_spec.right_high p in let down = 1Z <= Bounds_spec.down_part p in
  not (is_there b k r) || (right && not (is_there b (k + 1Z) r)) || (down && not (is_there b k (r + 1Z))) || (right && down && not (is_there b (k + 1Z) (r + 1Z)))

(* {1 A window} *)

(* The images as native/images has them: the first day, a number when there is a value, and the days. *)
let[@def] rec as_words (c : pet) (p : Bounds_spec.site) (l : shot list) : word list =
  match l with [] -> [] | s :: r -> Word (Some s.day) :: Word (if has_value c.leave (low_way p) (share_of c p s 0Z) then Some 0Z else None) :: Word (Some s.span) :: as_words c p r
(* The images of which some days count. *)
let[@def] rec counting (c : pet) (p : Bounds_spec.site) (x : Month_plain.frame) (l : shot list) : share list =
  match l with [] -> [] | s :: r -> let days = Month_plain.weight x s.day s.span in if 1Z <= days then share_of c p s days :: counting c p x r else counting c p x r
let[@def] is (v : t option) (w : t) : bool = match v with None -> false | Some v -> v = w
let[@def] is_gone (v : t option) : bool = match v with None -> true | Some _ -> false
let[@def] window_right (c : pet) (p : Bounds_spec.site) (from : t) (behind : t) (figure : t option) (why : t option) (number : t option) (days : t option) : bool =
  let x = { Month_plain.by_days = c.by_days; start = from; stop = behind } in let w = as_words c p c.shots in let n = Month_plain.with_value x w in let all = Month_plain.weights x w in
  let reason = if Month_plain.belonging x w = 0Z then 1Z else if n = 0Z then 2Z else if c.by_days && all < c.least then 3Z else 0Z in
  let over = if not c.of_mean then 1Z else if c.by_days then all else 8Z * n in let l = counting c p x c.shots in
  is number n && is days all
  && (if reason <> 0Z then is why reason && is_gone figure
      else match figure with
        | Some g -> is why 0Z && gives_both c.leave (low_way p) (high_way p) l over c.scale.a c.scale.b g
        | None -> is why 5Z && is_split c.leave (low_way p) (high_way p) l over c.scale.a c.scale.b)
(* The windows are pairs of numbers: the first day, and the day behind the last. Each has four values, in the same order, and there is nothing else. *)
let[@def] rec each_right (c : pet) (p : Bounds_spec.site) (days : t option list) (r : t option list) : bool =
  match days with
  | Some from :: Some behind :: more -> (match r with figure :: why :: number :: all :: later -> window_right c p from behind figure why number all && each_right c p more later | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false)
let[@def] rec each_open (days : t option list) (r : t option list) : bool =
  match days with
  | Some _ :: Some _ :: more -> (match r with figure :: why :: number :: all :: later -> is_gone figure && is why 5Z && is_gone number && is_gone all && each_open more later | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false)
(* [r] are the values behind the 0: the column, the row and the windows. *)
let[@def] month_right (c : pet) (days : t option list) (r : t option list) : bool =
  let p = pixel c.spot in
  match r with
  | column :: row :: later ->
    is row (Bounds_spec.upper_row p) && (if Bounds_spec.is_open p then is_gone column && each_open days later else is column (Bounds_spec.left_column p) && each_right c p days later)
  | _ -> false

(* {1 What is wrong} *)

let[@def] rec beyond (l : t option list) : bool = match l with [] -> false | v :: r -> beyond r || (match v with None -> false | Some v -> outside (-1_000_000Z) v 1_000_000Z)
let[@def] rec odd_number (l : shot list) : bool = match l with [] -> false | s :: r -> odd_number r || beyond s.stored
let[@def] odd_limits (c : pet) : bool = outside (-1_000_000_000Z) c.lo 1_000_000_000Z || outside (-1_000_000_000Z) c.hi 1_000_000_000Z || c.hi < c.lo
(* The days of an image are outside their range, or the next image begins before they are over. *)
let[@def] rec odd_days (l : shot list) : bool =
  match l with [] -> false | s :: r -> outside 0Z s.day 84_005Z || outside 1Z s.span 8Z || (match r with n :: _ -> n.day < s.day + s.span | [] -> false) || odd_days r
(* The refusals behind those of the windows, in the order of the rule: 13 Size, 14 Position, 15 Block, 16 Image, 17 Value, 18 Least, 19 Scale and 20 Cells. *)
let[@def] pet_checks (c : pet) : check list =
  let p = pixel c.spot in
  [ { code = 13Z; holds_ = 1_001Z <= many_shots c.shots }; { code = 14Z; holds_ = bad_spot c.spot }; { code = 15Z; holds_ = bad_block c.block }; { code = 16Z; holds_ = odd_days c.shots };
    { code = 17Z; holds_ = odd_number c.shots || odd_limits c }; { code = 18Z; holds_ = outside 1Z c.least 366Z }; { code = 19Z; holds_ = outside 1Z c.scale.a 1_000_000_000Z || outside 1Z c.scale.b 1_000_000_000Z };
    { code = 20Z; holds_ = not (Bounds_spec.is_open p) && lacks_cell c.block p } ]

(* `pet of a month` of rule_11.md: the place of the pixel, the four cells of each image, the line between them for both bounds of the column, and the month. Definition, and also
   the code. The line is that of native/stored_forest, the valid numbers, the windows and the days of an image are those of native/images. *)
open Bigint
open Word_spec
open Asked_spec
open Pet_asked
open Bounds_spec

(* {1 The place} *)

let[@def] place_of (s : spot) : site =
  match s with
  | Point (x, y, under) -> { x; y; under }
  | Grid (west, north, size, under, column, row) -> { x = 2Z * west + (2Z * column + 1Z) * size; y = 2Z * north - (2Z * row + 1Z) * size; under = 2Z * under }
let[@def] in_ (low : t) (v : t) (high : t) : bool = Window_spec.from_to low v high
let[@def] is_long (v : t) : bool = in_ 1Z v 1_000_000_000_000_000_000Z
let[@def] spot_in_range (s : spot) : bool =
  let p = place_of s in
  (match s with Point (_, _, under) -> is_long under | Grid (_, _, size, under, column, row) -> is_long size && is_long under && in_ 0Z column 10_000_000Z && in_ 0Z row 10_000_000Z)
  && in_ (0Z - 180Z * p.under) p.x (180Z * p.under) && in_ (0Z - 60Z * p.under) p.y (60Z * p.under)

(* {1 The cells} *)

let[@def] block_in_grid (b : block) : bool =
  in_ 1Z b.width 400Z && in_ 1Z b.height 400Z && 0Z <= b.first_column && b.first_column + b.width <= 86_400Z && 0Z <= b.first_row && b.first_row + b.height <= 43_200Z
let[@def] has_cell (b : block) (column : t) (row : t) : bool = b.first_column <= column && column < b.first_column + b.width && b.first_row <= row && row < b.first_row + b.height
let[@def] rec number_in (l : t option list) (i : t) : t option = match l with [] -> None | v :: r -> if i <= 0Z then v else number_in r (i - 1Z)
let[@def] stored_at (b : block) (l : t option list) (column : t) (row : t) : t option = if has_cell b column row then number_in l ((row - b.first_row) * b.width + (column - b.first_column)) else None
(* The cells with a part above 0: the left ones and the upper ones have one always, the right ones when the pixel is not on their left, and the lower ones when it is not above. *)
let[@def] has_all (b : block) (p : site) : bool =
  let k = left_column p in let r = upper_row p in let right = right_high p <> 0Z in let down = down_part p <> 0Z in
  has_cell b k r && (not right || has_cell b (k + 1Z) r) && (not down || has_cell b k (r + 1Z)) && (not (right && down) || has_cell b (k + 1Z) (r + 1Z))
let[@def] four_of (c : pet) (p : site) (l : t option list) : four =
  let k = left_column p in let r = upper_row p in
  { lower_left = stored_at c.block l k (r + 1Z); lower_right = stored_at c.block l (k + 1Z) (r + 1Z); upper_left = stored_at c.block l k r; upper_right = stored_at c.block l (k + 1Z) r }

(* {1 One image}  Its value for the lower bound of the column and for the upper one. *)

let[@def] valid_held (c : pet) (v : t option) : Forest_spec.held = Forest_spec.with_number { Forest_spec.total = 0Z; count = 0Z } (Value_spec.valid c.lo c.hi v)
let[@def] all_held (c : pet) (v : four) : Forest_spec.held_four =
  { Forest_spec.h1 = valid_held c v.lower_left; h2 = valid_held c v.lower_right; h3 = valid_held c v.upper_left; h4 = valid_held c v.upper_right }
(* The four centres are 0 and [column_whole] to the right, and 0 and [row_whole] upward. *)
let[@def] cell_weights (p : site) (right : t) : Forest_spec.weights =
  Forest_spec.weights_of { left = 0Z; right = column_whole p; below = 0Z; above = row_whole p } right (row_whole p - down_part p)
type two = { small : Frac_spec.frac; large : Frac_spec.frac }
let[@def] frac_of (f : Forest_spec.fraction) : Frac_spec.frac = { Frac_spec.top = f.Forest_spec.top; low = f.Forest_spec.low }
let[@def] in_order (v : two) : two = if v.small.Frac_spec.top * v.large.Frac_spec.low <= v.large.Frac_spec.top * v.small.Frac_spec.low then v else { small = v.large; large = v.small }
(* With all its cells an image has its value at the lower bound and at the upper one, in this order. With a gap it has the smaller of the two and the larger one. *)
type value = { two : two; whole : bool }
type seen = { first : t; long : t; value : value option }
(* All cells with a part have a valid number: then there is a value also when none may be missing. *)
let[@def] value_of (c : pet) (w : Forest_spec.weights) (z : Forest_spec.weights) (v : four) : value option =
  let h = all_held c v in
  match Forest_spec.between_four c.leave w h, Forest_spec.between_four c.leave z h with
  | Some f, Some g -> let two = { small = frac_of f; large = frac_of g } in (match Forest_spec.between_four false w h with Some _ -> Some { two; whole = true } | None -> Some { two = in_order two; whole = false })
  | _ -> None
let[@def] rec all_seen (c : pet) (p : site) (w : Forest_spec.weights) (z : Forest_spec.weights) (l : shot list) : seen list =
  match l with [] -> [] | s :: r -> { first = s.day; long = s.span; value = value_of c w z (four_of c p s.stored) } :: all_seen c p w z r

(* The images with their values, for the lower bound of the column and for the upper one. *)
let[@def] seen_of (c : pet) (p : site) (l : shot list) : seen list = all_seen c p (cell_weights p (right_low p)) (cell_weights p (right_high p)) l

(* {1 A window}  How many images belong to it, how many of them have a value, and their days are those of native/images, which counts them without looking at the value. *)

let[@def] marked (s : seen) : Month_spec.sum = { Month_spec.first_ = s.first; value_ = (match s.value with Some _ -> Some 0Z | None -> None); span = s.long }
let[@def] rec all_marked (l : seen list) : Month_spec.sum list = match l with [] -> [] | s :: r -> marked s :: all_marked r
let[@def] by_number (c : pet) : t = if c.by_days then 1Z else 0Z
(* The sums of v c / s, for the days c that count of the s days of an image: over the images with all their cells when [whole], and else over those with a gap. *)
let[@def] rec shares (c : pet) (w : Window_spec.window) (whole : bool) (l : seen list) : two =
  match l with
  | [] -> { small = Frac_spec.whole 0Z; large = Frac_spec.whole 0Z }
  | s :: r ->
    let f = shares c w whole r in
    (match s.value with
      | None -> f
      | Some v ->
        let days = Month_spec.days_counted (by_number c) w (marked s) in
        if days = 0Z || (if whole then not v.whole else v.whole) then f
        else { small = Frac_spec.sum_of f.small { Frac_spec.top = v.two.small.Frac_spec.top * days; low = v.two.small.Frac_spec.low * s.long };
               large = Frac_spec.sum_of f.large { Frac_spec.top = v.two.large.Frac_spec.top * days; low = v.two.large.Frac_spec.low * s.long } })
(* The images with all their cells lie at one place, so their two sums are put in order as a whole. *)
let[@def] both_shares (c : pet) (w : Window_spec.window) (l : seen list) : two =
  let v = in_order (shares c w true l) in let f = shares c w false l in { small = Frac_spec.sum_of v.small f.small; large = Frac_spec.sum_of v.large f.large }
let[@def] over_days (c : pet) (n : t) (days : t) : t = if not c.of_mean then 1Z else if c.by_days then days else 8Z * n
let[@def] rounded (c : pet) (v : Frac_spec.frac) (over : t) : t = Dividing.rounded { v with Frac_spec.low = v.Frac_spec.low * over } { Frac_spec.a = c.scale.a; b = c.scale.b }
(* The windows are pairs of numbers: the first day, and the day behind the last. Each has a figure, its reason, n and the days. Reason 5: the two sums have two figures. *)
let[@def] rec figures (c : pet) (l : seen list) (marks : Month_spec.sum list) (days : t option list) : t option list =
  match days with
  | Some from :: Some behind :: r ->
    let w = { Window_spec.from; behind } in let f = Month_spec.found_in (by_number c) w marks in let why = Month_spec.month_reason (by_number c) c.least f in let n = f.Month_spec.number_ in let d = f.Month_spec.days in
    let later = Some n :: Some d :: figures c l marks r in
    if why <> 0Z then None :: Some why :: later
    else begin
      let v = both_shares c w l in let over = over_days c n d in let g = rounded c v.small over in
      if g = rounded c v.large over then Some g :: Some 0Z :: later else None :: Some 5Z :: later end
  | _ -> []
(* When the column is not decided. *)
let[@def] rec none_decided (days : t option list) : t option list = match days with Some _ :: Some _ :: r -> None :: Some 5Z :: None :: None :: none_decided r | _ -> []

(* {1 Which questions are refused} *)

let[@def] rec all_days (l : shot list) : Month_spec.sum list = match l with [] -> [] | s :: r -> { Month_spec.first_ = s.day; value_ = None; span = s.span } :: all_days r
let[@def] rec all_up_to (l : t option list) : bool = match l with [] -> true | v :: r -> Value_spec.is_up_to 1_000_000Z v && all_up_to r
let[@def] rec values_in (l : shot list) : bool = match l with [] -> true | s :: r -> all_up_to s.stored && values_in r
let[@def] limits_in (c : pet) : bool = in_ (-1_000_000_000Z) c.lo 1_000_000_000Z && in_ (-1_000_000_000Z) c.hi 1_000_000_000Z && c.lo <= c.hi
(* 13 Size, 14 Position, 15 Block, 16 Image, 17 Value, 18 Least, 19 Scale and 20 Cells, the first that holds, and 0 for none. *)
let[@def] refusal (c : pet) : t =
  if not (many_shots c.shots <= 1_000Z) then 13Z else if not (spot_in_range c.spot) then 14Z else if not (block_in_grid c.block) then 15Z else if not (Month_spec.sums_fine (all_days c.shots)) then 16Z
  else if not (values_in c.shots && limits_in c) then 17Z else if not (in_ 1Z c.least 366Z) then 18Z else if not (in_ 1Z c.scale.a 1_000_000_000Z && in_ 1Z c.scale.b 1_000_000_000Z) then 19Z
  else let p = place_of c.spot in if not (is_open p) && not (has_all c.block p) then 20Z else 0Z

(* {1 The answer}  The left column and the upper row, and four values for each window. *)

let[@def] month_told (c : pet) (days : t option list) : t option list =
  let p = place_of c.spot in
  if is_open p then None :: Some (upper_row p) :: none_decided days
  else let l = seen_of c p c.shots in Some (left_column p) :: Some (upper_row p) :: figures c l (all_marked l) days

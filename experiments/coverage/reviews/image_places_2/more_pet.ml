(* Two laws more for a reader of `pet of a month`: what a figure is, in the sums that [shot_adds] and [alone_adds] speak of, and which name a question is refused with. The words are defined here or
   opened by the laws of reader_laws.ml. *)
open Bigint
open Pet_asked

(* {1 A figure} *)

let[@def] smaller (f : Frac_spec.frac) (g : Frac_spec.frac) : Frac_spec.frac = if f.Frac_spec.top * g.Frac_spec.low <= g.Frac_spec.top * f.Frac_spec.low then f else g
let[@def] larger (f : Frac_spec.frac) (g : Frac_spec.frac) : Frac_spec.frac = if f.Frac_spec.top * g.Frac_spec.low <= g.Frac_spec.top * f.Frac_spec.low then g else f
(* The nearest whole number to f * a / (over * b). *)
let[@def] is_nearest (g : t) (f : Frac_spec.frac) (over : t) (s : Asked_spec.scale) : bool = g = Cell_spec.nearest (f.Frac_spec.top * s.Asked_spec.a) (f.Frac_spec.low * over * s.Asked_spec.b)
(* A figure is the nearest number to the smaller sum of the images with all their cells and that of those with a gap, over 1, all days that count or 8 days for each image, and scaled. It is the
   nearest number to the two larger ones too. *)
let (figure_told @ total) (c : {c : pet | not (Bounds_spec.is_open (Pet_spec.place_of c.spot))}) (from : t) (behind : t) (later : t option list) :
    {u : unit | let p = Pet_spec.place_of c.spot in let w = { Window_spec.from; behind } in let f = Reader_laws.found_of c p w c.shots in
      let x = Reader_laws.sums_of c p w true c.shots in let y = Reader_laws.sums_of c p w false c.shots in
      let over = if not c.of_mean then 1Z else if c.by_days then f.Month_spec.days else 8Z * f.Month_spec.number_ in
      match Pet_spec.month_told c (Some from :: Some behind :: later) with
      | _ :: _ :: Some g :: _ ->
        is_nearest g (Frac_spec.sum_of (smaller x.Pet_spec.small x.Pet_spec.large) y.Pet_spec.small) over c.scale && is_nearest g (Frac_spec.sum_of (larger x.Pet_spec.small x.Pet_spec.large) y.Pet_spec.large) over c.scale
      | _ -> true} =
  let p = Pet_spec.place_of c.spot in let w = { Window_spec.from; behind } in let f = Reader_laws.found_of c p w c.shots in let l = Pet_spec.seen_of c p c.shots in Reader_laws.window_told c from behind later;
  Reader_laws.sums_of_def c p w true c.shots; Reader_laws.sums_of_def c p w false c.shots; let x = Pet_spec.shares c w true l in Pet_spec.both_shares_def c w l; Pet_spec.in_order_def x;
  smaller_def x.Pet_spec.small x.Pet_spec.large; larger_def x.Pet_spec.small x.Pet_spec.large; let v = Pet_spec.both_shares c w l in let n = f.Month_spec.number_ in let d = f.Month_spec.days in Pet_spec.over_days_def c n d; let over = Pet_spec.over_days c n d in
  let one (u : Frac_spec.frac) : {ok : unit | is_nearest (Pet_spec.rounded c u over) u over c.scale} =
    let r = Pet_spec.rounded c u over in is_nearest_def r u over c.scale; Pet_spec.rounded_def c u over; let q = { u with Frac_spec.low = u.Frac_spec.low * over } in let k = { Frac_spec.a = c.scale.Asked_spec.a; b = c.scale.Asked_spec.b } in Frac_spec.rounded_def q k; let g = Dividing.rounded q k in let _ : {ok : unit | r = g} = () in () in
  one v.Pet_spec.small; one v.Pet_spec.large

(* {1 Refusals} *)

let[@def] within (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] rec size (l : shot list) : t = match l with [] -> 0Z | _ :: r -> 1Z + size r
let[@def] spot_fine (s : spot) : bool =
  let p = Pet_spec.place_of s in let u = p.Bounds_spec.under in let most = 1_000_000_000_000_000_000Z in
  (match s with Point (_, _, under) -> within 1Z under most | Grid (_, _, size, under, column, row) -> within 1Z size most && within 1Z under most && within 0Z column 10_000_000Z && within 0Z row 10_000_000Z)
  && within (-180Z * u) p.Bounds_spec.x (180Z * u) && within (-60Z * u) p.Bounds_spec.y (60Z * u)
let[@def] block_fine (b : block) : bool = within 1Z b.width 400Z && within 1Z b.height 400Z && 0Z <= b.first_column && b.first_column + b.width <= 86_400Z && 0Z <= b.first_row && b.first_row + b.height <= 43_200Z
(* Each image begins behind the days of the one before. *)
let[@def] rec days_fine (l : shot list) : bool = match l with [] -> true | s :: r -> within 0Z s.day 84_005Z && within 1Z s.span 8Z && (match r with [] -> true | n :: _ -> s.day + s.span <= n.day) && days_fine r
let[@def] rec numbers_fine (l : t option list) : bool = match l with [] -> true | v :: r -> (match v with None -> true | Some v -> within (-1_000_000Z) v 1_000_000Z) && numbers_fine r
let[@def] rec values_fine (l : shot list) : bool = match l with [] -> true | s :: r -> numbers_fine s.stored && values_fine r
let[@def] is_there (b : block) (column : t) (row : t) : bool = b.first_column <= column && column < b.first_column + b.width && b.first_row <= row && row < b.first_row + b.height
(* Each cell with a part above 0 is in the block. *)
let[@def] cells_fine (c : pet) : bool =
  let p = Pet_spec.place_of c.spot in let k = Bounds_spec.left_column p in let r = Bounds_spec.upper_row p in let right = Bounds_spec.right_high p <> 0Z in let down = Bounds_spec.down_part p <> 0Z in
  is_there c.block k r && (not right || is_there c.block (k + 1Z) r) && (not down || is_there c.block k (r + 1Z)) && (not (right && down) || is_there c.block (k + 1Z) (r + 1Z))

let (within_is @ total) (low : t) (v : t) (high : t) : {u : unit | Pet_spec.in_ low v high === within low v high && Window_spec.from_to low v high === within low v high} = within_def low v high; Pet_spec.in__def low v high; Window_spec.from_to_def low v high
let rec (size_is @ total) (l : shot list) : {u : unit | many_shots l = size l} = size_def l; many_shots_def l; match l with [] -> () | _ :: r -> size_is r
let (spot_same @ total) (s : spot) : {u : unit | Pet_spec.spot_in_range s === spot_fine s} =
  let p = Pet_spec.place_of s in let u = p.Bounds_spec.under in let most = 1_000_000_000_000_000_000Z in spot_fine_def s; Pet_spec.spot_in_range_def s; within_is (-180Z * u) p.Bounds_spec.x (180Z * u); within_is (-60Z * u) p.Bounds_spec.y (60Z * u);
  match s with
  | Point (_, _, under) -> Pet_spec.is_long_def under; within_is 1Z under most
  | Grid (_, _, size, under, column, row) -> Pet_spec.is_long_def size; Pet_spec.is_long_def under; within_is 1Z size most; within_is 1Z under most; within_is 0Z column 10_000_000Z; within_is 0Z row 10_000_000Z
let (block_same @ total) (b : block) : {u : unit | Pet_spec.block_in_grid b === block_fine b} = block_fine_def b; Pet_spec.block_in_grid_def b; within_is 1Z b.width 400Z; within_is 1Z b.height 400Z
let rec (days_same @ total) (l : shot list) : {u : unit | Month_spec.sums_fine (Pet_spec.all_days l) === days_fine l} =
  let m = Pet_spec.all_days l in Pet_spec.all_days_def l; Month_spec.sums_fine_def m; days_fine_def l;
  match l with [] -> () | s :: r -> Window_spec.is_day_def s.day; within_is 0Z s.day 84_005Z; within_is 1Z s.span 8Z; Pet_spec.all_days_def r; days_same r
let rec (numbers_same @ total) (l : t option list) : {u : unit | Pet_spec.all_up_to l === numbers_fine l} =
  numbers_fine_def l; Pet_spec.all_up_to_def l; match l with [] -> () | v :: r -> Value_spec.is_up_to_def 1_000_000Z v; (match v with None -> () | Some v -> within_def (-1_000_000Z) v 1_000_000Z; Window_spec.from_to_def (-1_000_000Z) v 1_000_000Z); numbers_same r
let rec (values_same @ total) (l : shot list) : {u : unit | Pet_spec.values_in l === values_fine l} = values_fine_def l; Pet_spec.values_in_def l; match l with [] -> () | s :: r -> numbers_same s.stored; values_same r
let (cells_same @ total) (c : pet) : {u : unit | Pet_spec.has_all c.block (Pet_spec.place_of c.spot) === cells_fine c} =
  let p = Pet_spec.place_of c.spot in cells_fine_def c; Pet_spec.has_all_def c.block p; let one (x : t) (y : t) : {u : unit | Pet_spec.has_cell c.block x y === is_there c.block x y} = is_there_def c.block x y; Pet_spec.has_cell_def c.block x y in
  let k = Bounds_spec.left_column p in let r = Bounds_spec.upper_row p in one k r; one (k + 1Z) r; one k (r + 1Z); one (k + 1Z) (r + 1Z)
(* The names in their order, the first that holds, and 0 for none. The windows are asked before them: 11 Window, and 13 for more than 1,000 of them. With an open column no cell is asked for. *)
let (refused_as @ total) (c : pet) :
    {u : unit | Pet_spec.refusal c = (
        if not (size c.shots <= 1_000Z) then 13Z
        else if not (spot_fine c.spot) then 14Z
        else if not (block_fine c.block) then 15Z
        else if not (days_fine c.shots) then 16Z
        else if not (values_fine c.shots && within (-1_000_000_000Z) c.lo 1_000_000_000Z && within (-1_000_000_000Z) c.hi 1_000_000_000Z && c.lo <= c.hi) then 17Z
        else if not (within 1Z c.least 366Z) then 18Z
        else if not (within 1Z c.scale.Asked_spec.a 1_000_000_000Z && within 1Z c.scale.Asked_spec.b 1_000_000_000Z) then 19Z
        else if not (Bounds_spec.is_open (Pet_spec.place_of c.spot)) && not (cells_fine c) then 20Z else 0Z)} =
  Pet_spec.refusal_def c; size_is c.shots; spot_same c.spot; block_same c.block; days_same c.shots; values_same c.shots; Pet_spec.limits_in_def c; within_is (-1_000_000_000Z) c.lo 1_000_000_000Z; within_is (-1_000_000_000Z) c.hi 1_000_000_000Z;
  within_is 1Z c.least 366Z; within_is 1Z c.scale.Asked_spec.a 1_000_000_000Z; within_is 1Z c.scale.Asked_spec.b 1_000_000_000Z; cells_same c

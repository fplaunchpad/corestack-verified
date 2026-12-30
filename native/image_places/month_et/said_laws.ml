(* Laws for a reader that say in numbers what the words of the other laws mean. A mistake that is in the definition, in the second statement and in these words alike is refused here. *)
open Bigint
open Et_asked
open Reader_laws
open Question_laws

(* {1 The windows} *)

(* The question that native/images is asked: 1, the way, its four numbers, how the windows end, and the zone, which is 0. *)

let (windows_asked @ total) (c : et) :
    {u : unit | let w (v : t) = Word_spec.Word (Some v) in let l = [ w 1Z; w c.way; w c.w2; w c.w3; w c.w4; w c.w5; w c.how; w 0Z ] in
      Rule_plain.asked_windows c === l && (match Window_spec.windows_reply l with _ :: _ :: days -> Rule_plain.days_of c === days | _ -> Rule_plain.days_of c === [])} =
  Rule_plain.asked_windows_def c; Rule_plain.days_of_def c; Rule_plain.windows_told_def c

(* {1 The cells}  [column] and [row] are the upper left of the four cells, [right] and [down] the billionths of a cell from its centre to the pixel. The equations have one solution. *)

let[@def] lies (c : et) (column : t) (row : t) (right : t) (down : t) : bool =
  let n = if c.degree then 1Z else 4Z in
  n * (180_000_000_000Z + c.x) = 1_000_000_000Z * column + 500_000_000Z + right && n * (90_000_000_000Z - c.y) = 1_000_000_000Z * row + 500_000_000Z + down
  && 0Z <= right && right < 1_000_000_000Z && 0Z <= down && down < 1_000_000_000Z
let (one_place @ total) (c : et) (column : t) (row : t) (right : t) (down : {down : t | lies c column row right down}) :
    {u : unit | let s = seat_of c in s.column = column && s.row = row && s.right = right && s.down = down} = lies_def c column row right down; place_told c; in_degree_def c
(* Number [m] of a list, counted from 0. *)
let[@def] rec number_at (m : t) (l : t option list) : t option = match l with [] -> None | v :: r -> if m <= 0Z then v else number_at (m - 1Z) r
let rec (number_same @ total) (m : t) (l : t option list) : {u : unit | Place_spec.number_in l m === number_at m l} =
  Place_spec.number_in_def l m; number_at_def m l; match l with [] -> () | _ :: r -> if m <= 0Z then () else number_same (m - 1Z) r
(* The number that month is given for a corner. With `degree` its number 4 * [south] + [east] is that of the cell of GLDAS that is
   [east] to the east and [south] to the south of its first one. The block is read row by row from the north-west. *)
let (corner_is @ total) (c : {c : et | has_place c}) (column : t) (row : t) (right : t) (down : {down : t | lies c column row right down}) (n : t) (i : {i : Day_asked.sheets | image_at n c.weather === Some i}) (k : {k : t | 0Z <= k && k < 17Z})
    (is_right : bool) (is_upper : bool) (east : {v : t | 0Z <= v && v < (if c.degree then 4Z else 1Z)}) (south : {v : t | 0Z <= v && v < (if c.degree then 4Z else 1Z)}) :
    {u : unit | let wide = if c.degree then 4Z else 1Z in let x = wide * (column + (if is_right then 1Z else 0Z)) + east in let y = wide * (row + (if is_upper then 0Z else 1Z)) + south in let b = c.block in
      let inside = b.Pet_asked.first_column <= x && x < b.Pet_asked.first_column + b.Pet_asked.width && b.Pet_asked.first_row <= y && y < b.Pet_asked.first_row + b.Pet_asked.height in
      match weather_at n (Et_spec.chain_of c).Chain_spec.weathers with
      | Some w -> w.Chain_spec.given_at = i.Day_asked.at && Plain_scene.number_said (4Z * south + east) k is_right is_upper w
          === (if inside then number_at ((y - b.Pet_asked.first_row) * b.Pet_asked.width + (x - b.Pet_asked.first_column)) (list_of k i.Day_asked.stored) else None)
      | None -> false} =
  let j = 4Z * south + east in let l = list_of k i.Day_asked.stored in let b = c.block in one_place c column row right down; picked_is c n i k is_right is_upper j; cell_number_def c l is_right is_upper j;
  let wide = if c.degree then 4Z else 1Z in let x = wide * (column + (if is_right then 1Z else 0Z)) + east in let y = wide * (row + (if is_upper then 0Z else 1Z)) + south in
  Place_spec.stored_at_def b l x y; Place_spec.has_cell_def b x y; number_same ((y - b.Pet_asked.first_row) * b.Pet_asked.width + (x - b.Pet_asked.first_column)) l
(* The weights: month is given the billionths to the right and upward, so the right corners count by [right], and the lower ones by [down]. *)
let (shares_are_given @ total) (c : {c : et | has_place c}) (column : t) (row : t) (right : t) (down : {down : t | lies c column row right down}) :
    {u : unit | let m = Et_spec.chain_of c in m.Chain_spec.to_right = right && m.Chain_spec.upward = 1_000_000_000Z - down && m.Chain_spec.side = (if c.degree then 4Z else 1Z) && m.Chain_spec.leave === c.leave} =
  one_place c column row right down; handed_over c

(* {1 The refusals} *)

(* The cells that are needed are a rectangle: the left ones and, when [right] is not 0, the right ones, and the same for the rows. With `degree` each of them has 4 columns and 4 rows. *)
let (cells_needed @ total) (c : {c : et | within 1Z c.block.Pet_asked.width 400Z && within 1Z c.block.Pet_asked.height 400Z}) (column : t) (row : t) (right : t) (down : {down : t | lies c column row right down}) :
    {u : unit | let wide = if c.degree then 4Z else 1Z in let b = c.block in
      cells_fine c === (b.Pet_asked.first_column <= wide * column && wide * (column + (if right = 0Z then 1Z else 2Z)) <= b.Pet_asked.first_column + b.Pet_asked.width
        && b.Pet_asked.first_row <= wide * row && wide * (row + (if down = 0Z then 1Z else 2Z)) <= b.Pet_asked.first_row + b.Pet_asked.height)} =
  let b = c.block in one_place c column row right down; cells_fine_def c;
  let one (x : t) (y : t) : {u : unit | is_there c x y === (let wide = if c.degree then 4Z else 1Z in
      b.Pet_asked.first_column <= wide * x && wide * (x + 1Z) <= b.Pet_asked.first_column + b.Pet_asked.width && b.Pet_asked.first_row <= wide * y && wide * (y + 1Z) <= b.Pet_asked.first_row + b.Pet_asked.height)} =
    is_there_def c x y; in_block_def b x y; in_block_def b (4Z * x) (4Z * y); in_block_def b (4Z * x + 3Z) (4Z * y + 3Z) in
  one column row; one (column + 1Z) row; one column (row + 1Z); one (column + 1Z) (row + 1Z)
(* What holds of each part of a question, with its limits as numbers. *)
let (limits_are @ total) (c : et) (at : t) (v : t option) :
    {u : unit | let b = c.block in block_fine b === (1Z <= b.Pet_asked.width && b.Pet_asked.width <= 400Z && 1Z <= b.Pet_asked.height && b.Pet_asked.height <= 400Z && 0Z <= b.Pet_asked.first_column
        && b.Pet_asked.first_column + b.Pet_asked.width <= 1_440Z && 0Z <= b.Pet_asked.first_row && b.Pet_asked.first_row + b.Pet_asked.height <= 600Z)
      && scale_fine c.scale === (1Z <= c.scale.Asked_spec.a && c.scale.Asked_spec.a <= 1_000_000_000Z && 1Z <= c.scale.Asked_spec.b && c.scale.Asked_spec.b <= 1_000_000_000Z)
      && time_fine at === (0Z <= at && at <= 10_000_000_000_000Z) && band_fine v === (match v with None -> true | Some v -> 0Z <= v && v <= 65_535Z)
      && numbers_fine [ v ] === (match v with None -> true | Some v -> -1_000_000_000_000_000_000Z <= v && v <= 1_000_000_000_000_000_000Z)} =
  let b = c.block in block_fine_def b; within_def 1Z b.Pet_asked.width 400Z; within_def 1Z b.Pet_asked.height 400Z; scale_fine_def c.scale; within_def 1Z c.scale.Asked_spec.a 1_000_000_000Z; within_def 1Z c.scale.Asked_spec.b 1_000_000_000Z;
  time_fine_def at; within_def 0Z at 10_000_000_000_000Z; band_fine_def v; numbers_fine_def [ v ]; numbers_fine_def []; match v with None -> () | Some v -> within_def 0Z v 65_535Z; within_def (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z
(* Each number of each scene and of each image is looked at, and each time is later than the one before. *)
let (all_looked_at @ total) (s : Chain_spec.scene) (r : Chain_spec.scene list) (i : Day_asked.sheets) (n : Day_asked.sheets) (m : Day_asked.sheets list) (v : t option) (q : t option list) (u : t option list) (w : t option list list) :
    {ok : unit | scenes_fine [] && scenes_fine (s :: r) === (band_fine s.Chain_spec.n1 && band_fine s.Chain_spec.n2 && band_fine s.Chain_spec.n3 && band_fine s.Chain_spec.n4 && band_fine s.Chain_spec.n5 && band_fine s.Chain_spec.n6
        && band_fine s.Chain_spec.n7 && band_fine s.Chain_spec.n8 && scenes_fine r)
      && scene_times_fine [] && scene_times_fine (s :: r) === (time_fine s.Chain_spec.at && scene_times_fine r)
      && times_fine [] && times_fine [ i ] === time_fine i.Day_asked.at && times_fine (i :: n :: m) === (time_fine i.Day_asked.at && i.Day_asked.at < n.Day_asked.at && times_fine (n :: m))
      && numbers_fine [] && numbers_fine (v :: q) === (numbers_fine [ v ] && numbers_fine q) && lists_fine [] && lists_fine (u :: w) === (numbers_fine u && lists_fine w)
      && weather_fine [] && weather_fine (i :: m) === (lists_fine i.Day_asked.stored && weather_fine m)} =
  scenes_fine_def []; scenes_fine_def (s :: r); scene_fine_def s; scene_times_fine_def []; scene_times_fine_def (s :: r); times_fine_def []; times_fine_def [ i ]; times_fine_def (i :: n :: m); numbers_fine_def []; numbers_fine_def (v :: q); numbers_fine_def [ v ];
  lists_fine_def []; lists_fine_def (u :: w); weather_fine_def []; weather_fine_def (i :: m)
(* The names and their order, for a question whose windows are not refused. *)
let (order_is @ total) (c : {c : et | let w = Rule_plain.asked_windows c in Window_plain.windows_question w && not (Window_plain.windows_window w) && not (Window_plain.windows_size w)}) :
    {u : unit | name_of c = (if 400Z < size c.scenes || 5_000Z < size c.weather then 13Z else if not (scenes_fine c.scenes) then 14Z else if not (scene_times_fine c.scenes) || not (times_fine c.weather) then 15Z
      else if c.x < -180_000_000_000Z || 180_000_000_000Z < c.x || c.y < -60_000_000_000Z || 60_000_000_000Z < c.y then 16Z else if not (block_fine c.block) then 17Z else if not (weather_fine c.weather) then 18Z
      else if not (cells_fine c) then 19Z else if not (trees_fine c) then 20Z else if not (scale_fine c.scale) then 21Z else 0Z)} =
  name_of_def c; within_def (-180_000_000_000Z) c.x 180_000_000_000Z; within_def (-60_000_000_000Z) c.y 60_000_000_000Z

(* {1 The reply} *)

(* A scene is in a window from its first moment up to and without the first moment behind it. It adds one to the scenes, and with a value one to those with a value, and the value. *)
let (scene_counts @ total) (c : et) (from : t) (behind : t) (s : Chain_spec.scene) (r : Chain_spec.scene list) :
    {u : unit | let a = shares_of c from behind (s :: r) in let b = shares_of c from behind r in let e = shares_of c from behind [] in let here = 86_400_000Z * from <= s.Chain_spec.at && s.Chain_spec.at < 86_400_000Z * behind in
      e.seen = 0Z && e.valued = 0Z && e.adds = 0Z && a.seen = b.seen + (if here then 1Z else 0Z)
      && a.valued = b.valued + (if here then (match value c s with None -> 0Z | Some _ -> 1Z) else 0Z) && a.adds = b.adds + (if here then (match value c s with None -> 0Z | Some v -> v) else 0Z)} =
  shares_of_def c from behind (s :: r); shares_of_def c from behind []; none_def (); share_of_def c from behind s; falls_def from behind s; both_def (share_of c from behind s) (shares_of c from behind r)
(* The four numbers of a window. The mean is that over the scenes with a value and over the trees, and [n] is the whole number nearest to it with the scale. A half goes up. *)
let (window_says @ total) (c : et) (from : t) (behind : t) (more : t option list) (figure : t option) (why : t) (scenes : t) (valued : t) (later : t option list) :
    {u : unit | let w = shares_of c from behind c.scenes in told c [] [] && told c (Some from :: Some behind :: more) (figure :: Some why :: Some scenes :: Some valued :: later)
      === (scenes = w.seen && valued = w.valued && why = (if w.seen = 0Z then 1Z else if w.valued = 0Z then 2Z else 0Z)
        && (match figure with None -> w.valued = 0Z | Some n -> 1Z <= w.valued && (let p = w.adds * c.scale.Asked_spec.a in let q = w.valued * size c.stored * c.scale.Asked_spec.b in 2Z * p - q < 2Z * (n * q) && 2Z * (n * q) <= 2Z * p + q)) && told c more later)} =
  let w = shares_of c from behind c.scenes in told_def c [] []; told_def c (Some from :: Some behind :: more) (figure :: Some why :: Some scenes :: Some valued :: later); is_told_def (Some scenes) w.seen; is_told_def (Some valued) w.valued;
  is_told_def (Some why) (if w.seen = 0Z then 1Z else if w.valued = 0Z then 2Z else 0Z); match figure with None -> () | Some n -> Plain.is_nearest_def (w.adds * c.scale.Asked_spec.a) (w.valued * size c.stored * c.scale.Asked_spec.b) n

(* {1 The value of a scene} *)

(* From 1 to 1,000 trees, each with 1 to 100,000 nodes. What else a node may be is said by native/stored_forest. *)
let (trees_counted @ total) (c : et) (v : Asked_spec.tree) (r : Asked_spec.tree list) :
    {u : unit | trees_fine c === (1Z <= size c.stored && size c.stored <= 1_000Z && Range_spec.trees_in (Sheet_spec.trees_of c.stored))
      && (not (Range_spec.trees_in (v :: r)) || (1Z <= size v.Asked_spec.nodes && size v.Asked_spec.nodes <= 100_000Z && Range_spec.trees_in r))} =
  let trees = Sheet_spec.trees_of c.stored in let f = Means_spec.forest_of trees in trees_fine_def c; Means_spec.forest_of_def trees; Range_spec.forests_in_def f; Range_spec.forests_in_def []; trees_size c.stored; Range_spec.in__def 1Z (Asked_spec.many trees) 1_000Z;
  Range_spec.trees_in_def (v :: r); size_is v.Asked_spec.nodes; Range_spec.in__def 1Z (Asked_spec.many v.Asked_spec.nodes) 100_000Z
(* An image is of the day of a scene from 12 hours before it on, and up to and without 12 hours after it. *)
let (of_the_day @ total) (s : Chain_spec.scene) (i : Asked_spec.image) : {u : unit | Forest_spec.is_of_day s.Chain_spec.at i === (s.Chain_spec.at - 43_200_000Z <= i.Asked_spec.taken && i.Asked_spec.taken < s.Chain_spec.at + 43_200_000Z)} = Forest_spec.is_of_day_def s.Chain_spec.at i
(* Whether feature 1 to 8 is at most a limit in billionths, in the eight stored numbers. Two bands u and v have (u - v) / (u + v), or 0 when both are 0. *)
let (features_say @ total) (v : Forest_spec.bands) (l : Forest_spec.feature_value list) (limit : t) :
    {ok : unit | let two (a : t) (b : t) : bool = if a + b = 0Z then 0Z <= limit else (a - b) * 1_000_000_000Z <= limit * (a + b) in let is (n : t) = Forest_spec.at_most_limit (Forest_spec.feature_at n (Forest_spec.nine v l)) limit in
      let b1 = v.Forest_spec.v1 in let b2 = v.Forest_spec.v2 in let b3 = v.Forest_spec.v3 in let b4 = v.Forest_spec.v4 in let b5 = v.Forest_spec.v5 in let b6 = v.Forest_spec.v6 in let b7 = v.Forest_spec.v7 in
      is 1Z === two b5 b6 && is 2Z === two b5 b4 && is 3Z === two b3 b5 && is 4Z === (3Z * (b5 - b4) * 1_000_000_000Z <= limit * (2Z * (b5 + b4) + 1Z)) && is 5Z === two b6 b5 && is 6Z === two b5 b7
      && is 7Z === ((356Z * b1 + 130Z * b2 + 373Z * b3 + 85Z * b4 + 72Z * b5 - 18Z) * 1_000_000_000Z <= limit * 1_016Z) && is 8Z === ((341_802Z * v.Forest_spec.v8 + 14_900_000_000Z) * 10Z <= limit)} =
  let b3 = v.Forest_spec.v3 in let b4 = v.Forest_spec.v4 in let b5 = v.Forest_spec.v5 in let b6 = v.Forest_spec.v6 in let b7 = v.Forest_spec.v7 in
  let pair (a : t) (b : t) : {ok : unit | Forest_spec.at_most_limit (Forest_spec.apart a b) limit === (if a + b = 0Z then 0Z <= limit else (a - b) * 1_000_000_000Z <= limit * (a + b))} = Forest_spec.apart_def a b; Forest_spec.at_most_limit_def (Forest_spec.apart a b) limit in
  Feature_laws.nine_are v l 1Z; pair b5 b6; Feature_laws.nine_are v l 2Z; pair b5 b4; Feature_laws.nine_are v l 3Z; pair b3 b5; Feature_laws.nine_are v l 4Z; Forest_spec.adjusted_def b4 b5; Forest_spec.at_most_limit_def (Forest_spec.adjusted b4 b5) limit;
  Feature_laws.nine_are v l 5Z; pair b6 b5; Feature_laws.nine_are v l 6Z; pair b5 b7; Feature_laws.nine_are v l 7Z; Forest_spec.brightness_def v; Forest_spec.at_most_limit_def (Forest_spec.brightness v) limit;
  Feature_laws.nine_are v l 8Z; Forest_spec.warmth_def v.Forest_spec.v8; Forest_spec.at_most_limit_def (Forest_spec.warmth v.Forest_spec.v8) limit

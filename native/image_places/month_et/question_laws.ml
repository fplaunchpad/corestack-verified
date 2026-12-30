(* A law for a reader: which name a question is refused with, said of the reply and in the numbers of the question. The names of the windows, Window and a first Size, are in the words
   of native/images, and what a tree may be is in those of native/stored_forest. The place is that of [Reader_laws.place_told]. *)
open Bigint
open Et_asked
open Reader_laws

let[@def] scale_fine (s : Asked_spec.scale) : bool = within 1Z s.Asked_spec.a 1_000_000_000Z && within 1Z s.Asked_spec.b 1_000_000_000Z
let[@def] band_fine (v : t option) : bool = match v with None -> true | Some v -> within 0Z v 65_535Z
let[@def] scene_fine (s : Chain_spec.scene) : bool =
  band_fine s.Chain_spec.n1 && band_fine s.Chain_spec.n2 && band_fine s.Chain_spec.n3 && band_fine s.Chain_spec.n4 && band_fine s.Chain_spec.n5 && band_fine s.Chain_spec.n6 && band_fine s.Chain_spec.n7 && band_fine s.Chain_spec.n8
let[@def] rec scenes_fine (l : Chain_spec.scene list) : bool = match l with [] -> true | s :: r -> scene_fine s && scenes_fine r
let[@def] time_fine (v : t) : bool = within 0Z v 10_000_000_000_000Z
let[@def] rec scene_times_fine (l : Chain_spec.scene list) : bool = match l with [] -> true | s :: r -> time_fine s.Chain_spec.at && scene_times_fine r
(* Each time in its range, and later than the one before. *)
let[@def] rec times_fine (l : Day_asked.sheets list) : bool = match l with [] -> true | i :: r -> time_fine i.Day_asked.at && (match r with [] -> true | n :: _ -> i.Day_asked.at < n.Day_asked.at) && times_fine r
let[@def] block_fine (b : Pet_asked.block) : bool =
  within 1Z b.Pet_asked.width 400Z && within 1Z b.Pet_asked.height 400Z && 0Z <= b.Pet_asked.first_column && b.Pet_asked.first_column + b.Pet_asked.width <= 1_440Z && 0Z <= b.Pet_asked.first_row && b.Pet_asked.first_row + b.Pet_asked.height <= 600Z
let[@def] rec numbers_fine (l : t option list) : bool = match l with [] -> true | v :: r -> (match v with None -> true | Some v -> within (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z) && numbers_fine r
let[@def] rec lists_fine (l : t option list list) : bool = match l with [] -> true | v :: r -> numbers_fine v && lists_fine r
let[@def] rec weather_fine (l : Day_asked.sheets list) : bool = match l with [] -> true | i :: r -> lists_fine i.Day_asked.stored && weather_fine r
let[@def] in_block (b : Pet_asked.block) (column : t) (row : t) : bool =
  b.Pet_asked.first_column <= column && column < b.Pet_asked.first_column + b.Pet_asked.width && b.Pet_asked.first_row <= row && row < b.Pet_asked.first_row + b.Pet_asked.height
(* A cell is there with all cells of GLDAS on which it stands. The 16 of a whole degree are there when the first and the last of them are. *)
let[@def] is_there (c : et) (column : t) (row : t) : bool =
  if c.degree then in_block c.block (4Z * column) (4Z * row) && in_block c.block (4Z * column + 3Z) (4Z * row + 3Z) else in_block c.block column row
(* The right cells are needed when [right] is not 0, and the lower ones when [down] is not 0. *)
let[@def] cells_fine (c : et) : bool =
  let s = seat_of c in let right = s.right <> 0Z in let down = s.down <> 0Z in
  is_there c s.column s.row && (not right || is_there c (s.column + 1Z) s.row) && (not down || is_there c s.column (s.row + 1Z)) && (not (right && down) || is_there c (s.column + 1Z) (s.row + 1Z))
let[@def] trees_fine (c : et) : bool = Range_spec.forests_in (Means_spec.forest_of (Sheet_spec.trees_of c.stored))
(* The names in their order, the first that holds, and 0 for a question with an answer. *)
let[@def] name_of (c : et) : t =
  let w = Rule_plain.asked_windows c in
  if not (Window_plain.windows_question w) then 2Z
  else if Window_plain.windows_window w then 11Z
  else if Window_plain.windows_size w || not (size c.scenes <= 400Z && size c.weather <= 5_000Z) then 13Z
  else if not (scenes_fine c.scenes) then 14Z
  else if not (scene_times_fine c.scenes && times_fine c.weather) then 15Z
  else if not (within (-180_000_000_000Z) c.x 180_000_000_000Z && within (-60_000_000_000Z) c.y 60_000_000_000Z) then 16Z
  else if not (block_fine c.block) then 17Z
  else if not (weather_fine c.weather) then 18Z
  else if not (cells_fine c) then 19Z
  else if not (trees_fine c) then 20Z
  else if not (scale_fine c.scale) then 21Z else 0Z

let (within_is @ total) (low : t) (v : t) (high : t) : {u : unit | Range_spec.in_ low v high === within low v high} = within_def low v high; Range_spec.in__def low v high
let (band_same @ total) (v : t option) : {u : unit | Range_spec.stored_in v === band_fine v} = band_fine_def v; Range_spec.stored_in_def v; Range_spec.in_or_missing_def 0Z v 65_535Z; match v with None -> () | Some v -> within_is 0Z v 65_535Z
let rec (scenes_same @ total) (m : Chain_spec.chain) (l : Chain_spec.scene list) : {u : unit | Range_spec.scenes_in (Means_spec.pixels_of m l) === scenes_fine l} =
  scenes_fine_def l; Means_spec.pixels_of_def m l; Range_spec.scenes_in_def (Means_spec.pixels_of m l);
  match l with
  | [] -> ()
  | s :: r ->
    Scene_spec.pixel_of_def m s; scene_fine_def s; band_same s.Chain_spec.n1; band_same s.Chain_spec.n2; band_same s.Chain_spec.n3; band_same s.Chain_spec.n4; band_same s.Chain_spec.n5; band_same s.Chain_spec.n6; band_same s.Chain_spec.n7; band_same s.Chain_spec.n8;
    scenes_same m r
let (time_same @ total) (v : t) : {u : unit | Means_spec.moment_in v === time_fine v} = Means_spec.moment_in_def v; time_fine_def v; within_def 0Z v 10_000_000_000_000Z
let rec (scene_times_same @ total) (l : Chain_spec.scene list) : {u : unit | Means_spec.scenes_timed l === scene_times_fine l} = Means_spec.scenes_timed_def l; scene_times_fine_def l; match l with [] -> () | s :: r -> time_same s.Chain_spec.at; scene_times_same r
let rec (rise_same @ total) (last : t) (l : Day_asked.sheets list) : {u : unit | Et_spec.sheets_timed last l === (times_fine l && (match l with [] -> true | i :: _ -> last < i.Day_asked.at))} =
  Et_spec.sheets_timed_def last l; times_fine_def l; match l with [] -> () | i :: r -> time_same i.Day_asked.at; rise_same i.Day_asked.at r
let (times_same @ total) (l : Day_asked.sheets list) : {u : unit | Et_spec.sheets_timed (-1Z) l === times_fine l} = rise_same (-1Z) l; times_fine_def l; match l with [] -> () | i :: _ -> time_fine_def i.Day_asked.at; within_def 0Z i.Day_asked.at 10_000_000_000_000Z
let rec (numbers_same @ total) (l : t option list) : {u : unit | Day_spec.values_in l === numbers_fine l} =
  numbers_fine_def l; Day_spec.values_in_def l;
  match l with [] -> () | v :: r -> Range_spec.weather_in_def v; Range_spec.in_or_missing_def (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z; (match v with None -> () | Some v -> within_is (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z); numbers_same r
let rec (lists_same @ total) (l : t option list list) : {u : unit | Day_spec.sheets_in l === lists_fine l} = lists_fine_def l; Day_spec.sheets_in_def l; match l with [] -> () | v :: r -> numbers_same v; lists_same r
let rec (weather_same @ total) (l : Day_asked.sheets list) : {u : unit | Day_spec.all_weather l === weather_fine l} = weather_fine_def l; Day_spec.all_weather_def l; match l with [] -> () | i :: r -> lists_same i.Day_asked.stored; weather_same r
let (block_same @ total) (b : Pet_asked.block) : {u : unit | Place_spec.block_in_grid b === block_fine b} = block_fine_def b; Place_spec.block_in_grid_def b; within_is 1Z b.Pet_asked.width 400Z; within_is 1Z b.Pet_asked.height 400Z
let (earth_same @ total) (c : et) : {u : unit | Et_spec.is_on_earth c === (within (-180_000_000_000Z) c.x 180_000_000_000Z && within (-60_000_000_000Z) c.y 60_000_000_000Z)} =
  Et_spec.is_on_earth_def c; within_is (-180_000_000_000Z) c.x 180_000_000_000Z; within_is (-60_000_000_000Z) c.y 60_000_000_000Z
let (cells_same @ total) (c : et) : {u : unit | Et_spec.has_all c (Et_spec.spread_at c) === cells_fine c} =
  let s = Et_spec.spread_at c in cells_fine_def c; Et_spec.has_all_def c s; seat_of_def c; Et_laws.place_is c;
  let cell (x : t) (y : t) : {u : unit | in_block c.block x y === Place_spec.has_cell c.block x y} = in_block_def c.block x y; Place_spec.has_cell_def c.block x y in
  let one (x : t) (y : t) : {u : unit | is_there c x y === Et_spec.has_whole c x y} = is_there_def c x y; Et_spec.has_whole_def c x y; cell x y; cell (4Z * x) (4Z * y); cell (4Z * x + 3Z) (4Z * y + 3Z) in
  let k = s.Place_spec.left in let r = s.Place_spec.upper in one k r; one (k + 1Z) r; one k (r + 1Z); one (k + 1Z) (r + 1Z)
let (scale_same @ total) (s : Asked_spec.scale) : {u : unit | Range_spec.scale_in s === scale_fine s} = scale_fine_def s; Range_spec.scale_in_def s; within_is 1Z s.Asked_spec.a 1_000_000_000Z; within_is 1Z s.Asked_spec.b 1_000_000_000Z
let (name_is @ total) (c : et) : {u : unit | name_of c = (if Rule_laws.window_reason c <> 0Z then Rule_laws.window_reason c else Et_spec.refusal c (Sheet_spec.trees_of c.stored))} =
  let trees = Sheet_spec.trees_of c.stored in let m = Et_spec.chain_of c in name_of_def c; Rule_laws.window_reason_def c; Et_spec.refusal_def c trees;
  size_is c.scenes; size_is c.weather; scenes_same m c.scenes; scene_times_same c.scenes; times_same c.weather; earth_same c; block_same c.block; weather_same c.weather; cells_same c; trees_fine_def c; scale_same c.scale
(* The reply is this name alone, or it begins with a 0. *)
let (refused_as @ total) (c : {c : et | has_place c}) : {u : unit | let a = Question_spec.answer c in if name_of c <> 0Z then a === [ Some (name_of c) ] else (match a with first :: _ -> first === Some 0Z | [] -> false)} =
  name_is c; Rule_laws.windows_are c; Rule_plain.windows_told_def c; Question_spec.answer_def c; Cell_spec.refuse_def (name_of c)
(* The whole reply to a question that is not refused. *)
let (reply_told @ total) (c : {c : et | has_place c && name_of c = 0Z}) : {u : unit | match Question_spec.answer c with first :: r -> first === Some 0Z && told c (Rule_plain.days_of c) r | [] -> false} = name_is c; Reader_laws.reply_is c

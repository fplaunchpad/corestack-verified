(* Laws for a reader, said in the numbers of the question and of the reply: where the pixel lies, which stored number stands at which place, what comes out for each window, what a scene
   more adds, that a cell with the weight 0 does not count, and which name a question is refused with. The words are defined here. Of the other files they name the value of a
   scene, [Scene_spec.value_of], which native/image_chains_2/month speaks of in its own laws, and [forests_in], the trees of native/stored_forest. *)
open Bigint
open Asked_spec
open Et_asked

let[@def] rec size (l : ('a : immutable_data) list) : t = match l with [] -> 0Z | _ :: r -> 1Z + size r
let[@def] within (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let rec (size_is @ total) (l : ('a : immutable_data) list) : {u : unit | size l = many l && 0Z <= size l} = size_def l; Reading_laws.many_none l; match l with [] -> () | v :: r -> Reading_laws.many_step v r; size_is r

(* {1 The place}  [column] and [row] are those of the upper left cell, and [right] and [down] the billionths of a cell from its centre to the pixel. *)

type seat = { column : t; row : t; right : t; down : t }
let[@def] seat_of (c : et) : seat = let s = Et_spec.spread_at c in { column = s.Place_spec.left; row = s.Place_spec.upper; right = Et_spec.to_right s; down = 1_000_000_000Z - Et_spec.upward s }
(* A degree has 4 cells of GLDAS, or 1 with `degree`. *)
let[@def] in_degree (c : et) : t = if c.degree then 1Z else 4Z
let (place_told @ total) (c : et) :
    {u : unit | let s = seat_of c in let n = in_degree c in n * (180_000_000_000Z + c.x) = 1_000_000_000Z * s.column + 500_000_000Z + s.right && n * (90_000_000_000Z - c.y) = 1_000_000_000Z * s.row + 500_000_000Z + s.down
      && 0Z <= s.right && s.right < 1_000_000_000Z && 0Z <= s.down && s.down < 1_000_000_000Z} =
  seat_of_def c; in_degree_def c; Et_laws.place_is c; Et_plain.cells_long_def c; Et_plain.from_west_def c; Et_plain.from_north_def c; Et_plain.to_east_def c; Et_plain.to_south_def c
(* What month is asked: all but the weather is taken over as it is, and the weather has as many images as the question. *)
let (handed_over @ total) (c : {c : et | has_place c}) :
    {u : unit | let m = Et_spec.chain_of c in let s = seat_of c in m.Chain_spec.to_right = s.right && m.Chain_spec.upward = 1_000_000_000Z - s.down && m.Chain_spec.leave === c.leave && m.Chain_spec.scale === c.scale
      && m.Chain_spec.side = (if c.degree then 4Z else 1Z) && m.Chain_spec.scenes === c.scenes && m.Chain_spec.stored === c.stored && size m.Chain_spec.weathers = size c.weather} =
  let s = Et_spec.spread_at c in let m = Et_spec.chain_of c in seat_of_def c; Et_spec.chain_of_def c; Et_spec.side_of_def c; has_place_def c; Et_laws.weathers_long c s c.weather; size_is c.weather; size_is m.Chain_spec.weathers

(* {1 The weather}  Image [n] of the question is image [n] of month. Its number [j] of a corner for quantity [k] is the stored one of a cell: with `degree` the cells of a corner go row by row. *)

let[@def] rec image_at (n : t) (l : Day_asked.sheets list) : Day_asked.sheets option = match l with [] -> None | i :: r -> if n = 0Z then Some i else image_at (n - 1Z) r
let[@def] rec weather_at (n : t) (l : Chain_spec.weather list) : Chain_spec.weather option = match l with [] -> None | i :: r -> if n = 0Z then Some i else weather_at (n - 1Z) r
let[@def] rec list_of (k : t) (l : t option list list) : t option list = match l with [] -> [] | v :: r -> if k = 0Z then v else list_of (k - 1Z) r
let[@def] cell_number (c : et) (l : t option list) (is_right : bool) (is_upper : bool) (j : t) : t option =
  let s = seat_of c in let column = if is_right then s.column + 1Z else s.column in let row = if is_upper then s.row else s.row + 1Z in
  if c.degree then Place_spec.stored_at c.block l (4Z * column + (j - j / 4Z * 4Z)) (4Z * row + j / 4Z) else Place_spec.stored_at c.block l column row
let rec (layer_there @ total) (c : et) (l : t option list list) (a : t) (n : {n : t | a <= n}) (j : {j : t | 0Z <= j && j < n - a}) :
    {u : unit | Plain_scene.layer_said j (Et_spec.layers_of c (Et_spec.spread_at c) l a n) === Et_spec.layer_of c (Et_spec.spread_at c) (a + j) l} =
  let s = Et_spec.spread_at c in Et_spec.layers_of_def c s l a n; Plain_scene.layer_said_def j (Et_spec.layers_of c s l a n); if j = 0Z then () else layer_there c l (a + 1Z) n (j - 1Z)
[@@decreases j]
let rec (quantity_there @ total) (c : et) (j : t) (l : t option list list) (k : {k : t | 0Z <= k && k < many l}) (is_right : bool) (is_upper : bool) :
    {u : unit | Plain_forest.cell_of_four is_right is_upper (Plain_forest.quantity k (Et_spec.layer_of c (Et_spec.spread_at c) j l)) === cell_number c (list_of k l) is_right is_upper j} =
  let s = Et_spec.spread_at c in Et_spec.layer_of_def c s j l; Reading_laws.many_none l; Plain_forest.quantity_def k (Et_spec.layer_of c s j l); list_of_def k l;
  match l with
  | [] -> ()
  | v :: r ->
    Reading_laws.many_step v r;
    if k = 0Z then begin
      Et_spec.four_of_def c s j v; Plain_forest.cell_of_four_def is_right is_upper (Et_spec.four_of c s j v); cell_number_def c v is_right is_upper j; seat_of_def c;
      Et_spec.part_of_def c v (if is_right then s.Place_spec.left + 1Z else s.Place_spec.left) (if is_upper then s.Place_spec.upper else s.Place_spec.upper + 1Z) j end
    else quantity_there c j r (k - 1Z) is_right is_upper
let rec (picked @ total) (c : et) (l : {l : Day_asked.sheets list | Day_asked.weather_full (Pet_asked.cells_of c.block) l}) (n : t) (i : {i : Day_asked.sheets | image_at n l === Some i}) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool)
    (j : {j : t | 0Z <= j && j < Et_spec.side_of c * Et_spec.side_of c}) :
    {u : unit | match weather_at n (Et_spec.weathers_of c (Et_spec.spread_at c) l) with
      | Some w -> w.Chain_spec.given_at = i.Day_asked.at && Plain_scene.number_said j k is_right is_upper w === cell_number c (list_of k i.Day_asked.stored) is_right is_upper j | None -> false} =
  let s = Et_spec.spread_at c in Et_spec.weathers_of_def c s l; image_at_def n l; weather_at_def n (Et_spec.weathers_of c s l); Day_asked.weather_full_def (Pet_asked.cells_of c.block) l;
  match l with
  | [] -> ()
  | v :: r ->
    if n = 0Z then begin
      let m = Et_spec.side_of c * Et_spec.side_of c in let w = { Chain_spec.given_at = v.Day_asked.at; layers = Et_spec.layers_of c s v.Day_asked.stored 0Z m } in
      layer_there c v.Day_asked.stored 0Z m j; Plain_scene.number_said_def j k is_right is_upper w; quantity_there c j v.Day_asked.stored k is_right is_upper end
    else picked c r (n - 1Z) i k is_right is_upper j
let (picked_is @ total) (c : {c : et | has_place c}) (n : t) (i : {i : Day_asked.sheets | image_at n c.weather === Some i}) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) (j : {j : t | 0Z <= j && j < (if c.degree then 16Z else 1Z)}) :
    {u : unit | match weather_at n (Et_spec.chain_of c).Chain_spec.weathers with
      | Some w -> w.Chain_spec.given_at = i.Day_asked.at && Plain_scene.number_said j k is_right is_upper w === cell_number c (list_of k i.Day_asked.stored) is_right is_upper j | None -> false} =
  has_place_def c; Et_spec.chain_of_def c; Et_spec.side_of_def c; picked c c.weather n i k is_right is_upper j
(* The stored numbers of a block go row by row, so the number of a cell has all rows above it and the cells to its west in front of it. *)
let[@def] rec before (l : t option list) (v : t option) (r : t option list) : t option list = match l with [] -> v :: r | w :: l -> w :: before l v r
let rec (number_behind @ total) (l : t option list) (v : t option) (r : t option list) : {u : unit | Place_spec.number_in (before l v r) (size l) === v && 0Z <= size l} =
  before_def l v r; size_def l; Place_spec.number_in_def (before l v r) (size l); match l with [] -> () | _ :: l -> number_behind l v r
let (stored_is @ total) (b : Pet_asked.block) (column : t) (row : t) (l : {l : t option list | Place_spec.has_cell b column row && size l = (row - b.Pet_asked.first_row) * b.Pet_asked.width + (column - b.Pet_asked.first_column)}) (v : t option) (r : t option list) :
    {u : unit | Place_spec.stored_at b (before l v r) column row === v} = number_behind l v r; Place_spec.stored_at_def b (before l v r) column row

(* {1 The reply}  A window has the days from [from] up to and without [behind]. A scene is in it by its time alone, whatever its place in the list. *)

let[@def] falls (from : t) (behind : t) (s : Chain_spec.scene) : bool = from * 86_400_000Z <= s.Chain_spec.at && s.Chain_spec.at < behind * 86_400_000Z
let[@def] value (c : et) (s : Chain_spec.scene) : t option = Scene_spec.value_of (Et_spec.chain_of c) (Sheet_spec.trees_of c.stored) s
type share = { seen : t; valued : t; adds : t }
let[@def] none (u : unit) : share = { seen = 0Z; valued = 0Z; adds = 0Z }
let[@def] both (a : share) (b : share) : share = { seen = a.seen + b.seen; valued = a.valued + b.valued; adds = a.adds + b.adds }
(* What a scene adds to a window alone, and what all scenes of a list add. *)
let[@def] share_of (c : et) (from : t) (behind : t) (s : Chain_spec.scene) : share =
  if falls from behind s then (match value c s with None -> { seen = 1Z; valued = 0Z; adds = 0Z } | Some v -> { seen = 1Z; valued = 1Z; adds = v }) else none ()
let[@def] rec shares_of (c : et) (from : t) (behind : t) (l : Chain_spec.scene list) : share = match l with [] -> none () | s :: r -> both (share_of c from behind s) (shares_of c from behind r)
(* The reply has four numbers for each window, in the order of the windows, and nothing else: the figure, the reason, the number of scenes, and that of those with a value. *)
let[@def] is_told (v : t option) (w : t) : bool = match v with None -> false | Some v -> v = w
let[@def] rec told (c : et) (days : t option list) (r : t option list) : bool =
  match days with
  | Some from :: Some behind :: more ->
    let w = shares_of c from behind c.scenes in
    (match r with
      | figure :: why :: scenes :: valued :: later ->
        is_told scenes w.seen && is_told valued w.valued && is_told why (if w.seen = 0Z then 1Z else if w.valued = 0Z then 2Z else 0Z)
        && (match figure with None -> w.valued = 0Z | Some n -> 1Z <= w.valued && Plain.is_nearest (w.adds * c.scale.a) (w.valued * size c.stored * c.scale.b) n) && told c more later
      | _ -> false)
  | _ -> (match r with [] -> true | _ :: _ -> false)
let rec (shares_are @ total) (c : et) (from : t) (behind : t) (l : Chain_spec.scene list) :
    {u : unit | let f = Means_spec.found_in { Window_spec.from; behind } (Means_spec.all_valued (Et_spec.chain_of c) (Sheet_spec.trees_of c.stored) l) in let w = shares_of c from behind l in
      f.Means_spec.number = w.seen && f.Means_spec.with_value = w.valued && f.Means_spec.adds = w.adds && 0Z <= w.valued && w.valued <= w.seen} =
  let m = Et_spec.chain_of c in let trees = Sheet_spec.trees_of c.stored in let w = { Window_spec.from; behind } in Means_spec.all_valued_def m trees l; Means_spec.found_in_def w (Means_spec.all_valued m trees l); shares_of_def c from behind l; none_def ();
  match l with
  | [] -> ()
  | s :: r -> share_of_def c from behind s; falls_def from behind s; value_def c s; Window_spec.is_in_def 0Z w s.Chain_spec.at; both_def (share_of c from behind s) (shares_of c from behind r); shares_are c from behind r
let rec (trees_size @ total) (l : Sheet_spec.given list) : {u : unit | many (Sheet_spec.trees_of l) = size l} =
  Sheet_spec.trees_of_def l; size_def l; Reading_laws.many_none (Sheet_spec.trees_of l); match l with [] -> () | g :: r -> trees_size r; Reading_laws.many_step (Sheet_spec.tree_of g) (Sheet_spec.trees_of r)
let rec (told_is @ total) (c : {c : et | Means_laws.is_good (Et_spec.chain_of c) (Sheet_spec.trees_of c.stored)}) (days : t option list) : {u : unit | told c days (Question_spec.figures c days)} =
  let m = Et_spec.chain_of c in let trees = Sheet_spec.trees_of c.stored in let v = Means_spec.all_valued m trees c.scenes in Question_spec.figures_def c days; told_def c days (Question_spec.figures c days); let is (w : t) : {u : unit | is_told (Some w) w} = is_told_def (Some w) w in Means_spec.figures_def m (many trees) v days;
  match days with
  | Some from :: Some behind :: more ->
    let f = Means_spec.found_in { Window_spec.from; behind } v in shares_are c from behind c.scenes; Means_spec.why_of_def f; is f.Means_spec.number; is f.Means_spec.with_value; is (Means_spec.why_of f); Question_spec.figures_def c more; told_is c more; Means_laws.is_good_def m trees; trees_size c.stored; Et_spec.chain_of_def c;
    if 1Z <= f.Means_spec.with_value then begin
      Range_laws.amount_is trees; Means_laws.denominator f.Means_spec.with_value (many trees) c.scale.b; Place_laws.nearest_is (f.Means_spec.adds * c.scale.a) (f.Means_spec.with_value * many trees * c.scale.b) end
    else ()
  | _ -> ()
(* The reply to a question that is not refused. The days of the windows are the answer of native/images. *)
let (reply_is @ total) (c : {c : et | has_place c && Rule_laws.window_reason c = 0Z && Et_spec.refusal c (Sheet_spec.trees_of c.stored) = 0Z}) :
    {u : unit | match Question_spec.answer c with first :: r -> first === Some 0Z && told c (Rule_plain.days_of c) r | [] -> false} =
  Rule_laws.windows_are c; Rule_plain.windows_told_def c; Question_spec.answer_def c; Rule_laws.good_is c; told_is c (Rule_plain.days_of c)
(* A scene that is put in at any place adds to each window what it adds alone. *)
let[@def] rec with_scene (i : t) (s : Chain_spec.scene) (l : Chain_spec.scene list) : Chain_spec.scene list = match l with [] -> [ s ] | v :: r -> if i <= 0Z then s :: l else v :: with_scene (i - 1Z) s r
let rec (scene_adds @ total) (c : et) (from : t) (behind : t) (i : t) (s : Chain_spec.scene) (l : Chain_spec.scene list) :
    {u : unit | shares_of c from behind (with_scene i s l) === both (shares_of c from behind l) (share_of c from behind s)} =
  with_scene_def i s l; shares_of_def c from behind (with_scene i s l); shares_of_def c from behind l; shares_of_def c from behind []; none_def (); let a = share_of c from behind s in both_def (shares_of c from behind l) a; both_def a (none ()); both_def a (shares_of c from behind l);
  match l with
  | [] -> ()
  | v :: r ->
    let b = share_of c from behind v in both_def b (shares_of c from behind r);
    if i <= 0Z then () else begin scene_adds c from behind (i - 1Z) s r; both_def b (shares_of c from behind (with_scene (i - 1Z) s r)); both_def (shares_of c from behind r) a end
(* The value of a scene is worked out from the scene, the place, the weather, `short` and the trees, and from nothing else: the windows, the scale and the other scenes do not change it. *)
(* The question [c] with other windows, another scale and other scenes. *)
type others = { way_ : t; w2_ : t; w3_ : t; w4_ : t; w5_ : t; how_ : t; scale_ : scale; scenes_ : Chain_spec.scene list }
let[@def] with_others (c : et) (o : others) : et = { c with way = o.way_; w2 = o.w2_; w3 = o.w3_; w4 = o.w4_; w5 = o.w5_; how = o.how_; scale = o.scale_; scenes = o.scenes_ }
let (seat_alone @ total) (c : et) (o : others) : {u : unit | let d = with_others c o in Et_spec.spread_at d === Et_spec.spread_at c && Et_spec.side_of d = Et_spec.side_of c} =
  let d = with_others c o in with_others_def c o; Et_spec.spread_at_def c; Et_spec.spread_at_def d; Et_spec.cells_in_degree_def c; Et_spec.cells_in_degree_def d; Et_spec.side_of_def c; Et_spec.side_of_def d
let rec (layer_alone @ total) (c : et) (o : others) (s : Place_spec.spread) (j : t) (l : t option list list) : {u : unit | let d = with_others c o in Et_spec.layer_of d s j l === Et_spec.layer_of c s j l} =
  let d = with_others c o in with_others_def c o; Et_spec.layer_of_def c s j l; Et_spec.layer_of_def d s j l;
  match l with
  | [] -> ()
  | v :: r ->
    let one (column : t) (row : t) : {u : unit | Et_spec.part_of d v column row j === Et_spec.part_of c v column row j} = Et_spec.part_of_def c v column row j; Et_spec.part_of_def d v column row j in
    let k = s.Place_spec.left in let u = s.Place_spec.upper in one k u; one (k + 1Z) u; one k (u + 1Z); one (k + 1Z) (u + 1Z); Et_spec.four_of_def c s j v; Et_spec.four_of_def d s j v; layer_alone c o s j r
let rec (layers_alone @ total) (c : et) (o : others) (s : Place_spec.spread) (l : t option list list) (j : t) (n : t) : {u : unit | let d = with_others c o in Et_spec.layers_of d s l j n === Et_spec.layers_of c s l j n} =
  let d = with_others c o in Et_spec.layers_of_def c s l j n; Et_spec.layers_of_def d s l j n; if n <= j then () else begin layer_alone c o s j l; layers_alone c o s l (j + 1Z) n end
[@@decreases if n <= j then 0Z else n - j]
let rec (weathers_alone @ total) (c : et) (o : others) (s : Place_spec.spread) (l : Day_asked.sheets list) : {u : unit | let d = with_others c o in Et_spec.weathers_of d s l === Et_spec.weathers_of c s l} =
  let d = with_others c o in Et_spec.weathers_of_def c s l; Et_spec.weathers_of_def d s l; match l with [] -> () | i :: r -> seat_alone c o; layers_alone c o s i.Day_asked.stored 0Z (Et_spec.side_of c * Et_spec.side_of c); weathers_alone c o s r
let (value_alone @ total) (c : et) (o : others) (s : Chain_spec.scene) : {u : unit | let d = with_others c o in value d s === value c s} =
  let d = with_others c o in let m = Et_spec.chain_of c in let n = Et_spec.chain_of d in let trees = Sheet_spec.trees_of c.stored in value_def c s; value_def d s; with_others_def c o; seat_alone c o; weathers_alone c o (Et_spec.spread_at c) c.weather;
  Et_spec.chain_of_def c; Et_spec.chain_of_def d; Scene_spec.value_of_def m trees s; Scene_spec.value_of_def n trees s; Scene_spec.pixel_of_def m s; Scene_spec.pixel_of_def n s;
  Scene_spec.corners_def m s.Chain_spec.at; Scene_spec.corners_def n s.Chain_spec.at

(* {1 Cells with the weight 0}  When the pixel lies on the column of the left centres, [right] is 0 and the right cells have the weight 0. When it lies on the row of the upper centres,
   [down] is 0 and so are the weights of the lower cells. [blind] takes the numbers of these cells out: with [is_right] the right ones, and with [is_lower] the lower ones. *)

let[@def] blind (is_right : bool) (is_lower : bool) (f : four) : four =
  { lower_left = (if is_lower then None else f.lower_left); lower_right = (if is_right || is_lower then None else f.lower_right); upper_left = f.upper_left; upper_right = (if is_right then None else f.upper_right) }
let[@def] rec blind_layer (is_right : bool) (is_lower : bool) (l : four list) : four list = match l with [] -> [] | v :: r -> let f = blind is_right is_lower v in f :: blind_layer is_right is_lower r
let[@def] rec blind_layers (is_right : bool) (is_lower : bool) (l : four list list) : four list list = match l with [] -> [] | v :: r -> let f = blind_layer is_right is_lower v in f :: blind_layers is_right is_lower r
let[@def] rec blind_weathers (is_right : bool) (is_lower : bool) (l : Chain_spec.weather list) : Chain_spec.weather list =
  match l with [] -> [] | w :: r -> let layers = blind_layers is_right is_lower w.Chain_spec.layers in { Chain_spec.given_at = w.Chain_spec.given_at; layers } :: blind_weathers is_right is_lower r
(* Two sums of a day, or two lines, that are the same but for the cells that are taken out. *)
let[@def] same_held (a : Forest_spec.held) (b : Forest_spec.held) : bool = a.Forest_spec.total = b.Forest_spec.total && a.Forest_spec.count = b.Forest_spec.count
let[@def] same_line (a : Forest_spec.line) (b : Forest_spec.line) : bool =
  a.Forest_spec.sum.Forest_spec.top = b.Forest_spec.sum.Forest_spec.top && a.Forest_spec.sum.Forest_spec.low = b.Forest_spec.sum.Forest_spec.low && a.Forest_spec.weight = b.Forest_spec.weight
  && (if a.Forest_spec.lost then b.Forest_spec.lost else not b.Forest_spec.lost)
let (held_told @ total) (a : Forest_spec.held) (b : Forest_spec.held) : {u : unit | same_held a b === (a === b)} = same_held_def a b
let (line_told @ total) (a : Forest_spec.line) (b : Forest_spec.line) : {u : unit | same_line a b === (a === b)} = same_line_def a b
let (four_told @ total) (x : Forest_spec.held_four) (y : Forest_spec.held_four) :
    {u : unit | same_held x.Forest_spec.h1 y.Forest_spec.h1 === (x.Forest_spec.h1 === y.Forest_spec.h1) && same_held x.Forest_spec.h2 y.Forest_spec.h2 === (x.Forest_spec.h2 === y.Forest_spec.h2)
      && same_held x.Forest_spec.h3 y.Forest_spec.h3 === (x.Forest_spec.h3 === y.Forest_spec.h3) && same_held x.Forest_spec.h4 y.Forest_spec.h4 === (x.Forest_spec.h4 === y.Forest_spec.h4)} =
  held_told x.Forest_spec.h1 y.Forest_spec.h1; held_told x.Forest_spec.h2 y.Forest_spec.h2; held_told x.Forest_spec.h3 y.Forest_spec.h3; held_told x.Forest_spec.h4 y.Forest_spec.h4
let (lines_told @ total) (x : Scene_spec.four_lines) (y : Scene_spec.four_lines) :
    {u : unit | same_line x.Scene_spec.l1 y.Scene_spec.l1 === (x.Scene_spec.l1 === y.Scene_spec.l1) && same_line x.Scene_spec.l2 y.Scene_spec.l2 === (x.Scene_spec.l2 === y.Scene_spec.l2)
      && same_line x.Scene_spec.l3 y.Scene_spec.l3 === (x.Scene_spec.l3 === y.Scene_spec.l3) && same_line x.Scene_spec.l4 y.Scene_spec.l4 === (x.Scene_spec.l4 === y.Scene_spec.l4)} =
  line_told x.Scene_spec.l1 y.Scene_spec.l1; line_told x.Scene_spec.l2 y.Scene_spec.l2; line_told x.Scene_spec.l3 y.Scene_spec.l3; line_told x.Scene_spec.l4 y.Scene_spec.l4
let[@def] rec same_day (p : bool) (q : bool) (a : Forest_spec.held_four list) (b : Forest_spec.held_four list) : bool =
  match a, b with
  | [], [] -> true
  | x :: r, y :: s -> (q || same_held x.Forest_spec.h1 y.Forest_spec.h1) && (p || q || same_held x.Forest_spec.h2 y.Forest_spec.h2) && same_held x.Forest_spec.h3 y.Forest_spec.h3 && (p || same_held x.Forest_spec.h4 y.Forest_spec.h4) && same_day p q r s
  | _ -> false
let[@def] rec same_lines (p : bool) (q : bool) (a : Scene_spec.four_lines list) (b : Scene_spec.four_lines list) : bool =
  match a, b with
  | [], [] -> true
  | x :: r, y :: s -> (q || same_line x.Scene_spec.l1 y.Scene_spec.l1) && (p || q || same_line x.Scene_spec.l2 y.Scene_spec.l2) && same_line x.Scene_spec.l3 y.Scene_spec.l3 && (p || same_line x.Scene_spec.l4 y.Scene_spec.l4) && same_lines p q r s
  | _ -> false
let rec (day_itself @ total) (p : bool) (q : bool) (a : Forest_spec.held_four list) : {u : unit | same_day p q a a} = same_day_def p q a a; match a with [] -> () | x :: r -> four_told x x; day_itself p q r
let rec (lines_itself @ total) (p : bool) (q : bool) (a : Scene_spec.four_lines list) : {u : unit | same_lines p q a a} = same_lines_def p q a a; match a with [] -> () | x :: r -> lines_told x x; lines_itself p q r
let rec (image_blind @ total) (p : bool) (q : bool) (a : Forest_spec.held_four list) (b : {b : Forest_spec.held_four list | same_day p q a b}) (l : four list) :
    {u : unit | same_day p q (Forest_spec.with_image a (blind_layer p q l)) (Forest_spec.with_image b l)} =
  let m = blind_layer p q l in same_day_def p q a b; blind_layer_def p q l; Forest_spec.with_image_def a m; Forest_spec.with_image_def b l; same_day_def p q (Forest_spec.with_image a m) (Forest_spec.with_image b l);
  match a, b, l with
  | x :: r, y :: s, v :: t ->
    blind_def p q v; four_told x y; image_blind p q r s t; (match Forest_spec.with_image a m, Forest_spec.with_image b l with x :: _, y :: _ -> four_told x y | _ -> ())
  | _ -> ()
let rec (layer_blind @ total) (p : bool) (q : bool) (j : t) (l : four list list) : {u : unit | Scene_spec.layer_in j (blind_layers p q l) === blind_layer p q (Scene_spec.layer_in j l)} =
  blind_layers_def p q l; Scene_spec.layer_in_def j l; Scene_spec.layer_in_def j (blind_layers p q l); blind_layer_def p q []; match l with [] -> () | _ :: r -> if j <= 0Z then () else layer_blind p q (j - 1Z) r
let rec (over_blind @ total) (p : bool) (q : bool) (w : Chain_spec.weather) (j : t) (n : t) (a : Forest_spec.held_four list) (b : {b : Forest_spec.held_four list | same_day p q a b}) :
    {u : unit | let d = { w with Chain_spec.layers = blind_layers p q w.Chain_spec.layers } in let time = w.Chain_spec.given_at in
      same_day p q (Forest_spec.day_over time (Scene_spec.layers_from d j n) a) (Forest_spec.day_over time (Scene_spec.layers_from w j n) b)} =
  let d = { w with Chain_spec.layers = blind_layers p q w.Chain_spec.layers } in let time = w.Chain_spec.given_at in Scene_spec.layers_from_def d j n; Scene_spec.layers_from_def w j n;
  Forest_spec.day_over_def time (Scene_spec.layers_from d j n) a; Forest_spec.day_over_def time (Scene_spec.layers_from w j n) b;
  if n <= j then ()
  else begin
    let v = Scene_spec.layer_in j w.Chain_spec.layers in layer_blind p q j w.Chain_spec.layers; let i = { taken = time; quantities = v } in let k = { taken = time; quantities = blind_layer p q v } in
    Forest_spec.is_of_day_def time i; Forest_spec.is_of_day_def time k; image_blind p q a b v; over_blind p q w (j + 1Z) n (Forest_spec.with_image a (blind_layer p q v)) (Forest_spec.with_image b v) end
[@@decreases if n <= j then 0Z else n - j]
let rec (added_blind @ total) (p : bool) (q : bool) (x : Scene_spec.four_lines list) (y : {y : Scene_spec.four_lines list | same_lines p q x y}) (a : Forest_spec.held_four list) (b : {b : Forest_spec.held_four list | same_day p q a b}) :
    {u : unit | same_lines p q (Scene_spec.with_sums x a) (Scene_spec.with_sums y b)} =
  same_lines_def p q x y; same_day_def p q a b; Scene_spec.with_sums_def x a; Scene_spec.with_sums_def y b; same_lines_def p q (Scene_spec.with_sums x a) (Scene_spec.with_sums y b);
  match x, y, a, b with
  | f :: v, g :: w, h :: c, k :: d ->
    lines_told f g; four_told h k; added_blind p q v w c d; (match Scene_spec.with_sums x a, Scene_spec.with_sums y b with f :: _, g :: _ -> lines_told f g | _ -> ())
  | _ -> ()
let rec (images_blind @ total) (p : bool) (q : bool) (time : t) (n : t) (l : Chain_spec.weather list) (x : Scene_spec.four_lines list) (y : {y : Scene_spec.four_lines list | same_lines p q x y}) :
    {u : unit | let m = blind_weathers p q l in same_lines p q (Scene_spec.over_images time n m x) (Scene_spec.over_images time n l y) && Scene_spec.has_images time m === Scene_spec.has_images time l} =
  let m = blind_weathers p q l in blind_weathers_def p q l; Scene_spec.over_images_def time n m x; Scene_spec.over_images_def time n l y; Scene_spec.has_images_def time m; Scene_spec.has_images_def time l;
  match l with
  | [] -> ()
  | w :: r ->
    let d = { w with Chain_spec.layers = blind_layers p q w.Chain_spec.layers } in Scene_spec.is_of_scene_def time w; Scene_spec.is_of_scene_def time d;
    if Scene_spec.is_of_scene time w then begin
      let z = Forest_spec.nothings 17Z in day_itself p q z; over_blind p q w 0Z n z z; Scene_spec.image_sums_def w n; Scene_spec.image_sums_def d n; let a = Scene_spec.image_sums d n in let b = Scene_spec.image_sums w n in
      added_blind p q x y a b; images_blind p q time n r (Scene_spec.with_sums x a) (Scene_spec.with_sums y b) end
    else images_blind p q time n r x y
let rec (corners_blind @ total) (p : bool) (q : bool) (x : Scene_spec.four_lines list) (y : {y : Scene_spec.four_lines list | same_lines p q x y}) : {u : unit | same_day p q (Scene_spec.corners_of x) (Scene_spec.corners_of y)} =
  same_lines_def p q x y; Scene_spec.corners_of_def x; Scene_spec.corners_of_def y; same_day_def p q (Scene_spec.corners_of x) (Scene_spec.corners_of y); match x, y with
  | f :: v, g :: w -> lines_told f g; corners_blind p q v w; (match Scene_spec.corners_of x, Scene_spec.corners_of y with h :: _, k :: _ -> four_told h k | _ -> ())
  | _ -> ()
let rec (quantities_blind @ total) (leave : bool) (w : Forest_spec.weights) (p : {p : bool | not p || (w.Forest_spec.w2 = 0Z && w.Forest_spec.w4 = 0Z)}) (q : {q : bool | not q || (w.Forest_spec.w1 = 0Z && w.Forest_spec.w2 = 0Z)})
    (a : Forest_spec.held_four list) (b : {b : Forest_spec.held_four list | same_day p q a b}) : {u : unit | Forest_spec.quantities_at leave w a === Forest_spec.quantities_at leave w b} =
  same_day_def p q a b; Forest_spec.quantities_at_def leave w a; Forest_spec.quantities_at_def leave w b;
  match a, b with
  | x :: r, y :: s ->
    four_told x y; Forest_spec.between_four_def leave w x; Forest_spec.between_four_def leave w y; let open_ = { Forest_spec.sum = { Forest_spec.top = 0Z; low = 1Z }; weight = 0Z; lost = false } in
    let one (z : Forest_spec.line) (v : t) (g : Forest_spec.held) (h : {h : Forest_spec.held | v = 0Z || g === h}) : {u : unit | Forest_spec.with_cell z v g === Forest_spec.with_cell z v h} = Forest_spec.with_cell_def z v g; Forest_spec.with_cell_def z v h in
    one open_ w.Forest_spec.w1 x.Forest_spec.h1 y.Forest_spec.h1; let z1 = Forest_spec.with_cell open_ w.Forest_spec.w1 y.Forest_spec.h1 in one z1 w.Forest_spec.w2 x.Forest_spec.h2 y.Forest_spec.h2; let z2 = Forest_spec.with_cell z1 w.Forest_spec.w2 y.Forest_spec.h2 in
    one z2 w.Forest_spec.w3 x.Forest_spec.h3 y.Forest_spec.h3; let z3 = Forest_spec.with_cell z2 w.Forest_spec.w3 y.Forest_spec.h3 in one z3 w.Forest_spec.w4 x.Forest_spec.h4 y.Forest_spec.h4; quantities_blind leave w p q r s
  | _ -> ()
let (value_blind @ total) (m : Chain_spec.chain) (p : {p : bool | not p || m.Chain_spec.to_right = 0Z}) (q : {q : bool | not q || m.Chain_spec.upward = 1_000_000_000Z}) (trees : tree list) (s : Chain_spec.scene) :
    {u : unit | Scene_spec.value_of { m with Chain_spec.weathers = blind_weathers p q m.Chain_spec.weathers } trees s === Scene_spec.value_of m trees s} =
  let l = m.Chain_spec.weathers in let n = { m with Chain_spec.weathers = blind_weathers p q l } in let time = s.Chain_spec.at in Scene_spec.value_of_def m trees s; Scene_spec.value_of_def n trees s; Scene_spec.pixel_of_def m s; Scene_spec.pixel_of_def n s;
  let x = Scene_spec.starts 17Z in lines_itself p q x; let k = m.Chain_spec.side * m.Chain_spec.side in images_blind p q time k l x x;
  Scene_spec.corners_def m time; Scene_spec.corners_def n time; corners_blind p q (Scene_spec.over_images time k (blind_weathers p q l) x) (Scene_spec.over_images time k l x);
  let w = Forest_spec.weights_of (Scene_spec.square ()) m.Chain_spec.to_right m.Chain_spec.upward in Scene_spec.square_def (); Forest_spec.weights_of_def (Scene_spec.square ()) m.Chain_spec.to_right m.Chain_spec.upward;
  quantities_blind m.Chain_spec.leave w p q (Scene_spec.corners n time) (Scene_spec.corners m time)
(* Two questions that differ only in the numbers of cells with the weight 0 give a scene the same value. *)
let[@def] with_weather (c : et) (w : Day_asked.sheets list) : et = { c with weather = w }
let (unneeded @ total) (c : et) (w : Day_asked.sheets list) (p : {p : bool | not p || (seat_of c).right = 0Z})
    (q : {q : bool | (not q || (seat_of c).down = 0Z) && blind_weathers p q (Et_spec.chain_of (with_weather c w)).Chain_spec.weathers === blind_weathers p q (Et_spec.chain_of c).Chain_spec.weathers}) (s : Chain_spec.scene) :
    {u : unit | value (with_weather c w) s === value c s} =
  let d = with_weather c w in let m = Et_spec.chain_of c in let n = Et_spec.chain_of d in let trees = Sheet_spec.trees_of c.stored in with_weather_def c w; value_def c s; value_def d s; seat_of_def c; Et_spec.chain_of_def c; Et_spec.chain_of_def d;
  Et_spec.spread_at_def c; Et_spec.spread_at_def d; Et_spec.cells_in_degree_def c; Et_spec.cells_in_degree_def d; Et_spec.side_of_def c; Et_spec.side_of_def d; value_blind m p q trees s; value_blind n p q trees s;
  let a = { m with Chain_spec.weathers = blind_weathers p q m.Chain_spec.weathers } in let b = { n with Chain_spec.weathers = blind_weathers p q n.Chain_spec.weathers } in
  Scene_spec.value_of_def a trees s; Scene_spec.value_of_def b trees s; Scene_spec.pixel_of_def a s; Scene_spec.pixel_of_def b s; Scene_spec.corners_def a s.Chain_spec.at; Scene_spec.corners_def b s.Chain_spec.at

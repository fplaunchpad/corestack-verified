(* The question `evapotranspiration of a day` of rule_11.md, section 6, and how a line says it. Definition, and shared by both statements: [day_words] is the format, and the laws
   say that [day_in] finds the question of a line exactly when the line is written like this for it. The place and the block are those of ../pet/pet_asked.ml, the forests, the
   scale and the flags those of native/stored_forest, where a tree can be a list of nodes or its stored text. *)
open Bigint
open Word_spec
open Asked_spec
open Pet_asked
open Sheet_spec

(* A corner, in 10^-15 of a degree. A ring is a list of corners, a part a list of rings, and an outline a list of parts. *)
type mark = { east : t; north : t }
type ring = { corners : mark list }
type piece = { rings : ring list }
type shape = { parts : piece list }
type zone = { number : t; outline : shape }
(* A weather image: its time, and for each quantity its numbers in the block, row by row from the north-west. *)
type sheets = { at : t; stored : t option list list }
(* The eight stored numbers of the pixel. *)
type stored_bands = { b1 : t option; b2 : t option; b3 : t option; b4 : t option; b5 : t option; b6 : t option; b7 : t option; heat : t option }
(* [degree] is [cells] = degree, [code] is [parts] = code, and [leave] is [short] = leave. *)
type day =
  { time : t; bands : stored_bands; spot : spot; block : block; degree : bool; code : bool; leave : bool; scale : scale; weather : sheets list; area : shape; zones : zone list; stock : given_forest list }

(* {1 Writing}  The words of a part, and behind them [l]. A list has its number in front. *)

let[@def] rec put_corners (n : mark list) (l : word list) : word list = match n with [] -> l | c :: r -> Word (Some c.east) :: Word (Some c.north) :: put_corners r l
let[@def] rec put_rings (n : ring list) (l : word list) : word list = match n with [] -> l | c :: r -> Word (Some (many c.corners)) :: put_corners c.corners (put_rings r l)
let[@def] rec put_parts (n : piece list) (l : word list) : word list = match n with [] -> l | c :: r -> Word (Some (many c.rings)) :: put_rings c.rings (put_parts r l)
let[@def] put_shape (s : shape) (l : word list) : word list = Word (Some (many s.parts)) :: put_parts s.parts l
let[@def] rec put_zones (n : zone list) (l : word list) : word list = match n with [] -> l | z :: r -> Word (Some z.number) :: put_shape z.outline (put_zones r l)
let[@def] rec put_sheets (n : t option list list) (l : word list) : word list = match n with [] -> l | v :: r -> put_values v (put_sheets r l)
let[@def] rec put_weather (n : sheets list) (l : word list) : word list = match n with [] -> l | i :: r -> Word (Some i.at) :: put_sheets i.stored (put_weather r l)
let[@def] put_bands (b : stored_bands) (l : word list) : word list = Word b.b1 :: Word b.b2 :: Word b.b3 :: Word b.b4 :: Word b.b5 :: Word b.b6 :: Word b.b7 :: Word b.heat :: l
let[@def] put_most (c : day) : word list =
  Word (Some c.block.first_column) :: Word (Some c.block.first_row) :: Word (Some c.block.width) :: Word (Some c.block.height) :: flag_word c.degree :: flag_word c.code :: flag_word c.leave
  :: Word (Some c.scale.a) :: Word (Some c.scale.b) :: Word (Some (many c.weather)) :: put_weather c.weather (put_shape c.area (Word (Some (many c.zones)) :: put_zones c.zones (Word (Some (many c.stock)) :: put_forests c.stock [])))
(* The words of a question. *)
let[@def] day_words (c : day) : word list = Word (Some c.time) :: put_bands c.bands (put_spot c.spot (put_most c))
(* A line has room for 17 lists in each image, each with one number for each cell of the block, and for characters in each text. *)
let[@def] rec lists_full (n : t) (l : t option list list) : bool = match l with [] -> true | v :: r -> many_values v = n && lists_full n r
let[@def] rec weather_full (n : t) (l : sheets list) : bool = match l with [] -> true | i :: r -> many i.stored = 17Z && lists_full n i.stored && weather_full n r
let[@def] is_full (c : day) : bool = weather_full (cells_of c.block) c.weather && stock_given c.stock

(* {1 Reading}  A part, and the words behind it. *)

type got_corners = { corners_ : mark list; behind_corners : word list }
type got_rings = { rings_ : ring list; behind_rings : word list }
type got_parts = { parts_ : piece list; behind_parts : word list }
type got_shape = { shape_ : shape; behind_shape : word list }
type got_zones = { zones_ : zone list; behind_zones : word list }
type got_lists = { lists_ : t option list list; behind_lists : word list }
type got_weather = { weather_ : sheets list; behind_weather : word list }
let[@def] rec take_corners (n : t) (l : word list) : got_corners option =
  if n = 0Z then Some { corners_ = []; behind_corners = l }
  else match l with
    | Word (Some east) :: Word (Some north) :: r -> (match take_corners (n - 1Z) r with Some g -> Some { g with corners_ = { east; north } :: g.corners_ } | None -> None)
    | _ -> None
let[@def] rec take_rings (n : t) (l : word list) : got_rings option =
  if n = 0Z then Some { rings_ = []; behind_rings = l }
  else match l with
    | Word (Some k) :: r ->
      (match take_corners k r with
        | Some v -> if n < 0Z then None else (match take_rings (n - 1Z) v.behind_corners with Some g -> Some { g with rings_ = { corners = v.corners_ } :: g.rings_ } | None -> None)
        | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec take_parts (n : t) (l : word list) : got_parts option =
  if n = 0Z then Some { parts_ = []; behind_parts = l }
  else match l with
    | Word (Some k) :: r ->
      (match take_rings k r with
        | Some v -> if n < 0Z then None else (match take_parts (n - 1Z) v.behind_rings with Some g -> Some { g with parts_ = { rings = v.rings_ } :: g.parts_ } | None -> None)
        | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] shape_in (l : word list) : got_shape option =
  match l with Word (Some n) :: r -> (match take_parts n r with Some g -> Some { shape_ = { parts = g.parts_ }; behind_shape = g.behind_parts } | None -> None) | _ -> None
let[@def] rec take_zones (n : t) (l : word list) : got_zones option =
  if n = 0Z then Some { zones_ = []; behind_zones = l }
  else match l with
    | Word (Some number) :: r ->
      (match shape_in r with
        | Some v -> if n < 0Z then None else (match take_zones (n - 1Z) v.behind_shape with Some g -> Some { g with zones_ = { number; outline = v.shape_ } :: g.zones_ } | None -> None)
        | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
(* [n] lists of [size] numbers. *)
let[@def] rec take_lists (size : t) (n : t) (l : word list) : got_lists option =
  if n <= 0Z then (if n = 0Z then Some { lists_ = []; behind_lists = l } else None)
  else match take_values size l with
    | Some v -> (match take_lists size (n - 1Z) v.behind_values with Some g -> Some { g with lists_ = v.values_ :: g.lists_ } | None -> None)
    | None -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec take_weather (size : t) (n : t) (l : word list) : got_weather option =
  if n <= 0Z then (if n = 0Z then Some { weather_ = []; behind_weather = l } else None)
  else match l with
    | Word (Some at) :: r ->
      (match take_lists size 17Z r with
        | Some v -> (match take_weather size (n - 1Z) v.behind_lists with Some g -> Some { g with weather_ = { at; stored = v.lists_ } :: g.weather_ } | None -> None)
        | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] zones_there (l : word list) : got_zones option = match l with Word (Some n) :: r -> take_zones n r | _ -> None
(* The question [c] with the area, the zones and the forests of [l]. The forests are the last list, so nothing may be behind them. *)
let[@def] outlines_in (c : day) (l : word list) : day option =
  match shape_in l with
  | Some s ->
    (match zones_there s.behind_shape with
      | Some z -> (match counted_forests z.behind_zones with Some f -> (match f.behind_forests with [] -> Some { c with area = s.shape_; zones = z.zones_; stock = f.forests_ } | _ :: _ -> None) | None -> None)
      | None -> None)
  | None -> None
(* The question with the time, the numbers and the place of [c], and with the rest from [l]. *)
let[@def] most_in (c : day) (l : word list) : day option =
  match l with
  | Word (Some first_column) :: Word (Some first_row) :: Word (Some width) :: Word (Some height) :: d :: e :: s :: Word (Some a) :: Word (Some b) :: Word (Some n) :: r ->
    (match flag_in d, flag_in e, flag_in s with
      | Some degree, Some code, Some leave ->
        let block = { first_column; first_row; width; height } in
        (match take_weather (cells_of block) n r with Some g -> outlines_in { c with block; degree; code; leave; scale = { a; b }; weather = g.weather_ } g.behind_weather | None -> None)
      | _ -> None)
  | _ -> None
(* A question with a time, numbers and a place, and with nothing else. *)
let[@def] begun (time : t) (bands : stored_bands) (spot : spot) : day =
  { time; bands; spot; block = { first_column = 0Z; first_row = 0Z; width = 0Z; height = 0Z }; degree = false; code = false; leave = false; scale = { a = 0Z; b = 0Z }; weather = []; area = { parts = [] }; zones = []; stock = [] }
(* The question of a line, or none. *)
let[@def] day_in (l : word list) : day option =
  match l with
  | Word (Some time) :: Word b1 :: Word b2 :: Word b3 :: Word b4 :: Word b5 :: Word b6 :: Word b7 :: Word heat :: r ->
    (match spot_in r with Some s -> most_in (begun time { b1; b2; b3; b4; b5; b6; b7; heat } s.spot_) s.behind_spot | None -> None)
  | _ -> None

(* {1 What both statements take from a question} *)

(* The forests as lists of nodes. *)
let[@def] forests_said (c : day) : forest list = forests_of c.stock
(* An outline as native/places has it, whose corners are numbers of the machine. A corner that is not refused is one. *)
let[@def] int_of (v : t) : int = match to_int_opt v with Some n -> n | None -> 0
let[@def] corner_of (c : mark) : Form_spec.corner = { Form_spec.x = int_of c.east; y = int_of c.north }
let[@def] rec corners_of (l : mark list) : Form_spec.corner list = match l with [] -> [] | c :: r -> let p = corner_of c in p :: corners_of r
let[@def] rec rings_of (l : ring list) : Form_spec.corner list list = match l with [] -> [] | c :: r -> let p = corners_of c.corners in p :: rings_of r
let[@def] rec all_parts (l : piece list) : Form_spec.outline = match l with [] -> [] | c :: r -> let p = rings_of c.rings in p :: all_parts r
let[@def] outline_of (s : shape) : Form_spec.outline = all_parts s.parts

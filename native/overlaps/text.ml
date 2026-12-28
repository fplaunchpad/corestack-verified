(* The text that is read, as a list of characters, each as its code. Definition only.

   A text is read from its end to its start, so that what belongs to a word stands ready when the word is reached. *)
open Area_spec
open Figures_spec

type text = int list

(* {1 Words} *)

type word =
  | Number of Bigint.t
  | Shares_ | Largest_ | List_ | Yield_ | Rocks_ | Stage_ | Villages_
  | Mean_ | Intensity_ | By_rock | By_polygon | Gap_known | Gap_zero | Steps_
  | Degrees_ | Ring | Part | Polygon_ | Shape | Row | Map
  | Unknown

let[@def] blank (c : int) : bool = c = 32 || c = 10 || c = 9 || c = 13   (* blank, line feed, tab, return *)
let[@def] is_digit (c : int) : bool = 48 <= c && c <= 57

let[@def] rec same_text (a : text) (b : text) : bool =
  match a, b with [], [] -> true | x :: a, y :: b -> x = y && same_text a b | _ -> false

(* The value of the digits after [size], or -1 when another character stands among them. *)
let[@def] rec value (size : Bigint.t) (w : text) : Bigint.t = match w with [] -> size | c :: later -> if is_digit c then value (Bigint.add (Bigint.mul 10Z size) (Bigint.of_int (c - 48))) later else -1Z

(* A number is one or more digits, or a minus and then one or more digits. *)
let[@def] number (w : text) : word =
  match w with
  | [] -> Unknown
  | c :: later ->
    if c = 45 then
      (match later with [] -> Unknown | _ :: _ -> let v = value 0Z later in if Bigint.( < ) v 0Z then Unknown else Number (Bigint.neg v))
    else let v = value 0Z w in if Bigint.( < ) v 0Z then Unknown else Number v

(* The letters of the names, and each name with its letters:
   Shares_ shares, Largest_ largest, List_ list, Yield_ yield, Rocks_ rocks
   Stage_ stage, Villages_ villages, Mean_ mean, Intensity_ intensity, By_rock by-rock
   By_polygon by-polygon, Gap_known gap-known, Gap_zero gap-zero, Steps_ steps, Degrees_ degrees
   Ring ring, Part part, Polygon_ polygon, Shape shape, Row row
   Map map. *)
let[@def] letters (w : word) : text =
  match w with
  | Shares_ -> [115; 104; 97; 114; 101; 115]
  | Largest_ -> [108; 97; 114; 103; 101; 115; 116]
  | List_ -> [108; 105; 115; 116]
  | Yield_ -> [121; 105; 101; 108; 100]
  | Rocks_ -> [114; 111; 99; 107; 115]
  | Stage_ -> [115; 116; 97; 103; 101]
  | Villages_ -> [118; 105; 108; 108; 97; 103; 101; 115]
  | Mean_ -> [109; 101; 97; 110]
  | Intensity_ -> [105; 110; 116; 101; 110; 115; 105; 116; 121]
  | By_rock -> [98; 121; 45; 114; 111; 99; 107]
  | By_polygon -> [98; 121; 45; 112; 111; 108; 121; 103; 111; 110]
  | Gap_known -> [103; 97; 112; 45; 107; 110; 111; 119; 110]
  | Gap_zero -> [103; 97; 112; 45; 122; 101; 114; 111]
  | Steps_ -> [115; 116; 101; 112; 115]
  | Degrees_ -> [100; 101; 103; 114; 101; 101; 115]
  | Ring -> [114; 105; 110; 103]
  | Part -> [112; 97; 114; 116]
  | Polygon_ -> [112; 111; 108; 121; 103; 111; 110]
  | Shape -> [115; 104; 97; 112; 101]
  | Row -> [114; 111; 119]
  | Map -> [109; 97; 112]
  | Number _ | Unknown -> []

let[@def] is_name (w : text) (name : word) : bool = same_text w (letters name)
let[@def] word_of (w : text) : word =
  if is_name w Shares_ then Shares_
  else if is_name w Largest_ then Largest_
  else if is_name w List_ then List_
  else if is_name w Yield_ then Yield_
  else if is_name w Rocks_ then Rocks_
  else if is_name w Stage_ then Stage_
  else if is_name w Villages_ then Villages_
  else if is_name w Mean_ then Mean_
  else if is_name w Intensity_ then Intensity_
  else if is_name w By_rock then By_rock
  else if is_name w By_polygon then By_polygon
  else if is_name w Gap_known then Gap_known
  else if is_name w Gap_zero then Gap_zero
  else if is_name w Steps_ then Steps_
  else if is_name w Degrees_ then Degrees_
  else if is_name w Ring then Ring
  else if is_name w Part then Part
  else if is_name w Polygon_ then Polygon_
  else if is_name w Shape then Shape
  else if is_name w Row then Row
  else if is_name w Map then Map
  else number w

(* {1 What the words say} *)

(* What stands ready: numbers, rings, parts and rows that no word has taken, and what is made of them. [failed] says that
   a word stood where it cannot stand. *)
type state = {
  numbers : Bigint.t list; rings : corner list list; parts : shape; rows : Bigint.t list list;
  polygons : polygon list; shapes_read : shape list; maps : raster list;
  by_read : by option; gap_read : gap option; unit_read : (surface option); u_read : Bigint.t; asked : request option; failed : bool }

let[@def] start (_ : unit) : state =
  { numbers = []; rings = []; parts = []; rows = []; polygons = []; shapes_read = []; maps = []; by_read = None; gap_read = None; unit_read = None; u_read = 0Z;
    asked = None; failed = false }

(* The numbers two by two, x before y, before the corners [l]. A last one without another is left out, and [is_even] tells. *)
let[@def] rec corners (l : Bigint.t list) : corner list = match l with [] -> [] | x :: l -> (match l with [] -> [] | y :: later -> { x; y } :: corners later)
let[@def] rec is_even (l : Bigint.t list) : bool = match l with [] -> true | _ :: l -> (match l with [] -> false | _ :: later -> is_even later)

let[@def] none_left (s : state) : bool = (match s.numbers with [] -> true | _ -> false)
let[@def] no_rings (s : state) : bool = (match s.rings with [] -> true | _ -> false)
let[@def] no_parts (s : state) : bool = (match s.parts with [] -> true | _ -> false)
let[@def] no_rows (s : state) : bool = (match s.rows with [] -> true | _ -> false)
let[@def] unasked (s : state) : bool = (match s.asked with None -> true | Some _ -> false)
let[@def] fail (s : state) : state = { s with failed = true }

(* The first word of the text names the calculation, and the numbers and words up to the surface are its own. *)
let[@def] ask (s : state) (r : request) : state = { s with numbers = []; by_read = None; gap_read = None; maps = []; asked = Some r }
let[@def] plain (s : state) : bool = (match s.by_read, s.gap_read with None, None -> true | _ -> false)
let[@def] no_maps (s : state) : bool = (match s.maps with [] -> true | _ -> false)
(* The surface has been read, and nothing before it stands ready but numbers, a mode and maps. *)
let[@def] with_unit (s : state) : bool = (match s.unit_read with None -> false | Some _ -> true) && unasked s && no_rings s && no_parts s && no_rows s
(* The order of a text is: the calculation, the surface, polygons, shapes, maps. *)
let[@def] before_unit (s : state) : bool = (match s.unit_read with None -> true | Some _ -> false) && plain s
let[@def] among_shapes (s : state) : bool = before_unit s && no_rows s
let[@def] no_polygons (s : state) : bool = (match s.polygons with [] -> true | _ -> false)
let[@def] among_maps (s : state) : bool = before_unit s && no_rings s && no_parts s && no_polygons s && (match s.shapes_read with [] -> true | _ -> false)

let[@def] step (w : word) (s : state) : state =
  if s.failed || not (unasked s) then fail s
  else
    match w with
    | Number v -> { s with numbers = v :: s.numbers }
    | Ring -> if among_shapes s && is_even s.numbers then { s with numbers = []; rings = corners s.numbers :: s.rings } else fail s
    | Part -> if among_shapes s && none_left s then { s with rings = []; parts = s.rings :: s.parts } else fail s
    | Shape -> if among_shapes s && none_left s && no_rings s && no_polygons s then { s with parts = []; shapes_read = s.parts :: s.shapes_read } else fail s
    | Polygon_ ->
      if among_shapes s && no_rings s then (match s.numbers with [key] -> { s with numbers = []; parts = []; polygons = { key; parts = s.parts } :: s.polygons } | _ -> fail s) else fail s
    | Row -> if among_maps s then { s with numbers = []; rows = s.numbers :: s.rows } else fail s
    | Map ->
      if among_maps s then (match s.numbers with
       | [left; top; wide; high; rows; columns; per] ->
         { s with numbers = []; rows = []; maps = { of_grid = { left; top; wide; high; rows; columns }; per; values = s.rows } :: s.maps }
       | _ -> fail s) else fail s
    | Steps_ | Degrees_ ->
      if among_shapes s && no_rings s && no_parts s then
        (match s.numbers with
         | [u] -> { s with numbers = []; u_read = u; unit_read = Some (match w with Steps_ -> Steps | _ -> Degrees) }
         | _ -> fail s)
      else fail s
    | By_rock | By_polygon -> if with_unit s && none_left s && plain s then { s with by_read = Some (match w with By_rock -> Rock | _ -> Polygon) } else fail s
    | Gap_known | Gap_zero -> if with_unit s && none_left s && plain s then { s with gap_read = Some (match w with Gap_known -> Known | _ -> Zero) } else fail s
    | Shares_ -> if with_unit s && none_left s && plain s && no_maps s then ask s Shares else fail s
    | Villages_ -> if with_unit s && none_left s && plain s && no_maps s then ask s Villages else fail s
    | Largest_ | List_ | Yield_ | Stage_ ->
      if with_unit s && plain s && no_maps s then
        (match s.numbers with
         | [n; d] -> let f = { n; d } in ask s (match w with Largest_ -> Largest f | List_ -> Listed f | Yield_ -> Yield f | _ -> Stage f)
         | _ -> fail s)
      else fail s
    | Rocks_ ->
      if with_unit s && no_maps s then
        (match s.numbers, s.by_read, s.gap_read with [alluvium], Some by, None -> ask s (Rocks (alluvium, by)) | _ -> fail s)
      else fail s
    | Mean_ ->
      if with_unit s && plain s then
        (match s.numbers, s.maps with
         | [n; d], [m] -> ask s (Mean ({ n; d }, Raster m))
         | [n; d], [] -> ask s (Mean ({ n; d }, No_raster))
         | _ -> fail s)
      else fail s
    | Intensity_ ->
      if with_unit s then
        (match s.numbers, s.by_read, s.gap_read with [n; d], None, Some gap -> ask s (Intensity ({ n; d }, gap, s.maps)) | _ -> fail s)
      else fail s
    | Unknown -> fail s

(* {1 The text} *)

type scan = { letters_of : text; state : state }   (* the start of the word that is being read, and what follows it *)

let[@def] begun (_ : unit) : scan = { letters_of = []; state = start () }
let[@def] ended (s : scan) : state = match s.letters_of with [] -> s.state | _ -> step (word_of s.letters_of) s.state
let[@def] next (c : int) (s : scan) : scan = if blank c then { letters_of = []; state = ended s } else { letters_of = c :: s.letters_of; state = s.state }
let[@def] rec scanned (l : text) : scan = match l with [] -> begun () | c :: later -> next c (scanned later)

type read = Input of input | Unreadable

let[@def] input_of (s : state) : read =
  if s.failed then Unreadable
  else
    match s.asked, s.unit_read with
    | Some request, Some surface -> Input { surface; u = s.u_read; request; layer = s.polygons; shapes = s.shapes_read }
    | _ -> Unreadable

let[@def] reading (l : text) : read = input_of (ended (scanned l))

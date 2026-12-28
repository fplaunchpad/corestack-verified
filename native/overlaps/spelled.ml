(* Every input can be written as a text, and the reader gives it back. *)
open Area_spec
open Figures_spec
open Text

(* {1 Writing} *)

(* The digits of [v], which is not below 0, and then [rest]. *)
let[@def] rec digits (v : Bigint.t) (rest : text) : text =
  let c = 48 + (match Bigint.to_int_opt (Bigint.modulo v 10Z) with Some d -> d | None -> 0) in
  if Bigint.( < ) v 10Z then c :: rest else digits (Bigint.div v 10Z) (c :: rest)
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]
let[@def] written (v : Bigint.t) : text = if Bigint.( < ) v 0Z then 45 :: digits (Bigint.neg v) [] else digits v []

(* The word [w], a blank and then [rest]. *)
let[@def] rec spell (w : text) (rest : text) : text = match w with [] -> 32 :: rest | c :: later -> c :: spell later rest
let[@def] name (w : word) (rest : text) : text = spell (letters w) rest
let[@def] rec row (l : Bigint.t list) (rest : text) : text = match l with [] -> rest | v :: later -> spell (written v) (row later rest)

let[@def] rec flat_corners (r : corner list) : Bigint.t list = match r with [] -> [] | c :: later -> c.x :: c.y :: flat_corners later
let[@def] ring (r : corner list) (rest : text) : text = name Ring (row (flat_corners r) rest)
let[@def] rec rings (p : corner list list) (rest : text) : text = match p with [] -> rest | r :: later -> ring r (rings later rest)
let[@def] rec parts (w : shape) (rest : text) : text = match w with [] -> rest | p :: later -> name Part (rings p (parts later rest))
let[@def] rec shapes (l : shape list) (rest : text) : text = match l with [] -> rest | w :: later -> name Shape (parts w (shapes later rest))
let[@def] rec polygons (l : polygon list) (rest : text) : text = match l with [] -> rest | p :: later -> name Polygon_ (row [p.key] (parts p.parts (polygons later rest)))
let[@def] rec rows (l : Bigint.t list list) (rest : text) : text = match l with [] -> rest | r :: later -> name Row (row r (rows later rest))
let[@def] rec maps (l : raster list) (rest : text) : text =
  match l with
  | [] -> rest
  | m :: later -> let g = m.of_grid in name Map (row [g.left; g.top; g.wide; g.high; g.rows; g.columns; m.per] (rows m.values (maps later rest)))

let[@def] of_fraction (f : fraction) (rest : text) : text = row [f.n; f.d] rest
let[@def] asking (r : request) (rest : text) : text =
  match r with
  | Shares -> name Shares_ rest
  | Villages -> name Villages_ rest
  | Largest f -> name Largest_ (of_fraction f rest)
  | Listed f -> name List_ (of_fraction f rest)
  | Yield f -> name Yield_ (of_fraction f rest)
  | Stage f -> name Stage_ (of_fraction f rest)
  | Rocks (a, by) -> name Rocks_ (row [a] (name (match by with Rock -> By_rock | Polygon -> By_polygon) rest))
  | Mean (f, _) -> name Mean_ (of_fraction f rest)
  | Intensity (f, gap, _) -> name Intensity_ (of_fraction f (name (match gap with Known -> Gap_known | Zero -> Gap_zero) rest))

(* The calculation and what belongs to it, the surface and the unit, the layer, the shapes and the maps. *)
let[@def] spelled (i : input) : text =
  asking i.request (name (match i.surface with Steps -> Steps_ | Degrees -> Degrees_) (row [i.u] (polygons i.layer (shapes i.shapes (maps (rasters i.request) [])))))

(* {1 A word is read as itself} *)

let[@def] rec dense (w : text) : bool = match w with [] -> true | c :: later -> 33 <= c && dense later
let[@def] state_of (l : text) : state = ended (scanned l)

let rec (stands @ total) (w : {w : text | dense w}) (rest : text) : {u : unit | let s = scanned (spell w rest) in s.letters_of === w && s.state === state_of rest} =
  spell_def w rest; dense_def w; scanned_def (spell w rest); state_of_def rest;
  match w with [] -> blank_def 32; next_def 32 (scanned rest) | c :: later -> stands later rest; blank_def c; next_def c (scanned (spell later rest))
let (taken @ total) (w : {w : text | dense w && (match w with [] -> false | _ -> true)}) (rest : text) : {u : unit | state_of (spell w rest) === step (word_of w) (state_of rest)} =
  stands w rest; state_of_def (spell w rest); ended_def (scanned (spell w rest))

let rec (same_self @ total) (a : text) : {u : unit | same_text a a} = same_text_def a a; match a with [] -> () | _ :: later -> same_self later
let rec (same_is @ total) (a : text) (b : text) : {u : unit | not (same_text a b) || a === b} =
  same_text_def a b; match a, b with x :: a, y :: b -> same_is a b | _ -> ()

let[@def] is_named (w : word) : bool = match w with Number _ | Unknown -> false | _ -> true

(* No text is two names, and none is a number. *)
let (not_name @ total) (w : text) (n : {n : word | not (letters n === w)}) : {u : unit | not (is_name w n)} = is_name_def w n; same_is w (letters n)
let (is_shares_ @ total) () : {u : unit | word_of (letters Shares_) === Shares_} =
  let w = letters Shares_ in letters_def Shares_; word_of_def w;  is_name_def w Shares_; same_self w
let (is_largest_ @ total) () : {u : unit | word_of (letters Largest_) === Largest_} =
  let w = letters Largest_ in letters_def Largest_; word_of_def w; letters_def Shares_; not_name w Shares_; is_name_def w Largest_; same_self w
let (is_list_ @ total) () : {u : unit | word_of (letters List_) === List_} =
  let w = letters List_ in letters_def List_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; is_name_def w List_; same_self w
let (is_yield_ @ total) () : {u : unit | word_of (letters Yield_) === Yield_} =
  let w = letters Yield_ in letters_def Yield_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; is_name_def w Yield_; same_self w
let (is_rocks_ @ total) () : {u : unit | word_of (letters Rocks_) === Rocks_} =
  let w = letters Rocks_ in letters_def Rocks_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; is_name_def w Rocks_; same_self w
let (is_stage_ @ total) () : {u : unit | word_of (letters Stage_) === Stage_} =
  let w = letters Stage_ in letters_def Stage_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; is_name_def w Stage_; same_self w
let (is_villages_ @ total) () : {u : unit | word_of (letters Villages_) === Villages_} =
  let w = letters Villages_ in letters_def Villages_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; is_name_def w Villages_; same_self w
let (is_mean_ @ total) () : {u : unit | word_of (letters Mean_) === Mean_} =
  let w = letters Mean_ in letters_def Mean_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; is_name_def w Mean_; same_self w
let (is_intensity_ @ total) () : {u : unit | word_of (letters Intensity_) === Intensity_} =
  let w = letters Intensity_ in letters_def Intensity_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; is_name_def w Intensity_; same_self w
let (is_by_rock @ total) () : {u : unit | word_of (letters By_rock) === By_rock} =
  let w = letters By_rock in letters_def By_rock; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; is_name_def w By_rock; same_self w
let (is_by_polygon @ total) () : {u : unit | word_of (letters By_polygon) === By_polygon} =
  let w = letters By_polygon in letters_def By_polygon; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; is_name_def w By_polygon; same_self w
let (is_gap_known @ total) () : {u : unit | word_of (letters Gap_known) === Gap_known} =
  let w = letters Gap_known in letters_def Gap_known; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; is_name_def w Gap_known; same_self w
let (is_gap_zero @ total) () : {u : unit | word_of (letters Gap_zero) === Gap_zero} =
  let w = letters Gap_zero in letters_def Gap_zero; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; is_name_def w Gap_zero; same_self w
let (is_steps_ @ total) () : {u : unit | word_of (letters Steps_) === Steps_} =
  let w = letters Steps_ in letters_def Steps_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; is_name_def w Steps_; same_self w
let (is_degrees_ @ total) () : {u : unit | word_of (letters Degrees_) === Degrees_} =
  let w = letters Degrees_ in letters_def Degrees_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; is_name_def w Degrees_; same_self w
let (is_ring @ total) () : {u : unit | word_of (letters Ring) === Ring} =
  let w = letters Ring in letters_def Ring; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; is_name_def w Ring; same_self w
let (is_part @ total) () : {u : unit | word_of (letters Part) === Part} =
  let w = letters Part in letters_def Part; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; is_name_def w Part; same_self w
let (is_polygon_ @ total) () : {u : unit | word_of (letters Polygon_) === Polygon_} =
  let w = letters Polygon_ in letters_def Polygon_; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; is_name_def w Polygon_; same_self w
let (is_shape @ total) () : {u : unit | word_of (letters Shape) === Shape} =
  let w = letters Shape in letters_def Shape; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; letters_def Polygon_; not_name w Polygon_; is_name_def w Shape; same_self w
let (is_row @ total) () : {u : unit | word_of (letters Row) === Row} =
  let w = letters Row in letters_def Row; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; letters_def Polygon_; not_name w Polygon_; letters_def Shape; not_name w Shape; is_name_def w Row; same_self w
let (is_map @ total) () : {u : unit | word_of (letters Map) === Map} =
  let w = letters Map in letters_def Map; word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; letters_def Polygon_; not_name w Polygon_; letters_def Shape; not_name w Shape; letters_def Row; not_name w Row; is_name_def w Map; same_self w

let (named @ total) (w : {w : word | is_named w}) : {u : unit | word_of (letters w) === w} =
  is_named_def w;
  match w with
  | Shares_ -> is_shares_ ()
  | Largest_ -> is_largest_ ()
  | List_ -> is_list_ ()
  | Yield_ -> is_yield_ ()
  | Rocks_ -> is_rocks_ ()
  | Stage_ -> is_stage_ ()
  | Villages_ -> is_villages_ ()
  | Mean_ -> is_mean_ ()
  | Intensity_ -> is_intensity_ ()
  | By_rock -> is_by_rock ()
  | By_polygon -> is_by_polygon ()
  | Gap_known -> is_gap_known ()
  | Gap_zero -> is_gap_zero ()
  | Steps_ -> is_steps_ ()
  | Degrees_ -> is_degrees_ ()
  | Ring -> is_ring ()
  | Part -> is_part ()
  | Polygon_ -> is_polygon_ ()
  | Shape -> is_shape ()
  | Row -> is_row ()
  | Map -> is_map ()
  | Number _ | Unknown -> ()

let (dense_name @ total) (w : {w : word | is_named w}) : {u : unit | dense (letters w) && (match letters w with [] -> false | _ -> true)} =
  is_named_def w; letters_def w; dense_def [];
  match w with
  | Shares_ -> dense_def [115; 104; 97; 114; 101; 115]; dense_def [104; 97; 114; 101; 115]; dense_def [97; 114; 101; 115]; dense_def [114; 101; 115]; dense_def [101; 115]; dense_def [115]
  | Largest_ -> dense_def [108; 97; 114; 103; 101; 115; 116]; dense_def [97; 114; 103; 101; 115; 116]; dense_def [114; 103; 101; 115; 116]; dense_def [103; 101; 115; 116]; dense_def [101; 115; 116]; dense_def [115; 116]; dense_def [116]
  | List_ -> dense_def [108; 105; 115; 116]; dense_def [105; 115; 116]; dense_def [115; 116]; dense_def [116]
  | Yield_ -> dense_def [121; 105; 101; 108; 100]; dense_def [105; 101; 108; 100]; dense_def [101; 108; 100]; dense_def [108; 100]; dense_def [100]
  | Rocks_ -> dense_def [114; 111; 99; 107; 115]; dense_def [111; 99; 107; 115]; dense_def [99; 107; 115]; dense_def [107; 115]; dense_def [115]
  | Stage_ -> dense_def [115; 116; 97; 103; 101]; dense_def [116; 97; 103; 101]; dense_def [97; 103; 101]; dense_def [103; 101]; dense_def [101]
  | Villages_ -> dense_def [118; 105; 108; 108; 97; 103; 101; 115]; dense_def [105; 108; 108; 97; 103; 101; 115]; dense_def [108; 108; 97; 103; 101; 115]; dense_def [108; 97; 103; 101; 115]; dense_def [97; 103; 101; 115]; dense_def [103; 101; 115]; dense_def [101; 115]; dense_def [115]
  | Mean_ -> dense_def [109; 101; 97; 110]; dense_def [101; 97; 110]; dense_def [97; 110]; dense_def [110]
  | Intensity_ -> dense_def [105; 110; 116; 101; 110; 115; 105; 116; 121]; dense_def [110; 116; 101; 110; 115; 105; 116; 121]; dense_def [116; 101; 110; 115; 105; 116; 121]; dense_def [101; 110; 115; 105; 116; 121]; dense_def [110; 115; 105; 116; 121]; dense_def [115; 105; 116; 121]; dense_def [105; 116; 121]; dense_def [116; 121]; dense_def [121]
  | By_rock -> dense_def [98; 121; 45; 114; 111; 99; 107]; dense_def [121; 45; 114; 111; 99; 107]; dense_def [45; 114; 111; 99; 107]; dense_def [114; 111; 99; 107]; dense_def [111; 99; 107]; dense_def [99; 107]; dense_def [107]
  | By_polygon -> dense_def [98; 121; 45; 112; 111; 108; 121; 103; 111; 110]; dense_def [121; 45; 112; 111; 108; 121; 103; 111; 110]; dense_def [45; 112; 111; 108; 121; 103; 111; 110]; dense_def [112; 111; 108; 121; 103; 111; 110]; dense_def [111; 108; 121; 103; 111; 110]; dense_def [108; 121; 103; 111; 110]; dense_def [121; 103; 111; 110]; dense_def [103; 111; 110]; dense_def [111; 110]; dense_def [110]
  | Gap_known -> dense_def [103; 97; 112; 45; 107; 110; 111; 119; 110]; dense_def [97; 112; 45; 107; 110; 111; 119; 110]; dense_def [112; 45; 107; 110; 111; 119; 110]; dense_def [45; 107; 110; 111; 119; 110]; dense_def [107; 110; 111; 119; 110]; dense_def [110; 111; 119; 110]; dense_def [111; 119; 110]; dense_def [119; 110]; dense_def [110]
  | Gap_zero -> dense_def [103; 97; 112; 45; 122; 101; 114; 111]; dense_def [97; 112; 45; 122; 101; 114; 111]; dense_def [112; 45; 122; 101; 114; 111]; dense_def [45; 122; 101; 114; 111]; dense_def [122; 101; 114; 111]; dense_def [101; 114; 111]; dense_def [114; 111]; dense_def [111]
  | Steps_ -> dense_def [115; 116; 101; 112; 115]; dense_def [116; 101; 112; 115]; dense_def [101; 112; 115]; dense_def [112; 115]; dense_def [115]
  | Degrees_ -> dense_def [100; 101; 103; 114; 101; 101; 115]; dense_def [101; 103; 114; 101; 101; 115]; dense_def [103; 114; 101; 101; 115]; dense_def [114; 101; 101; 115]; dense_def [101; 101; 115]; dense_def [101; 115]; dense_def [115]
  | Ring -> dense_def [114; 105; 110; 103]; dense_def [105; 110; 103]; dense_def [110; 103]; dense_def [103]
  | Part -> dense_def [112; 97; 114; 116]; dense_def [97; 114; 116]; dense_def [114; 116]; dense_def [116]
  | Polygon_ -> dense_def [112; 111; 108; 121; 103; 111; 110]; dense_def [111; 108; 121; 103; 111; 110]; dense_def [108; 121; 103; 111; 110]; dense_def [121; 103; 111; 110]; dense_def [103; 111; 110]; dense_def [111; 110]; dense_def [110]
  | Shape -> dense_def [115; 104; 97; 112; 101]; dense_def [104; 97; 112; 101]; dense_def [97; 112; 101]; dense_def [112; 101]; dense_def [101]
  | Row -> dense_def [114; 111; 119]; dense_def [111; 119]; dense_def [119]
  | Map -> dense_def [109; 97; 112]; dense_def [97; 112]; dense_def [112]
  | Number _ | Unknown -> ()

let (reads_name @ total) (w : {w : word | is_named w}) (rest : text) : {u : unit | state_of (name w rest) === step w (state_of rest)} =
  name_def w rest; dense_name w; named w; taken (letters w) rest

(* {1 A number is read as itself} *)

type natural = {v : Bigint.t | Bigint.( <= ) 0Z v}

let rec (digits_say @ total) (v : natural) (rest : text) :
    {u : unit | value 0Z (digits v rest) = value v rest && (match digits v rest with c :: _ -> 48 <= c && c <= 57 | [] -> false) && (not (dense rest) || dense (digits v rest))} =
  digits_def v rest;
  let last = Bigint.modulo v 10Z in
  let c = 48 + (match Bigint.to_int_opt last with Some d -> d | None -> 0) in
  is_digit_def c; dense_def (c :: rest);
  if Bigint.( < ) v 10Z then value_def 0Z (c :: rest)
  else begin
    let q = Bigint.div v 10Z in
    digits_say q (c :: rest); value_def q (c :: rest)
  end
[@@decreases if Bigint.( < ) v 0Z then 0Z else v]

(* A text that begins with a digit or a minus is no name. *)
let (no_name @ total) (w : {w : text | match w with [] -> false | c :: _ -> c < 58}) : {u : unit | word_of w === number w} =
  word_of_def w; letters_def Shares_; not_name w Shares_; letters_def Largest_; not_name w Largest_; letters_def List_; not_name w List_; letters_def Yield_; not_name w Yield_; letters_def Rocks_; not_name w Rocks_; letters_def Stage_; not_name w Stage_; letters_def Villages_; not_name w Villages_; letters_def Mean_; not_name w Mean_; letters_def Intensity_; not_name w Intensity_; letters_def By_rock; not_name w By_rock; letters_def By_polygon; not_name w By_polygon; letters_def Gap_known; not_name w Gap_known; letters_def Gap_zero; not_name w Gap_zero; letters_def Steps_; not_name w Steps_; letters_def Degrees_; not_name w Degrees_; letters_def Ring; not_name w Ring; letters_def Part; not_name w Part; letters_def Polygon_; not_name w Polygon_; letters_def Shape; not_name w Shape; letters_def Row; not_name w Row; letters_def Map; not_name w Map; ()

let (number_word @ total) (v : Bigint.t) : {u : unit | word_of (written v) === Number v && dense (written v) && (match written v with [] -> false | _ -> true)} =
  written_def v; let w = written v in dense_def []; number_def w;
  let size = if Bigint.( < ) v 0Z then Bigint.neg v else v in
  digits_say size []; value_def size []; no_name w; dense_def (45 :: digits size [])

let (reads_number @ total) (v : Bigint.t) (rest : text) : {u : unit | state_of (spell (written v) rest) === step (Number v) (state_of rest)} =
  number_word v; taken (written v) rest

(* {1 Lists} *)

let[@def] fresh (s : state) : bool = not s.failed && unasked s

let[@def] rec joined_numbers (l : Bigint.t list) (m : Bigint.t list) : Bigint.t list = match l with [] -> m | v :: later -> v :: joined_numbers later m
let rec (joined_none @ total) (l : Bigint.t list) : {u : unit | joined_numbers l [] === l} = joined_numbers_def l []; match l with [] -> () | _ :: later -> joined_none later

let rec (reads_row @ total) (l : Bigint.t list) (rest : {r : text | fresh (state_of r)}) :
    {u : unit | let s = state_of rest in state_of (row l rest) === { s with numbers = joined_numbers l s.numbers } && fresh (state_of (row l rest))} =
  row_def l rest; joined_numbers_def l (state_of rest).numbers; fresh_def (state_of rest); fresh_def (state_of (row l rest)); unasked_def (state_of rest); unasked_def (state_of (row l rest));
  match l with
  | [] -> ()
  | v :: later -> reads_row later rest; fresh_def (state_of (row later rest)); reads_number v (row later rest); step_def (Number v) (state_of (row later rest))

(* No number, ring or part stands ready. *)
let[@def] clear (s : state) : bool = fresh s && none_left s && no_rings s && no_parts s

let rec (corners_back @ total) (r : corner list) : {u : unit | corners (flat_corners r) === r && is_even (flat_corners r)} =
  flat_corners_def r; corners_def (flat_corners r); is_even_def (flat_corners r);
  match r with [] -> () | c :: later -> corners_back later

type ready = {r : text | let s = state_of r in fresh s && none_left s}

(* Rings before [rest] are added to those that stand ready. *)
let[@def] rec rings_then (p : corner list list) (l : corner list list) : corner list list = match p with [] -> l | r :: later -> r :: rings_then later l
let rec (rings_none @ total) (p : corner list list) : {u : unit | rings_then p [] === p} = rings_then_def p []; match p with [] -> () | _ :: later -> rings_none later

let rec (reads_rings @ total) (p : corner list list) (rest : ready) :
    {u : unit | let s = state_of rest in let r = state_of (rings p rest) in r === { s with rings = rings_then p s.rings } && fresh r && none_left r} =
  rings_def p rest; let s = state_of rest in rings_then_def p s.rings; none_left_def s;
  match p with
  | [] -> ()
  | r :: later ->
    reads_rings later rest; let t = rings later rest in let s1 = state_of t in none_left_def s1; ring_def r t;
    let l = flat_corners r in
    reads_row l t; joined_none l; is_named_def Ring; reads_name Ring (row l t); let s2 = state_of (row l t) in fresh_def s2; step_def Ring s2; corners_back r;
    let s3 = state_of (rings p rest) in fresh_def s3; none_left_def s3; unasked_def s3; unasked_def s2

let[@def] rec parts_then (w : shape) (l : shape) : shape = match w with [] -> l | p :: later -> p :: parts_then later l
let rec (parts_none @ total) (w : shape) : {u : unit | parts_then w [] === w} = parts_then_def w []; match w with [] -> () | _ :: later -> parts_none later

type open_text = {r : text | let s = state_of r in fresh s && none_left s && no_rings s}

let rec (reads_parts @ total) (w : shape) (rest : open_text) :
    {u : unit | let s = state_of rest in let r = state_of (parts w rest) in r === { s with parts = parts_then w s.parts } && fresh r && none_left r && no_rings r} =
  parts_def w rest; let s = state_of rest in parts_then_def w s.parts; no_rings_def s; none_left_def s;
  match w with
  | [] -> ()
  | p :: later ->
    reads_parts later rest; let t = parts later rest in let s1 = state_of t in no_rings_def s1; reads_rings p t; rings_none p;
    let s2 = state_of (rings p t) in is_named_def Part; reads_name Part (rings p t); fresh_def s2; step_def Part s2; none_left_def s2;
    let s3 = state_of (parts w rest) in fresh_def s3; none_left_def s3; no_rings_def s3; unasked_def s3; unasked_def s2

(* Nothing stands ready but shapes, polygons and maps. *)
type clear_text = {r : text | clear (state_of r)}

let[@def] rec shapes_then (l : shape list) (m : shape list) : shape list = match l with [] -> m | w :: later -> w :: shapes_then later m
let rec (shapes_none @ total) (l : shape list) : {u : unit | shapes_then l [] === l} = shapes_then_def l []; match l with [] -> () | _ :: later -> shapes_none later
let rec (reads_shapes @ total) (l : shape list) (rest : clear_text) :
    {u : unit | let s = state_of rest in let r = state_of (shapes l rest) in r === { s with shapes_read = shapes_then l s.shapes_read } && clear r} =
  shapes_def l rest; let s = state_of rest in shapes_then_def l s.shapes_read;
  match l with
  | [] -> ()
  | w :: later ->
    reads_shapes later rest; let t = shapes later rest in let s1 = state_of t in clear_def s1; no_parts_def s1; reads_parts w t; parts_none w;
    let s2 = state_of (parts w t) in is_named_def Shape; reads_name Shape (parts w t); fresh_def s2; step_def Shape s2;
    let s3 = state_of (shapes l rest) in clear_def s3; fresh_def s3; none_left_def s3; no_rings_def s3; no_parts_def s3; unasked_def s3; unasked_def s2; no_rings_def s2; none_left_def s2

let[@def] rec polygons_then (l : polygon list) (m : polygon list) : polygon list = match l with [] -> m | p :: later -> p :: polygons_then later m
let rec (polygons_none @ total) (l : polygon list) : {u : unit | polygons_then l [] === l} = polygons_then_def l []; match l with [] -> () | _ :: later -> polygons_none later
let rec (reads_polygons @ total) (l : polygon list) (rest : clear_text) :
    {u : unit | let s = state_of rest in let r = state_of (polygons l rest) in r === { s with polygons = polygons_then l s.polygons } && clear r} =
  polygons_def l rest; let s = state_of rest in polygons_then_def l s.polygons;
  match l with
  | [] -> ()
  | p :: later ->
    reads_polygons later rest; let t = polygons later rest in let s1 = state_of t in clear_def s1; no_parts_def s1; reads_parts p.parts t; parts_none p.parts;
    let q = parts p.parts t in let s2 = state_of q in none_left_def s2; reads_row [p.key] q; joined_none [p.key];
    let s4 = state_of (row [p.key] q) in is_named_def Polygon_; reads_name Polygon_ (row [p.key] q); fresh_def s4; step_def Polygon_ s4; no_rings_def s4; no_rings_def s2;
    let s3 = state_of (polygons l rest) in clear_def s3; fresh_def s3; none_left_def s3; no_rings_def s3; no_parts_def s3; unasked_def s3; unasked_def s4

(* {1 Maps} *)

let[@def] rec rows_then (l : Bigint.t list list) (m : Bigint.t list list) : Bigint.t list list = match l with [] -> m | r :: later -> r :: rows_then later m
let rec (rows_none @ total) (l : Bigint.t list list) : {u : unit | rows_then l [] === l} = rows_then_def l []; match l with [] -> () | _ :: later -> rows_none later
let rec (reads_rows @ total) (l : Bigint.t list list) (rest : clear_text) :
    {u : unit | let s = state_of rest in let r = state_of (rows l rest) in r === { s with rows = rows_then l s.rows } && clear r} =
  rows_def l rest; let s = state_of rest in rows_then_def l s.rows;
  match l with
  | [] -> ()
  | w :: later ->
    reads_rows later rest; let t = rows later rest in let s1 = state_of t in clear_def s1; none_left_def s1; reads_row w t; joined_none w;
    let s2 = state_of (row w t) in is_named_def Row; reads_name Row (row w t); fresh_def s2; step_def Row s2;
    let s3 = state_of (rows l rest) in clear_def s3; fresh_def s3; none_left_def s3; no_rings_def s3; no_parts_def s3; no_rings_def s1; no_parts_def s1; unasked_def s3; unasked_def s2

let[@def] rec maps_then (l : raster list) (m : raster list) : raster list = match l with [] -> m | p :: later -> p :: maps_then later m
let rec (maps_none @ total) (l : raster list) : {u : unit | maps_then l [] === l} = maps_then_def l []; match l with [] -> () | _ :: later -> maps_none later
let rec (reads_maps @ total) (l : raster list) (rest : {r : text | clear (state_of r) && no_rows (state_of r)}) :
    {u : unit | let s = state_of rest in let r = state_of (maps l rest) in r === { s with maps = maps_then l s.maps } && clear r && no_rows r} =
  maps_def l rest; let s = state_of rest in maps_then_def l s.maps;
  match l with
  | [] -> ()
  | m :: later ->
    reads_maps later rest; let t = maps later rest in let s1 = state_of t in no_rows_def s1; reads_rows m.values t; rows_none m.values;
    let q = rows m.values t in let s2 = state_of q in clear_def s2; none_left_def s2;
    let g = m.of_grid in let n = [g.left; g.top; g.wide; g.high; g.rows; g.columns; m.per] in reads_row n q; joined_none n;
    let s4 = state_of (row n q) in is_named_def Map; reads_name Map (row n q); fresh_def s4; step_def Map s4;
    let s3 = state_of (maps l rest) in clear_def s3; fresh_def s3; none_left_def s3; no_rings_def s3; no_parts_def s3; no_rows_def s3; no_rings_def s2; no_parts_def s2; unasked_def s3; unasked_def s4

(* {1 The whole text} *)

type set = {s : state | fresh s && none_left s && plain s && with_unit s && not s.no_map}

let (reads_fraction @ total) (f : fraction) (rest : {r : text | let s = state_of r in fresh s && none_left s}) :
    {u : unit | let s = state_of rest in let r = state_of (of_fraction f rest) in r === { s with numbers = [f.n; f.d] } && fresh r} =
  of_fraction_def f rest; none_left_def (state_of rest); reads_row [f.n; f.d] rest; joined_none [f.n; f.d]


let (reads_asking @ total) (i : input) (rest : {r : text | let s = state_of r in fresh s && none_left s && plain s && with_unit s && not s.no_map
      && s.unit_read === Some i.surface && s.u_read = i.u && s.polygons === i.layer && s.shapes_read === i.shapes && s.maps === rasters i.request}) :
    {u : unit | input_of (state_of (asking i.request rest)) === Input i} =
  let s = state_of rest in fresh_def s; unasked_def s; none_left_def s; plain_def s; with_unit_def s; no_maps_def s;
  asking_def i.request rest; rasters_def i.request; input_of_def (state_of (asking i.request rest));
  let word (w : {w : word | is_named w}) (t : text) (r : request) : {u : unit | state_of (name w t) === step w (state_of t) && ask (state_of t) r === { (state_of t) with numbers = []; by_read = None; gap_read = None; maps = []; asked = Some r }} =
    reads_name w t; ask_def (state_of t) r in
  let r = i.request in
  match r with
  | Shares -> is_named_def Shares_; word Shares_ rest r; step_def Shares_ s
  | Villages -> is_named_def Villages_; word Villages_ rest r; step_def Villages_ s
  | Largest f ->
    let t = of_fraction f rest in let q = state_of t in reads_fraction f rest; is_named_def Largest_; word Largest_ t r; step_def Largest_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Listed f ->
    let t = of_fraction f rest in let q = state_of t in reads_fraction f rest; is_named_def List_; word List_ t r; step_def List_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Yield f ->
    let t = of_fraction f rest in let q = state_of t in reads_fraction f rest; is_named_def Yield_; word Yield_ t r; step_def Yield_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Stage f ->
    let t = of_fraction f rest in let q = state_of t in reads_fraction f rest; is_named_def Stage_; word Stage_ t r; step_def Stage_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Rocks (a, by) ->
    let w = (match by with Rock -> By_rock | Polygon -> By_polygon) in is_named_def w; reads_name w rest; step_def w s;
    let t = name w rest in let q = state_of t in fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q;
    reads_row [a] t; joined_none [a]; let v = row [a] t in let p = state_of v in fresh_def p; unasked_def p; none_left_def p; plain_def p; with_unit_def p; no_maps_def p;
    is_named_def Rocks_; word Rocks_ v r; step_def Rocks_ p
  | Mean (f, m) ->
    let t = of_fraction f rest in let q = state_of t in reads_fraction f rest; is_named_def Mean_; word Mean_ t r; step_def Mean_ q; fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q
  | Intensity (f, gap, _) ->
    let w = (match gap with Known -> Gap_known | Zero -> Gap_zero) in is_named_def w; reads_name w rest; step_def w s;
    let t = name w rest in let q = state_of t in fresh_def q; unasked_def q; none_left_def q; plain_def q; with_unit_def q; no_maps_def q;
    let v = of_fraction f t in let p = state_of v in reads_fraction f t; fresh_def p; unasked_def p; none_left_def p; plain_def p; with_unit_def p; no_maps_def p;
    is_named_def Intensity_; word Intensity_ v r; step_def Intensity_ p

(* **Every input is read as it is written.** *)
let (round @ total) (i : input) : {u : unit | reading (spelled i) === Input i} =
  spelled_def i; reading_def (spelled i);
  let s0 = state_of [] in state_of_def []; scanned_def []; ended_def (scanned []); start_def ();
  clear_def s0; fresh_def s0; unasked_def s0; none_left_def s0; plain_def s0; with_unit_def s0; no_maps_def s0; no_rings_def s0; no_parts_def s0; no_rows_def s0;
  let l = rasters i.request in let t1 = maps l [] in reads_maps l []; maps_none l;
  let t2 = shapes i.shapes t1 in reads_shapes i.shapes t1; shapes_none i.shapes;
  let t3 = polygons i.layer t2 in reads_polygons i.layer t2; polygons_none i.layer;
  let s3 = state_of t3 in clear_def s3; fresh_def s3; unasked_def s3; none_left_def s3; plain_def s3; with_unit_def s3; no_maps_def s3;
  reads_row [i.u] t3; joined_none [i.u];
  let t4 = row [i.u] t3 in let s4 = state_of t4 in fresh_def s4; unasked_def s4; none_left_def s4; plain_def s4; with_unit_def s4; no_maps_def s4; no_rings_def s4; no_parts_def s4; no_rows_def s4; no_rings_def s3; no_parts_def s3; no_rows_def s3;
  no_rows_def (state_of t1); no_rows_def (state_of t2);
  let w = (match i.surface with Steps -> Steps_ | Degrees -> Degrees_) in is_named_def w; reads_name w t4; step_def w s4;
  let t5 = name w t4 in let s5 = state_of t5 in fresh_def s5; unasked_def s5; none_left_def s5; plain_def s5; with_unit_def s5; no_maps_def s5;
  reads_asking i t5; let t6 = asking i.request t5 in state_of_def t6

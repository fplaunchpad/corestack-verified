(* The lines that are given out, and their characters. Definition, and the program runs it as it stands. *)
open Area_spec
open Figures_spec
open Text

(* {1 Cells}  A line is a list of names and numbers. *)

type name =
  | W_area | W_key | W_open | W_double | W_none | W_largest | W_tie | W_enough | W_whole | W_known | W_over_known | W_rock
  | W_dominant | W_class | W_polygon | W_village | W_year | W_mean | W_refused | W_unsound | W_yes | W_no | W_dash
  | W_alluvium | W_hard_rock | W_no_data | W_corner | W_no_area | W_unreadable | W_unit | W_layer_corner | W_number
  | W_no_map | W_no_pixel | W_codes | W_grid_range | W_other_grid | W_limit | W_degrees

type cell = Name of name | Digits of Bigint.t

let[@def] spelling (x : name) : text =
  match x with
  | W_area -> [97; 114; 101; 97]   (* area *)
  | W_key -> [107; 101; 121]   (* key *)
  | W_open -> [111; 112; 101; 110]   (* open *)
  | W_double -> [100; 111; 117; 98; 108; 101]   (* double *)
  | W_none -> [110; 111; 110; 101]   (* none *)
  | W_largest -> [108; 97; 114; 103; 101; 115; 116]   (* largest *)
  | W_tie -> [116; 105; 101]   (* tie *)
  | W_enough -> [101; 110; 111; 117; 103; 104]   (* enough *)
  | W_whole -> [119; 104; 111; 108; 101]   (* whole *)
  | W_known -> [107; 110; 111; 119; 110]   (* known *)
  | W_over_known -> [111; 118; 101; 114; 45; 107; 110; 111; 119; 110]   (* over-known *)
  | W_rock -> [114; 111; 99; 107]   (* rock *)
  | W_dominant -> [100; 111; 109; 105; 110; 97; 110; 116]   (* dominant *)
  | W_class -> [99; 108; 97; 115; 115]   (* class *)
  | W_polygon -> [112; 111; 108; 121; 103; 111; 110]   (* polygon *)
  | W_village -> [118; 105; 108; 108; 97; 103; 101]   (* village *)
  | W_year -> [121; 101; 97; 114]   (* year *)
  | W_mean -> [109; 101; 97; 110]   (* mean *)
  | W_refused -> [114; 101; 102; 117; 115; 101; 100]   (* refused *)
  | W_unsound -> [117; 110; 115; 111; 117; 110; 100]   (* unsound *)
  | W_yes -> [121; 101; 115]   (* yes *)
  | W_no -> [110; 111]   (* no *)
  | W_dash -> [45]   (* - *)
  | W_alluvium -> [97; 108; 108; 117; 118; 105; 117; 109]   (* alluvium *)
  | W_hard_rock -> [104; 97; 114; 100; 45; 114; 111; 99; 107]   (* hard-rock *)
  | W_no_data -> [110; 111; 45; 100; 97; 116; 97]   (* no-data *)
  | W_corner -> [99; 111; 114; 110; 101; 114]   (* corner *)
  | W_no_area -> [110; 111; 45; 97; 114; 101; 97]   (* no-area *)
  | W_unreadable -> [117; 110; 114; 101; 97; 100; 97; 98; 108; 101]   (* unreadable *)
  | W_unit -> [117; 110; 105; 116]   (* unit *)
  | W_layer_corner -> [108; 97; 121; 101; 114; 45; 99; 111; 114; 110; 101; 114]   (* layer-corner *)
  | W_number -> [110; 117; 109; 98; 101; 114]   (* number *)
  | W_no_map -> [110; 111; 45; 109; 97; 112]   (* no-map *)
  | W_no_pixel -> [110; 111; 45; 112; 105; 120; 101; 108]   (* no-pixel *)
  | W_codes -> [99; 111; 100; 101; 115]   (* codes *)
  | W_grid_range -> [103; 114; 105; 100; 45; 114; 97; 110; 103; 101]   (* grid-range *)
  | W_other_grid -> [111; 116; 104; 101; 114; 45; 103; 114; 105; 100]   (* other-grid *)
  | W_limit -> [108; 105; 109; 105; 116]   (* limit *)
  | W_degrees -> [100; 101; 103; 114; 101; 101; 115]   (* degrees *)

let[@def] maybe (v : Bigint.t option) : cell = match v with None -> Name W_dash | Some v -> Digits v
let[@def] yes (b : bool) : cell = if b then Name W_yes else Name W_no

(* {1 The lines}  [n] is the number of the shape, from 1. *)

let[@def] key_line (x : name) (n : Bigint.t) (l : line) : cell list = [Digits n; Name x; Digits l.key_is; maybe l.area_is; Digits l.share_is]
let[@def] rec key_lines (x : name) (n : Bigint.t) (l : line list) (rest : cell list list) : cell list list =
  match l with [] -> rest | r :: later -> key_line x n r :: key_lines x n later rest
let[@def] rec village_lines (n : Bigint.t) (l : village list) (rest : cell list list) : cell list list =
  match l with [] -> rest | v :: later -> [Digits n; Name W_village; Digits v.village; Digits v.metres; Digits v.its_share] :: village_lines n later rest
let[@def] rec year_lines (n : Bigint.t) (k : Bigint.t) (l : year list) (rest : cell list list) : cell list list =
  match l with
  | [] -> rest
  | y :: later ->
    (match y.crop with
     | None -> [Digits n; Name W_year; Digits k; Digits y.known_is; Name W_dash; Name W_dash]
     | Some c -> [Digits n; Name W_year; Digits k; Digits y.known_is; Digits c.crop_share; Digits c.intensity]) :: year_lines n (Bigint.add k 1Z) later rest

let[@def] class_name (c : Bigint.t) : name = if c = 1Z then W_alluvium else if c = 2Z then W_hard_rock else W_no_data

(* The lines of a shape, and then [rest]. *)
let[@def] figure_lines (n : Bigint.t) (f : figures) (rest : cell list list) : cell list list =
  match f with
  | Shares_are r -> [Digits n; Name W_area; maybe r.area] :: key_lines W_key n r.lines ([Digits n; Name W_open; Digits r.open_is] :: [Digits n; Name W_double; Digits r.double_is] :: rest)
  | Largest_is None -> [Digits n; Name W_none] :: rest
  | Largest_is (Some x) -> key_line W_largest n x.most_is :: [Digits n; Name W_tie; yes x.most_tie] :: [Digits n; Name W_enough; yes x.is_enough] :: rest
  | List_is l -> (match l with [] -> [Digits n; Name W_none] :: rest | _ -> key_lines W_key n l rest)
  | Yield_is r ->
    [Digits n; Name W_whole; Digits r.over_whole] :: [Digits n; Name W_known; Digits r.known_share] :: [Digits n; Name W_over_known; maybe r.over_known]
    :: [Digits n; Name W_double; Digits r.double_too] :: rest
  | Rocks_are r ->
    let last = [Digits n; Name W_class; Name (class_name r.rock_class)] :: rest in
    key_lines W_rock n r.rocks ([Digits n; Name W_none; Digits r.none] :: [Digits n; Name W_double; Digits r.rocks_double]
      :: (match r.dominant with None -> last | Some d -> key_line W_dominant n d.rock :: [Digits n; Name W_tie; yes d.rock_tie] :: last))
  | Stage_is None -> [Digits n; Name W_class; Digits 0Z] :: rest
  | Stage_is (Some x) -> key_line W_polygon n x.stage_line :: [Digits n; Name W_tie; yes x.stage_tie] :: [Digits n; Name W_class; Digits x.stage_class] :: rest
  | Villages_are r -> [Digits n; Name W_area; Digits r.square_metres] :: village_lines n r.villages ([Digits n; Name W_double; Digits r.villages_double] :: rest)
  | Mean_is r -> [Digits n; Name W_known; Digits r.known_part] :: [Digits n; Name W_mean; maybe r.mean] :: rest
  | Years_are l -> year_lines n 1Z l rest

let[@def] answer_lines (n : Bigint.t) (a : answer) (rest : cell list list) : cell list list =
  match a with
  | Out_of_range -> [Digits n; Name W_refused; Name W_corner] :: rest
  | No_area -> [Digits n; Name W_refused; Name W_no_area] :: rest
  | Unsound -> [Digits n; Name W_unsound] :: rest
  | Figures f -> figure_lines n f rest
let[@def] rec all_lines (n : Bigint.t) (l : answer list) : cell list list = match l with [] -> [] | a :: later -> answer_lines n a (all_lines (Bigint.add n 1Z) later)

let[@def] reason_name (r : reason) : name =
  match r with
  | No_unit -> W_unit | Layer_corner -> W_layer_corner | Bad_number -> W_number | No_map -> W_no_map | No_pixel -> W_no_pixel | Not_codes -> W_codes
  | Grid_range -> W_grid_range | Other_grid -> W_other_grid | Bad_limit -> W_limit | No_square_metres -> W_degrees
let[@def] result_lines (r : result) : cell list list = match r with Refused why -> [[Name W_refused; Name (reason_name why)]] | Answers out -> all_lines 1Z out

(* {1 The characters}  A blank between two cells, and a line feed after each line. *)

let[@def] cell_text (c : cell) : text = match c with Name x -> spelling x | Digits v -> Words.written v
let[@def] rec spell (w : text) (rest : text) : text = match w with [] -> rest | c :: later -> c :: spell later rest
let[@def] rec row_text (l : cell list) : text = match l with [] -> [] | c :: later -> (match later with [] -> cell_text c | _ -> spell (cell_text c) (32 :: row_text later))
let[@def] rec lines_text (l : cell list list) : text = match l with [] -> [] | x :: later -> spell (row_text x) (10 :: lines_text later)

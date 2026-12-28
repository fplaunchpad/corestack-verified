(* What the characters that are written say of the figures: the text is cut into lines and words, and each line is read
   beside the figure that it stands for. *)
open Area_spec
open Figures_spec
open Text
open Words
open Print

(* {1 Lines and words of a text} *)

(* The pieces between the characters [c], also empty ones. *)
let[@def] rec pieces (c : int) (l : text) : text list =
  match l with [] -> [[]] | x :: later -> (match pieces c later with [] -> [] | w :: more -> if x = c then [] :: w :: more else (x :: w) :: more)

let rec (pieces_some @ total) (c : int) (l : text) : {u : unit | match pieces c l with [] -> false | _ -> true} =
  pieces_def c l; match l with [] -> () | _ :: later -> pieces_some c later

let[@def] shows (w : text) (c : cell) : bool = match c with Name x -> same_text w (spelling x) | Digits v -> is_numeral w v
let[@def] rec words_show (l : text list) (cells : cell list) : bool = match l, cells with [], [] -> true | w :: l, c :: cells -> shows w c && words_show l cells | _ -> false
(* Each line stands between line feeds, and nothing after the last one. *)
let[@def] rec lines_show (l : text list) (lines : cell list list) : bool =
  match l with
  | [] -> false
  | w :: more -> (match lines with [] -> (match w, more with [], [] -> true | _ -> false) | x :: later -> (match x with [] -> (match w with [] -> true | _ -> false) | _ -> words_show (pieces 32 w) x) && lines_show more later)
let[@def] text_shows (l : text) (lines : cell list list) : bool = lines_show (pieces 10 l) lines

(* {1 What a line says} *)

let[@def] is_num (c : cell) (v : Bigint.t) : bool = match c with Digits x -> x = v | Name _ -> false
let[@def] is_maybe (c : cell) (v : Bigint.t option) : bool =
  match c with Digits x -> (match v with None -> false | Some y -> x = y) | Name W_dash -> (match v with None -> true | Some _ -> false) | Name _ -> false
let[@def] is_yes (c : cell) (b : bool) : bool = match c with Name W_yes -> b | Name W_no -> not b | _ -> false

(* The line of a key, its area and its share. *)
let[@def] tells (cells : cell list) (l : line) : bool = match cells with [k; a; s] -> is_num k l.key_is && is_maybe a l.area_is && is_num s l.share_is | _ -> false

(* What follows after a line for each key, with the name [Key] or [Rock]. *)
let[@def] rec after_keys (n : Bigint.t) (rock : bool) (l : line list) (lines : cell list list) : cell list list option =
  match l with
  | [] -> Some lines
  | r :: later ->
    (match lines with
     | (m :: Name x :: cells) :: more ->
       if is_num m n && (match x with W_key -> not rock | W_rock -> rock | _ -> false) && tells cells r then after_keys n rock later more else None
     | _ -> None)
let[@def] rec after_villages (n : Bigint.t) (l : village list) (lines : cell list list) : cell list list option =
  match l with
  | [] -> Some lines
  | v :: later ->
    (match lines with
     | [m; Name W_village; k; a; s] :: more -> if is_num m n && is_num k v.village && is_num a v.metres && is_num s v.its_share then after_villages n later more else None
     | _ -> None)
let[@def] rec after_years (n : Bigint.t) (k : Bigint.t) (l : year list) (lines : cell list list) : cell list list option =
  match l with
  | [] -> Some lines
  | y :: later ->
    (match lines with
     | [m; Name W_year; at; known; crop; intensity] :: more ->
       if is_num m n && is_num at k && is_num known y.known_is
          && is_maybe crop (match y.crop with None -> None | Some c -> Some c.crop_share) && is_maybe intensity (match y.crop with None -> None | Some c -> Some c.intensity)
       then after_years n (Bigint.add k 1Z) later more else None
     | _ -> None)

let[@def] is_class (c : cell) (v : Bigint.t) : bool = match c with Name W_no_data -> v = 0Z | Name W_alluvium -> v = 1Z | Name W_hard_rock -> v = 2Z | _ -> false

(* What follows after the lines of the figures. *)
let[@def] after_figures (n : Bigint.t) (f : figures) (lines : cell list list) : cell list list option =
  match f with
  | Shares_are r ->
    (match lines with
     | [m; Name W_area; a] :: more ->
       (match after_keys n false r.lines more with
        | Some ([m1; Name W_open; o] :: [m2; Name W_double; d] :: rest) ->
          if is_num m n && is_num m1 n && is_num m2 n && is_maybe a r.area && is_num o r.open_is && is_num d r.double_is then Some rest else None
        | _ -> None)
     | _ -> None)
  | Largest_is x ->
    (match x, lines with
     | None, [m; Name W_none] :: rest -> if is_num m n then Some rest else None
     | Some x, (m :: Name W_largest :: l) :: [m1; Name W_tie; tie] :: [m2; Name W_enough; e] :: rest ->
       if is_num m n && is_num m1 n && is_num m2 n && tells l x.most_is && is_yes tie x.most_tie && is_yes e x.is_enough then Some rest else None
     | _ -> None)
  | List_is l ->
    (match l, lines with
     | [], [m; Name W_none] :: rest -> if is_num m n then Some rest else None
     | _ :: _, _ -> after_keys n false l lines
     | _ -> None)
  | Yield_is r ->
    (match lines with
     | [m; Name W_whole; w] :: [m1; Name W_known; k] :: [m2; Name W_over_known; o] :: [m3; Name W_double; d] :: rest ->
       if is_num m n && is_num m1 n && is_num m2 n && is_num m3 n && is_num w r.over_whole && is_num k r.known_share && is_maybe o r.over_known && is_num d r.double_too then Some rest else None
     | _ -> None)
  | Rocks_are r ->
    (match after_keys n true r.rocks lines with
     | Some ([m; Name W_none; o] :: [m1; Name W_double; d] :: more) ->
       if is_num m n && is_num m1 n && is_num o r.none && is_num d r.rocks_double then
         (match r.dominant, more with
          | None, [m2; Name W_class; c] :: rest -> if is_num m2 n && is_class c r.rock_class then Some rest else None
          | Some x, (m2 :: Name W_dominant :: l) :: [m3; Name W_tie; tie] :: [m4; Name W_class; c] :: rest ->
            if is_num m2 n && is_num m3 n && is_num m4 n && tells l x.rock && is_yes tie x.rock_tie && is_class c r.rock_class then Some rest else None
          | _ -> None)
       else None
     | _ -> None)
  | Stage_is x ->
    (match x, lines with
     | None, [m; Name W_class; c] :: rest -> if is_num m n && is_num c 0Z then Some rest else None
     | Some x, (m :: Name W_polygon :: l) :: [m1; Name W_tie; tie] :: [m2; Name W_class; c] :: rest ->
       if is_num m n && is_num m1 n && is_num m2 n && tells l x.stage_line && is_yes tie x.stage_tie && is_num c x.stage_class then Some rest else None
     | _ -> None)
  | Villages_are r ->
    (match lines with
     | [m; Name W_area; a] :: more ->
       (match after_villages n r.villages more with
        | Some ([m1; Name W_double; d] :: rest) -> if is_num m n && is_num m1 n && is_num a r.square_metres && is_num d r.villages_double then Some rest else None
        | _ -> None)
     | _ -> None)
  | Mean_is r ->
    (match lines with
     | [m; Name W_known; k] :: [m1; Name W_mean; v] :: rest -> if is_num m n && is_num m1 n && is_num k r.known_part && is_maybe v r.mean then Some rest else None
     | _ -> None)
  | Years_are l -> after_years n 1Z l lines

let[@def] after_answer (n : Bigint.t) (a : answer) (lines : cell list list) : cell list list option =
  match a with
  | Figures f -> after_figures n f lines
  | Out_of_range -> (match lines with [m; Name W_refused; Name W_corner] :: rest -> if is_num m n then Some rest else None | _ -> None)
  | No_area -> (match lines with [m; Name W_refused; Name W_no_area] :: rest -> if is_num m n then Some rest else None | _ -> None)
  | Unsound -> (match lines with [m; Name W_unsound] :: rest -> if is_num m n then Some rest else None | _ -> None)
(* The shapes one after the other, [n] the first, and nothing else. *)
let[@def] rec tell_all (n : Bigint.t) (l : answer list) (lines : cell list list) : bool =
  match l with
  | [] -> (match lines with [] -> true | _ -> false)
  | a :: later -> (match after_answer n a lines with None -> false | Some rest -> tell_all (Bigint.add n 1Z) later rest)

let[@def] tells_reason (x : name) (r : reason) : bool =
  match x, r with
  | W_unit, No_unit -> true | W_layer_corner, Layer_corner -> true | W_number, Bad_number -> true | W_limit, Bad_limit -> true | W_degrees, No_square_metres -> true
  | W_no_map, No_map -> true | W_no_pixel, No_pixel -> true | W_codes, Not_codes -> true | W_grid_range, Grid_range -> true | W_other_grid, Other_grid -> true | _ -> false
let[@def] tells_result (r : result) (lines : cell list list) : bool =
  match r with Answers out -> tell_all 1Z out lines | Refused why -> (match lines with [[Name W_refused; Name x]] -> tells_reason x why | _ -> false)

(* {1 The lines are right} *)

let (key_told @ total) (x : name) (n : Bigint.t) (l : line) : {u : unit | match key_line x n l with m :: Name y :: cells -> is_num m n && y === x && tells cells l | _ -> false} =
  key_line_def x n l; let a = maybe l.area_is in maybe_def l.area_is; is_num_def (Digits n) n; is_num_def (Digits l.key_is) l.key_is; is_num_def (Digits l.share_is) l.share_is;
  is_maybe_def a l.area_is; tells_def [Digits l.key_is; a; Digits l.share_is] l
let rec (keys_told @ total) (x : name) (n : Bigint.t) (rock : bool) (l : line list) (rest : cell list list) :
    {u : unit | not (match x with W_key -> not rock | W_rock -> rock | _ -> false) || after_keys n rock l (key_lines x n l rest) === Some rest} =
  key_lines_def x n l rest; after_keys_def n rock l (key_lines x n l rest); match l with [] -> () | r :: later -> key_told x n r; keys_told x n rock later rest
let rec (villages_told @ total) (n : Bigint.t) (l : village list) (rest : cell list list) : {u : unit | after_villages n l (village_lines n l rest) === Some rest} =
  village_lines_def n l rest; after_villages_def n l (village_lines n l rest);
  match l with
  | [] -> ()
  | v :: later -> is_num_def (Digits n) n; is_num_def (Digits v.village) v.village; is_num_def (Digits v.metres) v.metres; is_num_def (Digits v.its_share) v.its_share; villages_told n later rest
let rec (years_told @ total) (n : Bigint.t) (k : Bigint.t) (l : year list) (rest : cell list list) : {u : unit | after_years n k l (year_lines n k l rest) === Some rest} =
  year_lines_def n k l rest; after_years_def n k l (year_lines n k l rest);
  match l with
  | [] -> ()
  | y :: later ->
    is_num_def (Digits n) n; is_num_def (Digits k) k; is_num_def (Digits y.known_is) y.known_is; years_told n (Bigint.add k 1Z) later rest;
    (match y.crop with
     | None -> is_maybe_def (Name W_dash) None
     | Some c -> is_maybe_def (Digits c.crop_share) (Some c.crop_share); is_maybe_def (Digits c.intensity) (Some c.intensity))

let (figures_told @ total) (n : Bigint.t) (f : {f : figures | match f with Rocks_are r -> 0Z <= r.rock_class && r.rock_class <= 2Z | _ -> true}) (rest : cell list list) :
    {u : unit | after_figures n f (figure_lines n f rest) === Some rest} =
  figure_lines_def n f rest; after_figures_def n f (figure_lines n f rest); is_num_def (Digits n) n;
  let num (v : Bigint.t) : {u : unit | is_num (Digits v) v} = is_num_def (Digits v) v in
  let opt (v : Bigint.t option) : {u : unit | is_maybe (maybe v) v} = maybe_def v; is_maybe_def (maybe v) v in
  let bit (b : bool) : {u : unit | is_yes (yes b) b} = yes_def b; is_yes_def (yes b) b in
  match f with
  | Shares_are r ->
    let last = [Digits n; Name W_open; Digits r.open_is] :: [Digits n; Name W_double; Digits r.double_is] :: rest in keys_told W_key n false r.lines last; opt r.area; num r.open_is; num r.double_is
  | Largest_is x -> (match x with None -> () | Some x -> key_told W_largest n x.most_is; bit x.most_tie; bit x.is_enough)
  | List_is l -> keys_told W_key n false l rest
  | Yield_is r -> num r.over_whole; num r.known_share; opt r.over_known; num r.double_too
  | Rocks_are r ->
    let last = [Digits n; Name W_class; Name (class_name r.rock_class)] :: rest in class_name_def r.rock_class; is_class_def (Name (class_name r.rock_class)) r.rock_class; num r.none; num r.rocks_double;
    let more = (match r.dominant with None -> last | Some d -> key_line W_dominant n d.rock :: [Digits n; Name W_tie; yes d.rock_tie] :: last) in
    keys_told W_rock n true r.rocks ([Digits n; Name W_none; Digits r.none] :: [Digits n; Name W_double; Digits r.rocks_double] :: more);
    (match r.dominant with None -> () | Some d -> key_told W_dominant n d.rock; bit d.rock_tie)
  | Stage_is x -> (match x with None -> num 0Z | Some x -> key_told W_polygon n x.stage_line; bit x.stage_tie; num x.stage_class)
  | Villages_are r -> villages_told n r.villages ([Digits n; Name W_double; Digits r.villages_double] :: rest); num r.square_metres; num r.villages_double
  | Mean_is r -> num r.known_part; opt r.mean
  | Years_are l -> years_told n 1Z l rest

let[@def] class_fits (a : answer) : bool = match a with Figures (Rocks_are r) -> 0Z <= r.rock_class && r.rock_class <= 2Z | _ -> true
let[@def] rec classes_fit (l : answer list) : bool = match l with [] -> true | a :: later -> class_fits a && classes_fit later
let rec (all_told @ total) (n : Bigint.t) (l : {l : answer list | classes_fit l}) : {u : unit | tell_all n l (all_lines n l)} =
  classes_fit_def l; all_lines_def n l; tell_all_def n l (all_lines n l);
  match l with
  | [] -> ()
  | a :: later ->
    let rest = all_lines (Bigint.add n 1Z) later in
    all_told (Bigint.add n 1Z) later; class_fits_def a; answer_lines_def n a rest; after_answer_def n a (answer_lines n a rest); is_num_def (Digits n) n;
    (match a with Figures f -> figures_told n f rest | Out_of_range -> () | No_area -> () | Unsound -> ())
let (result_told @ total) (r : {r : result | match r with Answers l -> classes_fit l | Refused _ -> true}) : {u : unit | tells_result r (result_lines r)} =
  result_lines_def r; tells_result_def r (result_lines r); match r with Answers l -> all_told 1Z l | Refused why -> reason_name_def why; tells_reason_def (reason_name why) why

(* {1 The characters are right} *)

let (dense_spelling @ total) (x : name) : {u : unit | dense (spelling x)} =
  spelling_def x; dense_def [];
  match x with
  | W_area -> dense_def [97; 114; 101; 97]; dense_def [114; 101; 97]; dense_def [101; 97]; dense_def [97]
  | W_key -> dense_def [107; 101; 121]; dense_def [101; 121]; dense_def [121]
  | W_open -> dense_def [111; 112; 101; 110]; dense_def [112; 101; 110]; dense_def [101; 110]; dense_def [110]
  | W_double -> dense_def [100; 111; 117; 98; 108; 101]; dense_def [111; 117; 98; 108; 101]; dense_def [117; 98; 108; 101]; dense_def [98; 108; 101]; dense_def [108; 101]; dense_def [101]
  | W_none -> dense_def [110; 111; 110; 101]; dense_def [111; 110; 101]; dense_def [110; 101]; dense_def [101]
  | W_largest -> dense_def [108; 97; 114; 103; 101; 115; 116]; dense_def [97; 114; 103; 101; 115; 116]; dense_def [114; 103; 101; 115; 116]; dense_def [103; 101; 115; 116]; dense_def [101; 115; 116]; dense_def [115; 116]; dense_def [116]
  | W_tie -> dense_def [116; 105; 101]; dense_def [105; 101]; dense_def [101]
  | W_enough -> dense_def [101; 110; 111; 117; 103; 104]; dense_def [110; 111; 117; 103; 104]; dense_def [111; 117; 103; 104]; dense_def [117; 103; 104]; dense_def [103; 104]; dense_def [104]
  | W_whole -> dense_def [119; 104; 111; 108; 101]; dense_def [104; 111; 108; 101]; dense_def [111; 108; 101]; dense_def [108; 101]; dense_def [101]
  | W_known -> dense_def [107; 110; 111; 119; 110]; dense_def [110; 111; 119; 110]; dense_def [111; 119; 110]; dense_def [119; 110]; dense_def [110]
  | W_over_known -> dense_def [111; 118; 101; 114; 45; 107; 110; 111; 119; 110]; dense_def [118; 101; 114; 45; 107; 110; 111; 119; 110]; dense_def [101; 114; 45; 107; 110; 111; 119; 110]; dense_def [114; 45; 107; 110; 111; 119; 110]; dense_def [45; 107; 110; 111; 119; 110]; dense_def [107; 110; 111; 119; 110]; dense_def [110; 111; 119; 110]; dense_def [111; 119; 110]; dense_def [119; 110]; dense_def [110]
  | W_rock -> dense_def [114; 111; 99; 107]; dense_def [111; 99; 107]; dense_def [99; 107]; dense_def [107]
  | W_dominant -> dense_def [100; 111; 109; 105; 110; 97; 110; 116]; dense_def [111; 109; 105; 110; 97; 110; 116]; dense_def [109; 105; 110; 97; 110; 116]; dense_def [105; 110; 97; 110; 116]; dense_def [110; 97; 110; 116]; dense_def [97; 110; 116]; dense_def [110; 116]; dense_def [116]
  | W_class -> dense_def [99; 108; 97; 115; 115]; dense_def [108; 97; 115; 115]; dense_def [97; 115; 115]; dense_def [115; 115]; dense_def [115]
  | W_polygon -> dense_def [112; 111; 108; 121; 103; 111; 110]; dense_def [111; 108; 121; 103; 111; 110]; dense_def [108; 121; 103; 111; 110]; dense_def [121; 103; 111; 110]; dense_def [103; 111; 110]; dense_def [111; 110]; dense_def [110]
  | W_village -> dense_def [118; 105; 108; 108; 97; 103; 101]; dense_def [105; 108; 108; 97; 103; 101]; dense_def [108; 108; 97; 103; 101]; dense_def [108; 97; 103; 101]; dense_def [97; 103; 101]; dense_def [103; 101]; dense_def [101]
  | W_year -> dense_def [121; 101; 97; 114]; dense_def [101; 97; 114]; dense_def [97; 114]; dense_def [114]
  | W_mean -> dense_def [109; 101; 97; 110]; dense_def [101; 97; 110]; dense_def [97; 110]; dense_def [110]
  | W_refused -> dense_def [114; 101; 102; 117; 115; 101; 100]; dense_def [101; 102; 117; 115; 101; 100]; dense_def [102; 117; 115; 101; 100]; dense_def [117; 115; 101; 100]; dense_def [115; 101; 100]; dense_def [101; 100]; dense_def [100]
  | W_unsound -> dense_def [117; 110; 115; 111; 117; 110; 100]; dense_def [110; 115; 111; 117; 110; 100]; dense_def [115; 111; 117; 110; 100]; dense_def [111; 117; 110; 100]; dense_def [117; 110; 100]; dense_def [110; 100]; dense_def [100]
  | W_yes -> dense_def [121; 101; 115]; dense_def [101; 115]; dense_def [115]
  | W_no -> dense_def [110; 111]; dense_def [111]
  | W_dash -> dense_def [45]
  | W_alluvium -> dense_def [97; 108; 108; 117; 118; 105; 117; 109]; dense_def [108; 108; 117; 118; 105; 117; 109]; dense_def [108; 117; 118; 105; 117; 109]; dense_def [117; 118; 105; 117; 109]; dense_def [118; 105; 117; 109]; dense_def [105; 117; 109]; dense_def [117; 109]; dense_def [109]
  | W_hard_rock -> dense_def [104; 97; 114; 100; 45; 114; 111; 99; 107]; dense_def [97; 114; 100; 45; 114; 111; 99; 107]; dense_def [114; 100; 45; 114; 111; 99; 107]; dense_def [100; 45; 114; 111; 99; 107]; dense_def [45; 114; 111; 99; 107]; dense_def [114; 111; 99; 107]; dense_def [111; 99; 107]; dense_def [99; 107]; dense_def [107]
  | W_no_data -> dense_def [110; 111; 45; 100; 97; 116; 97]; dense_def [111; 45; 100; 97; 116; 97]; dense_def [45; 100; 97; 116; 97]; dense_def [100; 97; 116; 97]; dense_def [97; 116; 97]; dense_def [116; 97]; dense_def [97]
  | W_corner -> dense_def [99; 111; 114; 110; 101; 114]; dense_def [111; 114; 110; 101; 114]; dense_def [114; 110; 101; 114]; dense_def [110; 101; 114]; dense_def [101; 114]; dense_def [114]
  | W_no_area -> dense_def [110; 111; 45; 97; 114; 101; 97]; dense_def [111; 45; 97; 114; 101; 97]; dense_def [45; 97; 114; 101; 97]; dense_def [97; 114; 101; 97]; dense_def [114; 101; 97]; dense_def [101; 97]; dense_def [97]
  | W_unreadable -> dense_def [117; 110; 114; 101; 97; 100; 97; 98; 108; 101]; dense_def [110; 114; 101; 97; 100; 97; 98; 108; 101]; dense_def [114; 101; 97; 100; 97; 98; 108; 101]; dense_def [101; 97; 100; 97; 98; 108; 101]; dense_def [97; 100; 97; 98; 108; 101]; dense_def [100; 97; 98; 108; 101]; dense_def [97; 98; 108; 101]; dense_def [98; 108; 101]; dense_def [108; 101]; dense_def [101]
  | W_unit -> dense_def [117; 110; 105; 116]; dense_def [110; 105; 116]; dense_def [105; 116]; dense_def [116]
  | W_layer_corner -> dense_def [108; 97; 121; 101; 114; 45; 99; 111; 114; 110; 101; 114]; dense_def [97; 121; 101; 114; 45; 99; 111; 114; 110; 101; 114]; dense_def [121; 101; 114; 45; 99; 111; 114; 110; 101; 114]; dense_def [101; 114; 45; 99; 111; 114; 110; 101; 114]; dense_def [114; 45; 99; 111; 114; 110; 101; 114]; dense_def [45; 99; 111; 114; 110; 101; 114]; dense_def [99; 111; 114; 110; 101; 114]; dense_def [111; 114; 110; 101; 114]; dense_def [114; 110; 101; 114]; dense_def [110; 101; 114]; dense_def [101; 114]; dense_def [114]
  | W_number -> dense_def [110; 117; 109; 98; 101; 114]; dense_def [117; 109; 98; 101; 114]; dense_def [109; 98; 101; 114]; dense_def [98; 101; 114]; dense_def [101; 114]; dense_def [114]
  | W_no_map -> dense_def [110; 111; 45; 109; 97; 112]; dense_def [111; 45; 109; 97; 112]; dense_def [45; 109; 97; 112]; dense_def [109; 97; 112]; dense_def [97; 112]; dense_def [112]
  | W_no_pixel -> dense_def [110; 111; 45; 112; 105; 120; 101; 108]; dense_def [111; 45; 112; 105; 120; 101; 108]; dense_def [45; 112; 105; 120; 101; 108]; dense_def [112; 105; 120; 101; 108]; dense_def [105; 120; 101; 108]; dense_def [120; 101; 108]; dense_def [101; 108]; dense_def [108]
  | W_codes -> dense_def [99; 111; 100; 101; 115]; dense_def [111; 100; 101; 115]; dense_def [100; 101; 115]; dense_def [101; 115]; dense_def [115]
  | W_grid_range -> dense_def [103; 114; 105; 100; 45; 114; 97; 110; 103; 101]; dense_def [114; 105; 100; 45; 114; 97; 110; 103; 101]; dense_def [105; 100; 45; 114; 97; 110; 103; 101]; dense_def [100; 45; 114; 97; 110; 103; 101]; dense_def [45; 114; 97; 110; 103; 101]; dense_def [114; 97; 110; 103; 101]; dense_def [97; 110; 103; 101]; dense_def [110; 103; 101]; dense_def [103; 101]; dense_def [101]
  | W_other_grid -> dense_def [111; 116; 104; 101; 114; 45; 103; 114; 105; 100]; dense_def [116; 104; 101; 114; 45; 103; 114; 105; 100]; dense_def [104; 101; 114; 45; 103; 114; 105; 100]; dense_def [101; 114; 45; 103; 114; 105; 100]; dense_def [114; 45; 103; 114; 105; 100]; dense_def [45; 103; 114; 105; 100]; dense_def [103; 114; 105; 100]; dense_def [114; 105; 100]; dense_def [105; 100]; dense_def [100]
  | W_limit -> dense_def [108; 105; 109; 105; 116]; dense_def [105; 109; 105; 116]; dense_def [109; 105; 116]; dense_def [105; 116]; dense_def [116]
  | W_degrees -> dense_def [100; 101; 103; 114; 101; 101; 115]; dense_def [101; 103; 114; 101; 101; 115]; dense_def [103; 114; 101; 101; 115]; dense_def [114; 101; 101; 115]; dense_def [101; 101; 115]; dense_def [101; 115]; dense_def [115]

let (shown @ total) (c : cell) : {u : unit | dense (cell_text c) && shows (cell_text c) c} =
  cell_text_def c; shows_def (cell_text c) c;
  match c with
  | Name x -> dense_spelling x; same_self (spelling x)
  | Digits v -> number_word v; let w = written v in word_right w Unknown; spells_def w (Number v)

(* The character [c] is not in the text. *)
let[@def] rec without (c : int) (l : text) : bool = match l with [] -> true | x :: later -> x <> c && without c later
let rec (dense_without @ total) (c : {c : int | c < 33}) (w : {w : text | dense w}) : {u : unit | without c w} =
  dense_def w; without_def c w; match w with [] -> () | _ :: later -> dense_without c later
let rec (one_piece @ total) (c : int) (w : {w : text | without c w}) : {u : unit | pieces c w === [w]} =
  without_def c w; pieces_def c w; match w with [] -> () | _ :: later -> one_piece c later
let rec (first_piece @ total) (c : int) (w : {w : text | without c w}) (rest : text) : {u : unit | pieces c (spell w (c :: rest)) === w :: pieces c rest} =
  without_def c w; spell_def w (c :: rest); pieces_def c (spell w (c :: rest)); pieces_some c rest; match w with [] -> () | _ :: later -> first_piece c later rest
let rec (without_both @ total) (c : int) (w : {w : text | without c w}) (rest : {r : text | without c r}) : {u : unit | without c (spell w rest)} =
  without_def c w; spell_def w rest; without_def c (spell w rest); match w with [] -> () | _ :: later -> without_both c later rest

let rec (row_shown @ total) (l : cell list) : {u : unit | without 10 (row_text l) && (match l with [] -> row_text l === [] | _ -> words_show (pieces 32 (row_text l)) l)} =
  row_text_def l; without_def 10 []; words_show_def (pieces 32 (row_text l)) l; words_show_def [] [];
  match l with
  | [] -> ()
  | c :: later ->
    shown c; let w = cell_text c in dense_without 10 w; dense_without 32 w; row_shown later;
    (match later with [] -> one_piece 32 w | _ -> let r = row_text later in without_def 10 (32 :: r); without_both 10 w (32 :: r); first_piece 32 w r)
let rec (lines_shown @ total) (l : cell list list) : {u : unit | text_shows (lines_text l) l} =
  let t = lines_text l in lines_text_def l; text_shows_def t l; pieces_def 10 []; lines_show_def (pieces 10 t) l; pieces_some 10 t;
  match l with
  | [] -> ()
  | x :: later -> row_shown x; let r = lines_text later in lines_shown later; text_shows_def r later; first_piece 10 (row_text x) r

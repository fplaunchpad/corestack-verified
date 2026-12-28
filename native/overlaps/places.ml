(* The printed lines once more, by places: the k-th line of a shape, and in it the j-th cell, both from 1. [print_laws.ml]
   reads a line from its left to its right; here each number is looked up at its place. *)
open Bigint
open Figures_spec
open Print

let[@def] rec cell_at (j : t) (l : cell list) : cell option = match l with [] -> None | c :: later -> if j = 1Z then Some c else cell_at (j - 1Z) later
let[@def] rec how_long (l : cell list) : t = match l with [] -> 0Z | _ :: later -> 1Z + how_long later
let[@def] rec line_at (k : t) (l : cell list list) : cell list = match l with [] -> [] | x :: later -> if k = 1Z then x else line_at (k - 1Z) later
let[@def] rec without_first (k : t) (l : cell list list) : cell list list = if 0Z < k then (match l with [] -> [] | _ :: later -> without_first (k - 1Z) later) else l
[@@decreases if 0Z < k then k else 0Z]

let[@def] digits_at (j : t) (l : cell list) (v : t) : bool = match cell_at j l with Some (Digits x) -> not (x < v) && not (v < x) | _ -> false
let[@def] given_at (j : t) (l : cell list) (v : t option) : bool = match v with Some v -> digits_at j l v | None -> (match cell_at j l with Some (Name W_dash) -> true | _ -> false)
let[@def] answer_at (j : t) (l : cell list) (b : bool) : bool = match cell_at j l with Some (Name W_yes) -> b | Some (Name W_no) -> not b | _ -> false

(* {1 One line of each kind}  Place 1 has the number of the shape and place 2 the name. *)

let[@def] key_places (n : t) (r : line) (l : cell list) : bool = digits_at 1Z l n && digits_at 3Z l r.key_is && given_at 4Z l r.area_is && digits_at 5Z l r.share_is && how_long l = 5Z
let[@def] village_places (n : t) (v : village) (l : cell list) : bool =
  digits_at 1Z l n && (match cell_at 2Z l with Some (Name W_village) -> true | _ -> false) && digits_at 3Z l v.village && digits_at 4Z l v.metres && digits_at 5Z l v.its_share && how_long l = 5Z
(* The year, then what is known, what is cropped, and the intensity last. *)
let[@def] year_places (n : t) (k : t) (y : year) (l : cell list) : bool =
  digits_at 1Z l n && (match cell_at 2Z l with Some (Name W_year) -> true | _ -> false) && digits_at 3Z l k && digits_at 4Z l y.known_is && how_long l = 6Z
  && (match y.crop with None -> given_at 5Z l None && given_at 6Z l None | Some c -> digits_at 5Z l c.crop_share && digits_at 6Z l c.intensity)
(* A line of one figure has three cells. *)
let[@def] short (n : t) (l : cell list) : bool = digits_at 1Z l n && how_long l = 3Z
let[@def] name_of (l : cell list) : name = match cell_at 2Z l with Some (Name x) -> x | _ -> W_dash

(* {1 The lines of a shape} *)

let[@def] rec keys_in_place (n : t) (rock : bool) (k : t) (r : line list) (l : cell list list) : bool =
  match r with
  | [] -> true
  | r :: later -> let x = line_at k l in key_places n r x && (match name_of x with W_key -> not rock | W_rock -> rock | _ -> false) && keys_in_place n rock (k + 1Z) later l
let[@def] rec villages_in_place (n : t) (k : t) (r : village list) (l : cell list list) : bool = match r with [] -> true | v :: later -> village_places n v (line_at k l) && villages_in_place n (k + 1Z) later l
let[@def] rec years_in_place (n : t) (at : t) (k : t) (r : year list) (l : cell list list) : bool = match r with [] -> true | y :: later -> year_places n at y (line_at k l) && years_in_place n (at + 1Z) (k + 1Z) later l

let[@def] rec key_count (l : line list) : t = match l with [] -> 0Z | _ :: later -> 1Z + key_count later
let[@def] rec village_count (l : village list) : t = match l with [] -> 0Z | _ :: later -> 1Z + village_count later
let[@def] rec year_count (l : year list) : t = match l with [] -> 0Z | _ :: later -> 1Z + year_count later

let[@def] alone (n : t) (l : cell list) : bool = digits_at 1Z l n && how_long l = 2Z
let[@def] class_at (l : cell list) (v : t) : bool = match cell_at 3Z l with Some (Name W_no_data) -> v = 0Z | Some (Name W_alluvium) -> v = 1Z | Some (Name W_hard_rock) -> v = 2Z | _ -> false

(* How many lines a shape has. *)
let[@def] line_count (a : answer) : t =
  match a with
  | Figures f ->
    (match f with
     | Shares_are r -> 3Z + key_count r.lines
     | Largest_is None -> 1Z | Largest_is (Some _) -> 3Z
     | List_is [] -> 1Z | List_is (x :: l) -> key_count (x :: l)
     | Yield_is _ -> 4Z
     | Rocks_are r -> (match r.dominant with None -> 3Z | Some _ -> 5Z) + key_count r.rocks
     | Stage_is None -> 1Z | Stage_is (Some _) -> 3Z
     | Villages_are r -> 2Z + village_count r.villages
     | Mean_is _ -> 2Z
     | Years_are l -> year_count l)
  | _ -> 1Z

let[@def] figures_in_place (n : t) (f : figures) (l : cell list list) : bool =
  let one = line_at 1Z l in let two = line_at 2Z l in let three = line_at 3Z l in let four = line_at 4Z l in
  match f with
  | Shares_are r ->
    let k = key_count r.lines in let o = line_at (k + 2Z) l in let d = line_at (k + 3Z) l in
    short n one && (match name_of one with W_area -> true | _ -> false) && given_at 3Z one r.area && keys_in_place n false 2Z r.lines l
    && short n o && (match name_of o with W_open -> true | _ -> false) && digits_at 3Z o r.open_is && short n d && (match name_of d with W_double -> true | _ -> false) && digits_at 3Z d r.double_is
  | Largest_is None -> alone n one && (match name_of one with W_none -> true | _ -> false)
  | Largest_is (Some x) ->
    key_places n x.most_is one && (match name_of one with W_largest -> true | _ -> false) && short n two && (match name_of two with W_tie -> true | _ -> false) && answer_at 3Z two x.most_tie
    && short n three && (match name_of three with W_enough -> true | _ -> false) && answer_at 3Z three x.is_enough
  | List_is [] -> alone n one && (match name_of one with W_none -> true | _ -> false)
  | List_is (x :: later) -> keys_in_place n false 1Z (x :: later) l
  | Yield_is r ->
    short n one && (match name_of one with W_whole -> true | _ -> false) && digits_at 3Z one r.over_whole && short n two && (match name_of two with W_known -> true | _ -> false) && digits_at 3Z two r.known_share
    && short n three && (match name_of three with W_over_known -> true | _ -> false) && given_at 3Z three r.over_known && short n four && (match name_of four with W_double -> true | _ -> false) && digits_at 3Z four r.double_too
  | Rocks_are r ->
    let k = key_count r.rocks in let o = line_at (k + 1Z) l in let d = line_at (k + 2Z) l in let third = line_at (k + 3Z) l in
    keys_in_place n true 1Z r.rocks l && short n o && (match name_of o with W_none -> true | _ -> false) && digits_at 3Z o r.none && short n d && (match name_of d with W_double -> true | _ -> false) && digits_at 3Z d r.rocks_double
    && (match r.dominant with
        | None -> short n third && (match name_of third with W_class -> true | _ -> false) && class_at third r.rock_class
        | Some x ->
          let tie = line_at (k + 4Z) l in let c = line_at (k + 5Z) l in
          key_places n x.rock third && (match name_of third with W_dominant -> true | _ -> false) && short n tie && (match name_of tie with W_tie -> true | _ -> false) && answer_at 3Z tie x.rock_tie
          && short n c && (match name_of c with W_class -> true | _ -> false) && class_at c r.rock_class)
  | Stage_is None -> short n one && (match name_of one with W_class -> true | _ -> false) && digits_at 3Z one 0Z
  | Stage_is (Some x) ->
    key_places n x.stage_line one && (match name_of one with W_polygon -> true | _ -> false) && short n two && (match name_of two with W_tie -> true | _ -> false) && answer_at 3Z two x.stage_tie
    && short n three && (match name_of three with W_class -> true | _ -> false) && digits_at 3Z three x.stage_class
  | Villages_are r ->
    let d = line_at (village_count r.villages + 2Z) l in
    short n one && (match name_of one with W_area -> true | _ -> false) && digits_at 3Z one r.square_metres && villages_in_place n 2Z r.villages l && short n d && (match name_of d with W_double -> true | _ -> false) && digits_at 3Z d r.villages_double
  | Mean_is r -> short n one && (match name_of one with W_known -> true | _ -> false) && digits_at 3Z one r.known_part && short n two && (match name_of two with W_mean -> true | _ -> false) && given_at 3Z two r.mean
  | Years_are r -> years_in_place n 1Z 1Z r l

let[@def] answer_in_place (n : t) (a : answer) (l : cell list list) : bool =
  let one = line_at 1Z l in
  match a with
  | Figures f -> figures_in_place n f l
  | Out_of_range -> short n one && (match name_of one with W_refused -> true | _ -> false) && (match cell_at 3Z one with Some (Name W_corner) -> true | _ -> false)
  | No_area -> short n one && (match name_of one with W_refused -> true | _ -> false) && (match cell_at 3Z one with Some (Name W_no_area) -> true | _ -> false)
  | Unsound -> alone n one && (match name_of one with W_unsound -> true | _ -> false)
(* The lines of the next shape begin after those of this one, and after the last shape there are none. *)
let[@def] rec all_in_place (n : t) (a : answer list) (l : cell list list) : bool =
  match a with [] -> (match l with [] -> true | _ -> false) | x :: later -> answer_in_place n x l && all_in_place (n + 1Z) later (without_first (line_count x) l)
let[@def] in_place (r : result) (l : cell list list) : bool = match r with Refused _ -> (match line_at 2Z l with [] -> true | _ -> false) | Answers a -> all_in_place 1Z a l

(* {1 The lines are in place} *)

let (cells_2 @ total) (a : cell) (b : cell) : {u : unit | let l = [a; b] in cell_at 1Z l === Some a && cell_at 2Z l === Some b && how_long l = 2Z} =
  cell_at_def 1Z [a; b]; cell_at_def 2Z [a; b]; cell_at_def 1Z [b]; how_long_def [a; b]; how_long_def [b]; how_long_def []
let (cells_3 @ total) (a : cell) (b : cell) (c : cell) : {u : unit | let l = [a; b; c] in cell_at 1Z l === Some a && cell_at 2Z l === Some b && cell_at 3Z l === Some c && how_long l = 3Z} =
  let l = [a; b; c] in cells_2 b c; cell_at_def 1Z l; cell_at_def 2Z l; cell_at_def 3Z l; how_long_def l
let (cells_5 @ total) (a : cell) (b : cell) (c : cell) (d : cell) (e : cell) :
    {u : unit | let l = [a; b; c; d; e] in cell_at 1Z l === Some a && cell_at 2Z l === Some b && cell_at 3Z l === Some c && cell_at 4Z l === Some d && cell_at 5Z l === Some e && how_long l = 5Z} =
  let l = [a; b; c; d; e] in let m = [b; c; d; e] in cells_3 c d e;
  cell_at_def 1Z m; cell_at_def 2Z m; cell_at_def 3Z m; cell_at_def 4Z m; how_long_def m; cell_at_def 1Z l; cell_at_def 2Z l; cell_at_def 3Z l; cell_at_def 4Z l; cell_at_def 5Z l; how_long_def l
let (cells_6 @ total) (a : cell) (b : cell) (c : cell) (d : cell) (e : cell) (f : cell) :
    {u : unit | let l = [a; b; c; d; e; f] in cell_at 1Z l === Some a && cell_at 2Z l === Some b && cell_at 3Z l === Some c && cell_at 4Z l === Some d && cell_at 5Z l === Some e && cell_at 6Z l === Some f && how_long l = 6Z} =
  let l = [a; b; c; d; e; f] in cells_5 b c d e f; cell_at_def 1Z l; cell_at_def 2Z l; cell_at_def 3Z l; cell_at_def 4Z l; cell_at_def 5Z l; cell_at_def 6Z l; how_long_def l

let (short_is @ total) (n : t) (x : name) (c : cell) : {u : unit | let l = [Digits n; Name x; c] in short n l && name_of l === x && cell_at 3Z l === Some c} =
  let l = [Digits n; Name x; c] in cells_3 (Digits n) (Name x) c; short_def n l; name_of_def l; digits_at_def 1Z l n
let (alone_is @ total) (n : t) (x : name) : {u : unit | let l = [Digits n; Name x] in alone n l && name_of l === x} =
  let l = [Digits n; Name x] in cells_2 (Digits n) (Name x); alone_def n l; name_of_def l; digits_at_def 1Z l n
let (number_is @ total) (j : t) (l : cell list) (v : {v : t | cell_at j l === Some (Digits v)}) : {u : unit | digits_at j l v} = digits_at_def j l v
let (given_is @ total) (j : t) (l : cell list) (v : {v : t option | cell_at j l === Some (maybe v)}) : {u : unit | given_at j l v} =
  given_at_def j l v; maybe_def v; match v with None -> () | Some x -> digits_at_def j l x
let (answer_is @ total) (j : t) (l : cell list) (b : {b : bool | cell_at j l === Some (yes b)}) : {u : unit | answer_at j l b} = answer_at_def j l b; yes_def b
let (key_is_placed @ total) (x : name) (n : t) (r : line) : {u : unit | key_places n r (key_line x n r) && name_of (key_line x n r) === x} =
  let l = key_line x n r in key_line_def x n r; cells_5 (Digits n) (Name x) (Digits r.key_is) (maybe r.area_is) (Digits r.share_is);
  key_places_def n r l; name_of_def l; number_is 1Z l n; number_is 3Z l r.key_is; given_is 4Z l r.area_is; number_is 5Z l r.share_is

let (line_first @ total) (x : cell list) (l : cell list list) : {u : unit | line_at 1Z (x :: l) === x} = line_at_def 1Z (x :: l)
let (line_next @ total) (k : {k : t | 1Z <= k}) (x : cell list) (l : cell list list) : {u : unit | line_at (k + 1Z) (x :: l) === line_at k l} = line_at_def (k + 1Z) (x :: l)
let (rest_next @ total) (k : {k : t | 0Z <= k}) (x : cell list) (l : cell list list) : {u : unit | without_first (k + 1Z) (x :: l) === without_first k l} = without_first_def (k + 1Z) (x :: l)
let (rest_all @ total) (l : cell list list) : {u : unit | without_first 0Z l === l} = without_first_def 0Z l

let rec (keys_next @ total) (n : t) (rock : bool) (k : {k : t | 1Z <= k}) (r : line list) (x : cell list) (l : cell list list) : {u : unit | not (keys_in_place n rock k r l) || keys_in_place n rock (k + 1Z) r (x :: l)} =
  keys_in_place_def n rock k r l; keys_in_place_def n rock (k + 1Z) r (x :: l); match r with [] -> () | _ :: later -> line_next k x l; keys_next n rock (k + 1Z) later x l
let rec (keys_placed @ total) (x : name) (n : t) (rock : {b : bool | match x with W_key -> not b | W_rock -> b | _ -> false}) (r : line list) (rest : cell list list) : {u : unit | keys_in_place n rock 1Z r (key_lines x n r rest)} =
  let l = key_lines x n r rest in key_lines_def x n r rest; keys_in_place_def n rock 1Z r l;
  match r with [] -> () | y :: later -> let more = key_lines x n later rest in key_is_placed x n y; line_first (key_line x n y) more; keys_placed x n rock later rest; keys_next n rock 1Z later (key_line x n y) more
let rec (keys_passed @ total) (x : name) (n : t) (r : line list) (rest : cell list list) (j : {j : t | 0Z <= j}) :
    {u : unit | 0Z <= key_count r && (j < 1Z || line_at (key_count r + j) (key_lines x n r rest) === line_at j rest) && without_first (key_count r + j) (key_lines x n r rest) === without_first j rest} =
  key_lines_def x n r rest; key_count_def r;
  match r with
  | [] -> ()
  | y :: later -> let more = key_lines x n later rest in keys_passed x n later rest j; let k = key_count later + j in rest_next k (key_line x n y) more; if 1Z <= k then line_next k (key_line x n y) more else ()

let rec (villages_next @ total) (n : t) (k : {k : t | 1Z <= k}) (r : village list) (x : cell list) (l : cell list list) : {u : unit | not (villages_in_place n k r l) || villages_in_place n (k + 1Z) r (x :: l)} =
  villages_in_place_def n k r l; villages_in_place_def n (k + 1Z) r (x :: l); match r with [] -> () | _ :: later -> line_next k x l; villages_next n (k + 1Z) later x l
let rec (villages_placed @ total) (n : t) (r : village list) (rest : cell list list) (j : {j : t | 0Z <= j}) :
    {u : unit | let l = village_lines n r rest in villages_in_place n 1Z r l && 0Z <= village_count r && (j < 1Z || line_at (village_count r + j) l === line_at j rest) && without_first (village_count r + j) l === without_first j rest} =
  let l = village_lines n r rest in village_lines_def n r rest; villages_in_place_def n 1Z r l; village_count_def r;
  match r with
  | [] -> ()
  | v :: later ->
    let more = village_lines n later rest in let x = [Digits n; Name W_village; Digits v.village; Digits v.metres; Digits v.its_share] in
    cells_5 (Digits n) (Name W_village) (Digits v.village) (Digits v.metres) (Digits v.its_share); village_places_def n v x; number_is 1Z x n; number_is 3Z x v.village; number_is 4Z x v.metres; number_is 5Z x v.its_share;
    line_first x more; villages_placed n later rest j; villages_next n 1Z later x more; let k = village_count later + j in rest_next k x more; if 1Z <= k then line_next k x more else ()

let rec (years_next @ total) (n : t) (at : t) (k : {k : t | 1Z <= k}) (r : year list) (x : cell list) (l : cell list list) : {u : unit | not (years_in_place n at k r l) || years_in_place n at (k + 1Z) r (x :: l)} =
  years_in_place_def n at k r l; years_in_place_def n at (k + 1Z) r (x :: l); match r with [] -> () | _ :: later -> line_next k x l; years_next n (at + 1Z) (k + 1Z) later x l
let (year_placed @ total) (n : t) (at : t) (y : year) (c : cell) (i : {i : cell | match y.crop with None -> c === Name W_dash && i === Name W_dash | Some o -> c === Digits o.crop_share && i === Digits o.intensity}) :
    {u : unit | year_places n at y [Digits n; Name W_year; Digits at; Digits y.known_is; c; i]} =
  let x = [Digits n; Name W_year; Digits at; Digits y.known_is; c; i] in
  cells_6 (Digits n) (Name W_year) (Digits at) (Digits y.known_is) c i; year_places_def n at y x; number_is 1Z x n; number_is 3Z x at; number_is 4Z x y.known_is; given_at_def 5Z x None; given_at_def 6Z x None;
  match y.crop with None -> () | Some o -> number_is 5Z x o.crop_share; number_is 6Z x o.intensity
let rec (years_placed @ total) (n : t) (at : t) (r : year list) (rest : cell list list) :
    {u : unit | let l = year_lines n at r rest in years_in_place n at 1Z r l && 0Z <= year_count r && without_first (year_count r) l === rest} =
  let l = year_lines n at r rest in year_lines_def n at r rest; years_in_place_def n at 1Z r l; year_count_def r; rest_all rest;
  match r with
  | [] -> ()
  | y :: later ->
    let more = year_lines n (at + 1Z) later rest in years_placed n (at + 1Z) later rest;
    let (c, i) = (match y.crop with None -> (Name W_dash, Name W_dash) | Some o -> (Digits o.crop_share, Digits o.intensity)) in
    let x = [Digits n; Name W_year; Digits at; Digits y.known_is; c; i] in
    year_placed n at y c i; line_first x more; years_next n (at + 1Z) 1Z later x more; rest_next (year_count later) x more

(* The first lines of a list, and what follows after them. *)
let (lines_1 @ total) (a : cell list) (l : cell list list) : {u : unit | line_at 1Z (a :: l) === a && without_first 1Z (a :: l) === l} = line_first a l; rest_next 0Z a l; rest_all l
let (lines_2 @ total) (a : cell list) (b : cell list) (l : cell list list) : {u : unit | let m = a :: b :: l in line_at 1Z m === a && line_at 2Z m === b && without_first 2Z m === l} =
  lines_1 b l; line_first a (b :: l); line_next 1Z a (b :: l); rest_next 1Z a (b :: l)
let (lines_3 @ total) (a : cell list) (b : cell list) (c : cell list) (l : cell list list) : {u : unit | let m = a :: b :: c :: l in line_at 1Z m === a && line_at 2Z m === b && line_at 3Z m === c && without_first 3Z m === l} =
  let r = b :: c :: l in lines_2 b c l; line_first a r; line_next 1Z a r; line_next 2Z a r; rest_next 2Z a r
let (lines_4 @ total) (a : cell list) (b : cell list) (c : cell list) (d : cell list) (l : cell list list) :
    {u : unit | let m = a :: b :: c :: d :: l in line_at 1Z m === a && line_at 2Z m === b && line_at 3Z m === c && line_at 4Z m === d && without_first 4Z m === l} =
  let r = b :: c :: d :: l in lines_3 b c d l; line_first a r; line_next 1Z a r; line_next 2Z a r; line_next 3Z a r; rest_next 3Z a r
let (lines_5 @ total) (a : cell list) (b : cell list) (c : cell list) (d : cell list) (e : cell list) (l : cell list list) :
    {u : unit | let m = a :: b :: c :: d :: e :: l in line_at 1Z m === a && line_at 2Z m === b && line_at 3Z m === c && line_at 4Z m === d && line_at 5Z m === e && without_first 5Z m === l} =
  let r = b :: c :: d :: e :: l in lines_4 b c d e l; line_first a r; line_next 1Z a r; line_next 2Z a r; line_next 3Z a r; line_next 4Z a r; rest_next 4Z a r

let (figures_placed @ total) (n : t) (f : {f : figures | match f with Rocks_are r -> 0Z <= r.rock_class && r.rock_class <= 2Z | _ -> true}) (rest : cell list list) :
    {u : unit | let l = figure_lines n f rest in figures_in_place n f l && without_first (line_count (Figures f)) l === rest} =
  let l = figure_lines n f rest in figure_lines_def n f rest; figures_in_place_def n f l; line_count_def (Figures f);
  let num (x : name) (v : t) : {u : unit | let l = [Digits n; Name x; Digits v] in short n l && name_of l === x && digits_at 3Z l v} = short_is n x (Digits v); number_is 3Z [Digits n; Name x; Digits v] v in
  let opt (x : name) (v : t option) : {u : unit | let l = [Digits n; Name x; maybe v] in short n l && name_of l === x && given_at 3Z l v} = short_is n x (maybe v); given_is 3Z [Digits n; Name x; maybe v] v in
  let bit (x : name) (v : bool) : {u : unit | let l = [Digits n; Name x; yes v] in short n l && name_of l === x && answer_at 3Z l v} = short_is n x (yes v); answer_is 3Z [Digits n; Name x; yes v] v in
  match f with
  | Shares_are r ->
    let a = [Digits n; Name W_area; maybe r.area] in let o = [Digits n; Name W_open; Digits r.open_is] in let d = [Digits n; Name W_double; Digits r.double_is] in
    let last = o :: d :: rest in let more = key_lines W_key n r.lines last in let k = key_count r.lines in
    opt W_area r.area; num W_open r.open_is; num W_double r.double_is; line_first a more; keys_placed W_key n false r.lines last; keys_next n false 1Z r.lines a more;
    keys_passed W_key n r.lines last 1Z; keys_passed W_key n r.lines last 2Z; lines_2 o d rest; line_next (k + 1Z) a more; line_next (k + 2Z) a more; rest_next (k + 2Z) a more
  | Largest_is None -> alone_is n W_none; lines_1 [Digits n; Name W_none] rest
  | Largest_is (Some x) ->
    key_is_placed W_largest n x.most_is; bit W_tie x.most_tie; bit W_enough x.is_enough; lines_3 (key_line W_largest n x.most_is) [Digits n; Name W_tie; yes x.most_tie] [Digits n; Name W_enough; yes x.is_enough] rest
  | List_is [] -> alone_is n W_none; lines_1 [Digits n; Name W_none] rest
  | List_is (x :: later) -> keys_placed W_key n false (x :: later) rest; keys_passed W_key n (x :: later) rest 0Z; rest_all rest
  | Yield_is r ->
    num W_whole r.over_whole; num W_known r.known_share; opt W_over_known r.over_known; num W_double r.double_too;
    lines_4 [Digits n; Name W_whole; Digits r.over_whole] [Digits n; Name W_known; Digits r.known_share] [Digits n; Name W_over_known; maybe r.over_known] [Digits n; Name W_double; Digits r.double_too] rest
  | Rocks_are r ->
    let o = [Digits n; Name W_none; Digits r.none] in let d = [Digits n; Name W_double; Digits r.rocks_double] in let c = [Digits n; Name W_class; Name (class_name r.rock_class)] in
    num W_none r.none; num W_double r.rocks_double; short_is n W_class (Name (class_name r.rock_class)); class_name_def r.rock_class; class_at_def c r.rock_class;
    (match r.dominant with
     | None ->
       let last = o :: d :: c :: rest in lines_3 o d c rest; keys_placed W_rock n true r.rocks last;
       keys_passed W_rock n r.rocks last 1Z; keys_passed W_rock n r.rocks last 2Z; keys_passed W_rock n r.rocks last 3Z
     | Some x ->
       let y = key_line W_dominant n x.rock in let e = [Digits n; Name W_tie; yes x.rock_tie] in let last = o :: d :: y :: e :: c :: rest in
       key_is_placed W_dominant n x.rock; bit W_tie x.rock_tie; lines_5 o d y e c rest; keys_placed W_rock n true r.rocks last;
       keys_passed W_rock n r.rocks last 1Z; keys_passed W_rock n r.rocks last 2Z; keys_passed W_rock n r.rocks last 3Z; keys_passed W_rock n r.rocks last 4Z; keys_passed W_rock n r.rocks last 5Z)
  | Stage_is None -> num W_class 0Z; lines_1 [Digits n; Name W_class; Digits 0Z] rest
  | Stage_is (Some x) ->
    key_is_placed W_polygon n x.stage_line; bit W_tie x.stage_tie; num W_class x.stage_class; lines_3 (key_line W_polygon n x.stage_line) [Digits n; Name W_tie; yes x.stage_tie] [Digits n; Name W_class; Digits x.stage_class] rest
  | Villages_are r ->
    let a = [Digits n; Name W_area; Digits r.square_metres] in let d = [Digits n; Name W_double; Digits r.villages_double] in let last = d :: rest in let more = village_lines n r.villages last in let k = village_count r.villages in
    num W_area r.square_metres; num W_double r.villages_double; line_first a more; villages_placed n r.villages last 1Z; villages_next n 1Z r.villages a more; lines_1 d rest; line_next (k + 1Z) a more; rest_next (k + 1Z) a more
  | Mean_is r -> num W_known r.known_part; opt W_mean r.mean; lines_2 [Digits n; Name W_known; Digits r.known_part] [Digits n; Name W_mean; maybe r.mean] rest
  | Years_are r -> years_placed n 1Z r rest

let (answer_placed @ total) (n : t) (a : {a : answer | Print_laws.class_fits a}) (rest : cell list list) : {u : unit | let l = answer_lines n a rest in answer_in_place n a l && without_first (line_count a) l === rest} =
  Print_laws.class_fits_def a; answer_lines_def n a rest; answer_in_place_def n a (answer_lines n a rest); line_count_def a;
  match a with
  | Figures f -> figures_placed n f rest
  | Out_of_range -> short_is n W_refused (Name W_corner); lines_1 [Digits n; Name W_refused; Name W_corner] rest
  | No_area -> short_is n W_refused (Name W_no_area); lines_1 [Digits n; Name W_refused; Name W_no_area] rest
  | Unsound -> alone_is n W_unsound; lines_1 [Digits n; Name W_unsound] rest
let rec (all_placed @ total) (n : t) (a : {a : answer list | Print_laws.classes_fit a}) : {u : unit | all_in_place n a (all_lines n a)} =
  Print_laws.classes_fit_def a; all_lines_def n a; all_in_place_def n a (all_lines n a); match a with [] -> () | x :: later -> all_placed (n + 1Z) later; answer_placed n x (all_lines (n + 1Z) later)
let (result_placed @ total) (r : {r : result | match r with Answers l -> Print_laws.classes_fit l | Refused _ -> true}) : {u : unit | in_place r (result_lines r)} =
  result_lines_def r; in_place_def r (result_lines r); match r with Answers a -> all_placed 1Z a | Refused why -> line_at_def 2Z (result_lines r); line_at_def 1Z []

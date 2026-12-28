(* The whole program, from the characters that are read to the words that are written. *)
open Area_spec
open Figures_spec
open Text

(* {1 The lines}  Definition. A word is a name or the digits of a number. *)

type item = Name of string | Digits of text
type line_out = item list

let[@def] num (v : Bigint.t) : item = Digits (Spelled.written v)
let[@def] maybe (v : Bigint.t option) : item = match v with None -> Name "-" | Some v -> num v
let[@def] yes (b : bool) : item = Name (if b then "yes" else "no")

(* [n] is the number of the shape, from 1. *)
let[@def] key_line (word : string) (n : Bigint.t) (l : line) : line_out = [num n; Name word; num l.key_is; maybe l.area_is; num l.share_is]
let[@def] rec key_lines (word : string) (n : Bigint.t) (l : line list) (rest : line_out list) : line_out list =
  match l with [] -> rest | x :: later -> key_line word n x :: key_lines word n later rest
let[@def] rec village_lines (n : Bigint.t) (l : village list) : line_out list =
  match l with [] -> [] | v :: later -> [num n; Name "village"; num v.village; num v.metres; num v.its_share] :: village_lines n later
let[@def] rec year_lines (n : Bigint.t) (k : Bigint.t) (l : year list) : line_out list =
  match l with
  | [] -> []
  | y :: later ->
    (match y.crop with
     | None -> [num n; Name "year"; num k; num y.known_is; Name "-"; Name "-"]
     | Some c -> [num n; Name "year"; num k; num y.known_is; num c.crop_share; num c.intensity]) :: year_lines n (Bigint.add k 1Z) later

let[@def] class_word (c : Bigint.t) : string = if c = 1Z then "alluvium" else if c = 2Z then "hard-rock" else "no-data"

let[@def] figure_lines (n : Bigint.t) (f : figures) : line_out list =
  match f with
  | Shares_are r -> [num n; Name "area"; maybe r.area] :: key_lines "key" n r.lines [[num n; Name "open"; num r.open_is]; [num n; Name "double"; num r.double_is]]
  | Largest_is None -> [[num n; Name "none"]]
  | Largest_is (Some x) -> [key_line "largest" n x.most_is; [num n; Name "tie"; yes x.most_tie]; [num n; Name "enough"; yes x.is_enough]]
  | List_is l -> (match l with [] -> [[num n; Name "none"]] | _ -> key_lines "key" n l [])
  | Yield_is r ->
    [[num n; Name "whole"; num r.over_whole]; [num n; Name "known"; num r.known_share]; [num n; Name "over-known"; maybe r.over_known]; [num n; Name "double"; num r.double_too]]
  | Rocks_are r ->
    key_lines "rock" n r.rocks ([num n; Name "none"; num r.none]
      :: (match r.dominant with None -> [] | Some d -> [key_line "dominant" n d.rock; [num n; Name "tie"; yes d.rock_tie]]) @ [[num n; Name "class"; Name (class_word r.rock_class)]])
  | Stage_is None -> [[num n; Name "class"; num 0Z]]
  | Stage_is (Some x) -> [key_line "polygon" n x.stage_line; [num n; Name "tie"; yes x.stage_tie]; [num n; Name "class"; num x.stage_class]]
  | Villages_are r -> [num n; Name "area"; num r.square_metres] :: village_lines n r.villages
  | Mean_is r -> [[num n; Name "known"; num r.known_part]; [num n; Name "mean"; maybe r.mean]]
  | Years_are l -> year_lines n 1Z l

let[@def] answer_lines (n : Bigint.t) (a : answer) : line_out list =
  match a with
  | Out_of_range -> [[num n; Name "refused"; Name "corner"]]
  | No_area -> [[num n; Name "refused"; Name "no-area"]]
  | Unsound -> [[num n; Name "unsound"]]
  | Figures f -> figure_lines n f
let[@def] rec all_lines (n : Bigint.t) (l : answer list) : line_out list list =
  match l with [] -> [] | a :: later -> answer_lines n a :: all_lines (Bigint.add n 1Z) later

let[@def] reason_word (r : reason) : string =
  match r with
  | No_unit -> "unit" | Layer_corner -> "layer-corner" | Bad_number -> "number" | No_map -> "no-map" | No_pixel -> "no-pixel"
  | Grid_range -> "grid-range" | Other_grid -> "other-grid" | Bad_limit -> "limit" | No_square_metres -> "degrees"

(* {1 The contract} *)

(* What is written for the text [l]. [result] is there for the proof alone. *)
type output = { pages : line_out list list; result : result option @@ ghost }

let[@def] refused (why : string) : line_out list list = [[[Name "refused"; Name why]]]

let[@def] is_output (l : text) (o : output) : bool @ ghost = ghost_ (
  match reading l, o.result with
  | Unreadable, None -> o.pages === refused "unreadable"
  | Mapless, None -> o.pages === refused "no-map"
  | Input i, Some r ->
    Whole.result_says i r
    && (match r with Refused why -> o.pages === refused (reason_word why) | Answers out -> o.pages === all_lines 1Z out)
  | _ -> false)

(* {1 The program} *)

(* The characters of [back] stand before [rest], the last of them first. *)
let[@def] rec turned (back : text) (rest : text) : text = match back with [] -> rest | c :: earlier -> turned earlier (c :: rest)

let rec (scan @ total) (back : text) (rest : text @ ghost) (s : {s : scan | s === scanned rest}) : {r : scan | r === scanned (turned back rest)} =
  ghost_ (turned_def back rest);
  match back with
  | [] -> s
  | c :: earlier -> ghost_ (scanned_def (c :: rest)); scan earlier (ghost_ (c :: rest)) (next c s)

(* The program is given the characters from the last to the first. *)
let (run @ total) (back : text) : {o : output | is_output (turned back []) o} =
  ghost_ (scanned_def []; reading_def (turned back []));
  let s = scan back (ghost_ []) { letters_of = []; state = start () } in
  match input_of (ended s) with
  | Unreadable -> let o = { pages = refused "unreadable"; result = ghost_ None } in ghost_ (is_output_def (turned back []) o); o
  | Mapless -> let o = { pages = refused "no-map"; result = ghost_ None } in ghost_ (is_output_def (turned back []) o); o
  | Input i ->
    let r = Whole.figures i in
    let pages = (match r with Refused why -> refused (reason_word why) | Answers out -> all_lines 1Z out) in
    let o = { pages; result = ghost_ (Some r) } in
    ghost_ (is_output_def (turned back []) o); o

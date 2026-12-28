(* The questions about the pixels of maps: sections 3 to 6 of the rule. Definition. [b] is the file. README.md has the same as tables. *)
open Number_spec
open Pixel_spec
open Names_spec

(* A bool is true for `zero` = `missing`, and for `listed` = `before`. A table of names is a number of names_spec.ml. *)
type question =
  | Figures of bool * int              (* zero, the percent in millionths *)
  | Frequent of bool * int * bool      (* zero, the table, listed *)
  | Soil of int * bool                 (* the table of the drainage, listed *)
  | Nutrients
  | Site of int                        (* the table of the drainage *)

(* What is given for a map. *)
type figure =
  | Five of int                        (* count, known share, mean, smallest value and this percentile *)
  | Code of int                        (* the most frequent code, when it is in this table *)
  | Mean
  | Mean_and_share
  | Class of int                       (* the name of the most frequent class *)
  | Water                              (* the same for the available water, as a number *)
  | Fourteen                           (* count, known share, mean and eleven percentiles *)
  | Way                                (* the direction of a site *)
  | Distance                           (* the smallest value in whole mm *)

(* {1 How a file is laid out}  The question and its choices, how many pixels each map has, and then the maps: each its values, and behind them its
   weights when the question has any. *)

let[@def] head (q : question) : int = match q with Figures (_, _) -> 3 | Frequent (_, _, _) -> 4 | Soil (_, _) -> 3 | Nutrients -> 1 | Site _ -> 2
let[@def] maps (q : question) : int = match q with Figures (_, _) -> 1 | Frequent (_, _, _) -> 1 | Soil (_, _) -> 12 | Nutrients -> 5 | Site _ -> 22
let[@def] weighted (q : question) : bool = match q with Soil (_, _) -> false | Nutrients -> false | _ -> true
let[@def] size (b : bytes) (q : question) (k : int) : int = number b (head q + k)
(* The place of the first value of map [k], and behind the last map the end of the file. *)
let[@def] rec start (b : bytes) (q : question) (k : int) : int =
  if 0 < k && k <= maps q then start b q (k - 1) + (if weighted q then 2 * size b q (k - 1) else size b q (k - 1)) else head q + maps q
[@@decreases let k : int = k in if 0 < k then k else 0]

(* {1 Reading} *)

let[@def] choice (v : int) (last : int) : bool = 0 <= v && v <= last
let[@def] question_of (b : bytes) : question option =
  let a = number b 1 in let c = number b 2 in let d = number b 3 in
  match number b 0 with
  | 1 -> if choice a 1 then Some (Figures (a = 1, c)) else None
  | 2 -> if choice a 1 && 1 <= c && c <= 6 && choice d 1 then Some (Frequent (a = 1, c, d = 0)) else None
  | 3 -> if choice a 2 && choice c 1 then Some (Soil (4 + a, c = 0)) else None
  | 4 -> Some Nutrients
  | 5 -> if choice a 2 then Some (Site (4 + a)) else None
  | _ -> None
(* The maps from [k] on have no negative number of pixels. *)
let[@def] rec sizes_whole (b : bytes) (q : question) (k : int) : bool = if 0 <= k && k < maps q then 0 <= size b q k && sizes_whole b q (k + 1) else true
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
let[@def] read (b : bytes) : question option =
  match question_of b with None -> None | Some q -> if head q + maps q <= count b && sizes_whole b q 0 then Some q else None

(* {1 The figure of each map}  With [void] a 0 is missing, and so are values that are not from [low] to [high]. *)

type column = { figure : figure; void : bool; low : int; high : int }
let[@def] any_value (figure : figure) (void : bool) : column = { figure; void; low = -10_000_000_000_000; high = 10_000_000_000_000 }
let[@def] any_code (figure : figure) (void : bool) : column = { figure; void; low = -1_000_000; high = 1_000_000 }
let[@def] classes (figure : figure) (void : bool) (t : int) (before : bool) : column =
  if before then { figure; void; low = first_code t; high = last_code t } else any_code figure void
(* The four classes of sections 4 and 6: [j] is 0 topsoil, 1 subsoil, 2 available water, 3 drainage. 0 is a class with [from0]. *)
let[@def] soil_class (j : int) (drains : int) (before : bool) : column =
  if j = 0 then classes (Class 1) true 1 before else if j = 1 then classes (Class 2) true 2 before else if j = 2 then classes Water true 3 before
  else classes (Class drains) (drains <> 4) drains before
let[@def] column (q : question) (k : int) : column =
  match q with
  | Figures (void, p) -> any_value (Five p) void
  | Frequent (void, t, before) -> classes (Code t) void t before
  | Soil (drains, before) -> if k <= 7 then any_value Mean true else soil_class (k - 8) drains before
  | Nutrients -> any_value Fourteen false
  | Site drains ->
    if k <= 5 then any_value Mean_and_share false else if k <= 13 then any_value Mean_and_share true
    else if k = 14 then soil_class 0 drains true else if k = 15 then soil_class 1 drains true
    else if k = 16 then soil_class 3 drains true else if k = 17 then soil_class 2 drains true
    else if k = 18 then { figure = Way; void = false; low = 0; high = 7 }
    else any_value Distance false
let[@def] map_of (b : bytes) (q : question) (k : int) : map =
  let c = column q k in let n = size b q k in let at = start b q k in
  { values = at; weights = (if weighted q then at + n else -1); n; void = c.void; low = c.low; high = c.high }

(* {1 Refusals, section 3}  Each reason is looked for in all maps before the next one. *)

(* The mark for a flat pixel. *)
let flat : {v : int | v = 1_000_000_000_000_000_000} = 1_000_000_000_000_000_000
let[@def] value_right (figure : figure) (v : int) : bool =
  v = missing || (match figure with
    | Way -> (0 <= v && v <= 7) || v = flat
    | Code _ -> -1_000_000 <= v && v <= 1_000_000
    | Class _ -> -1_000_000 <= v && v <= 1_000_000
    | Water -> -1_000_000 <= v && v <= 1_000_000
    | _ -> -10_000_000_000_000 <= v && v <= 10_000_000_000_000)
(* The [n] numbers from [at] on are weights, or values. *)
let[@def] rec weights_right (b : bytes) (at : int) (n : int) : bool =
  if 0 < n then 1 <= number b (at + n - 1) && number b (at + n - 1) <= 1_000_000_000_000 && weights_right b at (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]
let[@def] rec values_right (b : bytes) (figure : figure) (at : int) (n : int) : bool =
  if 0 < n then value_right figure (number b (at + n - 1)) && values_right b figure at (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* A check of all maps from [k] on. *)
type check = Sizes | Weights | Values
let[@def] map_right (b : bytes) (q : question) (what : check) (k : int) : bool =
  let m = map_of b q k in
  match what with
  | Sizes -> m.n <= 1_000_000_000
  | Weights -> m.weights < 0 || weights_right b m.weights m.n
  | Values -> values_right b (column q k).figure m.values m.n
let[@def] rec maps_right (b : bytes) (q : question) (what : check) (k : int) : bool = if 0 <= k && k < maps q then map_right b q what k && maps_right b q what (k + 1) else true
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]
let[@def] percent_right (q : question) : bool = match q with Figures (_, p) -> 0 <= p && p <= 100_000_000 && Int.Refined.rem p 1_000_000 = 0 | _ -> true

(* 0 when it is not refused. 2: the file is longer or shorter than its maps. *)
let[@def] refusal (b : bytes) (q : question) : int =
  if not (maps_right b q Sizes 0) then 10
  else if Iarray.length b <> 8 * start b q (maps q) then 2
  else if not (maps_right b q Weights 0) then 11
  else if not (maps_right b q Values 0) then 12
  else if not (percent_right q) then 13
  else 0

(* {1 The answer} *)

let[@def] eleven (u : unit) : Bigint.t list = [ 5Z; 10Z; 20Z; 30Z; 40Z; 50Z; 60Z; 70Z; 80Z; 90Z; 95Z ]
let[@def] flat_word (u : unit) : int list = [ 102; 108; 97; 116 ] (* flat *)
(* The class [c] that won, or missing. *)
let[@def] class_field (figure : figure) (c : int) : field =
  match figure with
  | Code t -> if c = missing || not (in_table t c) then Nothing else Number (Bigint.of_int c)
  | Class t -> if c = missing || not (in_table t c) then Nothing else Word (class_name t c)
  | Water -> if c = missing || not (in_table 3 c) then Nothing else Number (millimetres c)
  | _ -> Nothing
(* Pixels that are flat take no part in the count. *)
let[@def] way (b : bytes) (m : map) : field =
  let c = winner b m in
  if c <> missing then Number (Bigint.of_int c)
  else if Bigint.equal (known b { m with low = flat; high = flat }) 0Z then Nothing else Word (flat_word ())
(* The figures of map [m], and then [rest]. *)
let[@def] figures (b : bytes) (figure : figure) (m : map) (rest : field list) : field list =
  match figure with
  | Five p -> Number (known b m) :: share b m :: mean b m :: smallest b m 1Z :: percentile b m (Bigint.of_int (Int.Refined.div p 1_000_000)) :: rest
  | Mean -> mean b m :: rest
  | Mean_and_share -> mean b m :: share b m :: rest
  | Fourteen -> Number (known b m) :: share b m :: mean b m :: percentiles b m (eleven ()) rest
  | Distance -> smallest b m 1_000Z :: rest
  | Way -> way b m :: rest
  | _ -> class_field figure (winner b m) :: rest
(* Of all maps from [k] on, in their order. *)
let[@def] rec all_figures (b : bytes) (q : question) (k : int) : field list =
  if 0 <= k && k < maps q then figures b (column q k).figure (map_of b q k) (all_figures b q (k + 1)) else []
[@@decreases let k : int = k in let n : int = maps q in if 0 <= k && k < n then n - k else 0]

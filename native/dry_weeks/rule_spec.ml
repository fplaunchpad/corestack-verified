(* Drought weeks, the most frequent class of an index, and what explains the drought windows of a season: sections 7, 8 and 9 of the
   rule. Definition. All numbers are whole and without a bound. Week 19 is the first of a list of weeks or windows. *)
open Bigint

(* {1 Small things} *)

let[@def] rec length (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest
(* The largest whole number that is at most a / b + 1/2, for b above 0. *)
let[@def] nearest (a : t) (b : t) : t = (2Z * a + b) / (2Z * b)
let[@def] one_if (b : bool) : t = if b then 1Z else 0Z
let[@def] larger (a : t) (b : t) : t = if a < b then b else a

(* What stands for a figure of nothing: a mark of its own, or a number. Section 7 calls the second [zero], section 8 [worst]. *)
type empty = Missing | Filled

(* {1 Section 7, the weeks of each class}  [l] are labels. *)

(* The labels of the weeks from [onset] on, when the first of [l] is that of [week]. *)
let[@def] rec since (onset : t) (week : t) (l : t list) : t list =
  match l with [] -> [] | v :: rest -> if week < onset then since onset (week + 1Z) rest else v :: since onset (week + 1Z) rest
let[@def] rec weeks_in (k : t) (l : t list) : t = match l with [] -> 0Z | v :: rest -> one_if (v = k) + weeks_in k rest
let[@def] rec weeks_from (k : t) (l : t list) : t = match l with [] -> 0Z | v :: rest -> one_if (k <= v) + weeks_from k rest
let[@def] rec sum_from (k : t) (l : t list) : t = match l with [] -> 0Z | v :: rest -> (if k <= v then v else 0Z) + sum_from k rest
(* In thousandths, and -1 for missing. *)
let[@def] strength (empty : empty) (k : t) (l : t list) : t =
  if weeks_from k l = 0Z then (match empty with Missing -> -1Z | Filled -> 0Z) else nearest (1000Z * sum_from k l) (weeks_from k l)

(* Nothing without an onset, and only the weeks in the season without cropland. *)
let[@def] week_figures (onset : t) (crop : t) (empty : empty) (labels : t list) : t list =
  if onset = -1Z then []
  else if crop = 0Z then [ 44Z - onset ]
  else
    let l = since onset 19Z labels in
    [ 44Z - onset; weeks_in 0Z l; weeks_in 1Z l; weeks_in 2Z l; weeks_in 3Z l; weeks_from 0Z l; weeks_from 1Z l; weeks_from 2Z l; weeks_from 3Z l;
      strength empty 0Z l; strength empty 1Z l; strength empty 2Z l; strength empty 3Z l ]

(* {1 Section 8, the most frequent class of an index} *)

type index = Vci | Mai | Spi
type limits = Script | Manual

let[@def] is_value (index : index) (limits : limits) (v : t) : bool =
  match index with
  | Vci -> 0Z <= v && v <= 10_000Z
  | Mai -> 0Z <= v && v <= (match limits with Script -> 10_000Z | Manual -> 100_000Z)
  | Spi -> -100_000Z <= v && v <= 100_000Z

let[@def] class_of_value (index : index) (limits : limits) (v : t) : t =
  match index, limits with
  | Vci, Script -> if v > 6_000Z then 1Z else if v > 4_000Z then 2Z else 3Z
  | Vci, Manual -> if v >= 6_000Z then 1Z else if v >= 4_000Z then 2Z else 3Z
  | Mai, Script -> if v > 5_000Z then 1Z else if v > 2_500Z then 2Z else 3Z
  | Mai, Manual -> if v > 7_500Z then 1Z else if v > 5_000Z then 2Z else 3Z
  | Spi, _ ->
    if v > 2_000Z then 1Z else if v > 1_500Z then 2Z else if v > 1_000Z then 3Z else if v > 0Z then 4Z
    else if v > -1_000Z then 5Z else if v > -1_500Z then 6Z else if v > -2_000Z then 7Z else 8Z

let[@def] driest (index : index) : t = match index with Spi -> 8Z | Vci | Mai -> 3Z

let[@def] rec values_of_class (index : index) (limits : limits) (k : t) (l : t list) : t =
  match l with [] -> 0Z | v :: rest -> one_if (is_value index limits v && class_of_value index limits v = k) + values_of_class index limits k rest
(* Of the classes 1 to [k] the one with the most values, and among equals the one with the larger number. *)
let[@def] rec most_frequent (index : index) (limits : limits) (l : t list) (k : t) : t =
  if k <= 1Z then 1Z
  else let c = most_frequent index limits l (k - 1Z) in if values_of_class index limits c l <= values_of_class index limits k l then k else c
[@@decreases if k < 0Z then 0Z else k]
let[@def] rec some_value (index : index) (limits : limits) (l : t list) : bool = match l with [] -> false | v :: rest -> is_value index limits v || some_value index limits rest

let[@def] season_class (index : index) (limits : limits) (empty : empty) (l : t list) : t list =
  if some_value index limits l then let c = most_frequent index limits l (driest index) in [ c; values_of_class index limits c l ]
  else [ (match empty with Missing -> 0Z | Filled -> driest index); 0Z ]

(* Beside it: how many windows have a 1, and the class of the area sown, whose percent of the usual area is p / q or missing. *)
let[@def] rec marked (l : t list) : t = match l with [] -> 0Z | v :: rest -> one_if (v = 1Z) + marked rest
type percent = No_percent | Percent of t * t
let[@def] sown_class (p : percent) : t = match p with No_percent -> 1Z | Percent (p, q) -> if 10Z * p <= 333Z * q then 3Z else if p <= 50Z * q then 2Z else 1Z

(* {1 Section 9, what explains the drought windows} *)

type window = { dry : t; scanty : t; spi : t; vci : t; mai : t }

(* {2 Triggers, levels and the class of a window} *)

let[@def] spi_is_low (spi : t) : bool = spi <> -1_000_000Z && spi < -1_500Z
let[@def] vci_level (v : t) : t = if v = -1Z then 0Z else if v < 4_000Z then 2Z else if v < 6_000Z then 1Z else 0Z
let[@def] mai_level (v : t) : t = if v = -1Z then 0Z else if v <= 5_000Z then 2Z else if v <= 7_500Z then 1Z else 0Z
let[@def] sown_level (sown : t) (usual : t) : t =
  if sown = -1Z || usual <= 0Z then 0Z else if 4Z * sown <= 3Z * usual then 2Z else if 20Z * sown < 17Z * usual then 1Z else 0Z

(* 3 severe, 2 moderate, 1 mild. *)
let[@def] class_of_levels (a : t) (b : t) (c : t) : t =
  let severe = one_if (a = 2Z) + one_if (b = 2Z) + one_if (c = 2Z) in
  let not_normal = one_if (a <> 0Z) + one_if (b <> 0Z) + one_if (c <> 0Z) in
  if 2Z <= severe && not_normal = 3Z then 3Z else if 2Z <= not_normal then 2Z else 1Z

(* The window starts in week [week], and [area] is the level of the area sown. *)
let[@def] counts (onset : t) (week : t) (w : window) : bool = onset <= week && (w.dry = 1Z || w.scanty = 1Z || spi_is_low w.spi)
(* 0 for a window that does not count. *)
let[@def] class_of_window (onset : t) (area : t) (week : t) (w : window) : t =
  if counts onset week w then class_of_levels (vci_level w.vci) (mai_level w.mai) area else 0Z

(* {2 Labels and drought weeks} *)

(* The class of the window that starts in week [at], when the first of the list starts in [week]. 0 when there is none. *)
let[@def] rec class_at (onset : t) (area : t) (week : t) (l : window list) (at : t) : t =
  match l with [] -> 0Z | w :: rest -> if at = week then class_of_window onset area week w else class_at onset area (week + 1Z) rest at
let[@def] label (onset : t) (area : t) (l : window list) (week : t) : t =
  larger (larger (class_at onset area 19Z l (week - 3Z)) (class_at onset area 19Z l (week - 2Z))) (larger (class_at onset area 19Z l (week - 1Z)) (class_at onset area 19Z l week))
(* The labels of the weeks from [week] to 43. *)
let[@def] rec labels (onset : t) (area : t) (l : window list) (week : t) : t list =
  if week <= 43Z then label onset area l week :: labels onset area l (week + 1Z) else []
[@@decreases if week <= 43Z then 44Z - week else 0Z]
let[@def] rec drought_weeks (onset : t) (area : t) (l : window list) (week : t) : t =
  if week <= 43Z then one_if (2Z <= label onset area l week) + drought_weeks onset area l (week + 1Z) else 0Z
[@@decreases if week <= 43Z then 44Z - week else 0Z]

(* {2 Causes} *)

type cause = { cls : t; is_dry : t; is_scanty : t; is_low : t; of_vci : t; of_mai : t; of_sown : t }
let[@def] same_cause (a : cause) (b : cause) : bool =
  a.cls = b.cls && a.is_dry = b.is_dry && a.is_scanty = b.is_scanty && a.is_low = b.is_low && a.of_vci = b.of_vci && a.of_mai = b.of_mai && a.of_sown = b.of_sown
let[@def] cause_of (area : t) (w : window) : cause =
  let v = vci_level w.vci in let m = mai_level w.mai in
  { cls = class_of_levels v m area; is_dry = w.dry; is_scanty = w.scanty; is_low = one_if (spi_is_low w.spi); of_vci = v; of_mai = m; of_sown = area }

(* Two lists are made: one of the windows of class 2 and 3, one of those of class 1. *)
type kind = Heavy | Mild
let[@def] of_kind (kind : kind) (c : t) : bool = match kind with Heavy -> 2Z <= c | Mild -> c = 1Z
(* The causes of the windows that count, one for each window. *)
let[@def] rec causes (kind : kind) (onset : t) (area : t) (week : t) (l : window list) : cause list =
  match l with
  | [] -> []
  | w :: rest ->
    let later = causes kind onset area (week + 1Z) rest in
    if counts onset week w && of_kind kind (cause_of area w).cls then cause_of area w :: later else later

let[@def] rec size (l : cause list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + size rest
let[@def] rec times (c : cause) (l : cause list) : t = match l with [] -> 0Z | d :: rest -> one_if (same_cause c d) + times c rest

(* {2 The order of the causes} *)

let[@def] trigger_place (c : cause) : t =
  match c.is_dry = 1Z, c.is_scanty = 1Z, c.is_low = 1Z with
  | false, false, true -> 1Z | true, false, true -> 2Z | true, true, true -> 3Z | true, true, false -> 4Z
  | true, false, false -> 5Z | false, true, true -> 6Z | false, true, false -> 7Z | false, false, false -> 8Z
(* Moderate, normal, severe. *)
let[@def] level_place (v : t) : t = if v = 1Z then 1Z else if v = 0Z then 2Z else 3Z
(* [a] stands before [b]. [all] has the cause of each window. *)
let[@def] before (all : cause list) (a : cause) (b : cause) : bool =
  let m = times a all in let n = times b all in
  if m <> n then n < m
  else if a.cls <> b.cls then b.cls < a.cls
  else if trigger_place a <> trigger_place b then trigger_place a < trigger_place b
  else if a.of_vci <> b.of_vci then level_place a.of_vci < level_place b.of_vci
  else if a.of_mai <> b.of_mai then level_place a.of_mai < level_place b.of_mai
  else level_place a.of_sown < level_place b.of_sown

(* [c] at its place in a list that is in order. A cause that is there is not put in again. *)
let[@def] rec put_in (all : cause list) (c : cause) (l : cause list) : cause list =
  match l with [] -> [ c ] | d :: rest -> if same_cause c d then l else if before all c d then c :: l else d :: put_in all c rest
(* The different causes of [l], in order. *)
let[@def] rec in_order (all : cause list) (l : cause list) : cause list = match l with [] -> [] | c :: rest -> put_in all c (in_order all rest)
let[@def] rec first (n : t) (l : cause list) : cause list =
  if n <= 0Z then [] else match l with [] -> [] | c :: rest -> c :: first (n - 1Z) rest

(* {2 The numbers of the answer} *)

(* Each cause with its windows. *)
let[@def] rec cause_numbers (all : cause list) (l : cause list) (onto : t list) : t list =
  match l with
  | [] -> onto
  | c :: rest -> c.cls :: c.is_dry :: c.is_scanty :: c.is_low :: c.of_vci :: c.of_mai :: c.of_sown :: times c all :: cause_numbers all rest onto
(* How many windows, how many different causes, how many of them are given, and these. *)
let[@def] list_numbers (top : t) (all : cause list) (onto : t list) : t list =
  let l = in_order all all in let given = first top l in size all :: size l :: size given :: cause_numbers all given onto

let[@def] rec put_before (a : t list) (onto : t list) : t list = match a with [] -> onto | v :: rest -> v :: put_before rest onto

type season = { onset : t; crop : t; sown : t; usual : t; least : t; top : t; windows : window list }
(* Nothing when the season is not known. Otherwise the drought weeks and whether it is a drought year, and in one the labels and both lists. *)
let[@def] explained (s : season) : t list =
  if s.onset = -1Z || s.crop = 0Z then []
  else
    let area = sown_level s.sown s.usual in
    let n = drought_weeks s.onset area s.windows s.onset in
    if n < s.least then [ n; 0Z ]
    else
      n :: 1Z :: put_before (labels s.onset area s.windows 19Z)
        (list_numbers s.top (causes Heavy s.onset area 19Z s.windows) (list_numbers s.top (causes Mild s.onset area 19Z s.windows) []))

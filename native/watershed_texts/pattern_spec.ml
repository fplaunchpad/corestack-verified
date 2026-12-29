(* Section 12 of the rule: a table of patterns with conditions. Definition.

   A question is [12 unknown W F P], the F kinds of the figures, the P patterns, and the W watersheds.

   A kind is 0 for one and 1 for any. A pattern is [counted n] and n conditions, and a condition is the number of a figure, a sign, and the two parts of the
   limit. A watershed has for each figure one cell, or for a figure of the kind any [0 reason] when the list is absent, or [1 n] and n cells. A cell is three
   words here: the two parts of the fraction, or the mark twice, and the reason. *)
open Bigint
open Word_spec
open Cell_spec

(* {1 Fractions}  [down] is above 0 in every question that is not refused. *)

type fraction = { up : t; down : t }
let[@def] compares (op : t) (x : fraction) (y : fraction) : bool = holds op (x.up * y.down) (y.up * x.down)
(* 10 to the power of [n]. *)
let[@def] rec ten_to (n : t) : t = if n <= 0Z then 1Z else 10Z * ten_to (n - 1Z)
[@@decreases if n <= 0Z then 0Z else n]

(* {1 Figures and conditions} *)

type value = { f : fraction option; r : t }
type entry = One of value | Any of value list | Absent of t
(* The words of the table as they stand, with its counts taken out. *)
type condition = { figure_ : word; op : word; up_ : word; down_ : word }
type pattern = { counted : word; conditions : condition list }

let[@def] value_of (a : word) (b : word) (r : word) : value =
  match a, b, r with Word (Some up), Word (Some down), Word (Some r) -> { f = Some { up; down }; r } | Word None, Word None, Word (Some r) -> { f = None; r } | _ -> { f = None; r = -1Z }
let[@def] limit_of (c : condition) : fraction = { up = number c.up_; down = number c.down_ }

(* The states: 1 holds, 0 fails, or missing with a reason. *)
let[@def] of_one (op : t) (limit : fraction) (x : value) : cell = match x.f with Some f -> known (one_if (compares op f limit)) | None -> missing x.r
(* Some known one makes it true. *)
let[@def] rec some_holds (op : t) (limit : fraction) (l : value list) : bool = match l with [] -> false | x :: rest -> (match x.f with Some f -> compares op f limit | None -> false) || some_holds op limit rest
let[@def] rec first_unknown (l : value list) : t = match l with [] -> 0Z | x :: rest -> if x.r <> 0Z then x.r else first_unknown rest
let[@def] of_any (op : t) (limit : fraction) (l : value list) : cell = if some_holds op limit l then known 1Z else over (first_unknown l) 0Z
let[@def] rec entry_at (l : entry list) (i : t) : entry = match l with [] -> Absent 5Z | x :: rest -> if i <= 1Z then x else entry_at rest (i - 1Z)
(* [unknown] is 0 when a pattern stays undecided and 1 when it fails. *)
let[@def] state (unknown : t) (l : entry list) (c : condition) : cell =
  let s = (match entry_at l (number c.figure_) with One x -> of_one (number c.op) (limit_of c) x | Any x -> of_any (number c.op) (limit_of c) x | Absent r -> missing r) in
  if s.why <> 0Z && unknown = 1Z then known 0Z else s
let[@def] rec states (unknown : t) (l : entry list) (c : condition list) : cell list = match c with [] -> [] | x :: rest -> state unknown l x :: states unknown l rest

(* {1 Patterns} *)

let[@def] rec some_fails (l : cell list) : bool = match l with [] -> false | s :: rest -> (s.why = 0Z && num s = 0Z) || some_fails rest
let[@def] rec how_many_hold (l : cell list) : t = match l with [] -> 0Z | s :: rest -> one_if (s.why = 0Z && num s = 1Z) + how_many_hold rest
let[@def] pattern_state (l : cell list) : cell = if some_fails l then known 0Z else over (first_missing l) 1Z
(* The answers of a watershed: for each pattern its state and how many of its conditions hold, and behind them the intensity and how many are unknown. *)
let[@def] rec pattern_answers (unknown : t) (l : entry list) (table : pattern list) (hold : t) (open_ : t) (rest : t option list) : t option list =
  match table with
  | [] -> Some hold :: Some open_ :: rest
  | p :: more ->
    let s = states unknown l p.conditions in let x = pattern_state s in let counts = number p.counted = 1Z in
    put x (Some (how_many_hold s) :: pattern_answers unknown l more (hold + one_if (counts && x.why = 0Z && num x = 1Z)) (open_ + one_if (counts && x.why <> 0Z)) rest)
let[@def] rec watershed_answers (unknown : t) (table : pattern list) (l : entry list list) : t option list =
  match l with [] -> [] | x :: rest -> pattern_answers unknown x table 0Z 0Z (watershed_answers unknown table rest)

(* {1 Reading}  Each gives what stands in front, and the words behind it. *)

type kinds_read = Kinds of t list * word list | No_kinds
let[@def] rec kinds_of (n : t) (l : word list) : kinds_read =
  if n <= 0Z then Kinds ([], l)
  else match l with Word (Some k) :: rest when k = 0Z || k = 1Z -> (match kinds_of (n - 1Z) rest with Kinds (a, b) -> Kinds (k :: a, b) | No_kinds -> No_kinds) | _ -> No_kinds
[@@decreases if n < 0Z then 0Z else n]
type conditions_read = Conditions of condition list * word list | No_conditions
let[@def] rec conditions_of (n : t) (l : word list) : conditions_read =
  if n <= 0Z then Conditions ([], l)
  else match l with
    | figure_ :: op :: up_ :: down_ :: rest -> (match conditions_of (n - 1Z) rest with Conditions (a, b) -> Conditions ({ figure_; op; up_; down_ } :: a, b) | No_conditions -> No_conditions)
    | _ -> No_conditions
[@@decreases if n < 0Z then 0Z else n]
type table_read = Table of pattern list * word list | No_table
let[@def] rec table_of (n : t) (l : word list) : table_read =
  if n <= 0Z then Table ([], l)
  else match l with
    | counted :: Word (Some m) :: rest when 0Z <= m ->
      (match conditions_of m rest with
       | No_conditions -> No_table
       | Conditions (conditions, b) -> (match table_of (n - 1Z) b with Table (more, b) -> Table ({ counted; conditions } :: more, b) | No_table -> No_table))
    | _ -> No_table
[@@decreases if n < 0Z then 0Z else n]
type values_read = Values of value list * word list | No_values
let[@def] rec values_of (n : t) (l : word list) : values_read =
  if n <= 0Z then Values ([], l)
  else match l with a :: b :: r :: rest -> (match values_of (n - 1Z) rest with Values (x, y) -> Values (value_of a b r :: x, y) | No_values -> No_values) | _ -> No_values
[@@decreases if n < 0Z then 0Z else n]
type entry_read = Entry of entry * word list | No_entry
let[@def] entry_of (kind : t) (l : word list) : entry_read =
  if kind = 0Z then (match l with a :: b :: r :: rest -> Entry (One (value_of a b r), rest) | _ -> No_entry)
  else match l with
    | Word (Some there) :: w :: rest ->
      if there = 0Z then Entry (Absent (match w with Word (Some r) -> r | _ -> -1Z), rest)
      else if there = 1Z then
        (match w with Word (Some n) when 0Z <= n -> (match values_of n rest with Values (x, y) -> Entry (Any x, y) | No_values -> No_entry) | _ -> No_entry)
      else No_entry
    | _ -> No_entry
type watershed_read = Watershed of entry list * word list | No_watershed
let[@def] rec watershed_of (kinds : t list) (l : word list) : watershed_read =
  match kinds with
  | [] -> Watershed ([], l)
  | k :: more ->
    (match entry_of k l with No_entry -> No_watershed | Entry (x, b) -> (match watershed_of more b with Watershed (a, b) -> Watershed (x :: a, b) | No_watershed -> No_watershed))
type watersheds_read = Watersheds of entry list list | No_watersheds
(* The last word belongs to the last watershed. *)
let[@def] rec watersheds_of (kinds : t list) (n : t) (l : word list) : watersheds_read =
  if n <= 0Z then (match l with [] -> Watersheds [] | _ :: _ -> No_watersheds)
  else match watershed_of kinds l with No_watershed -> No_watersheds | Watershed (x, b) -> (match watersheds_of kinds (n - 1Z) b with Watersheds more -> Watersheds (x :: more) | No_watersheds -> No_watersheds)
[@@decreases if n < 0Z then 0Z else n]

(* {1 Refusals}  [top] is 10^300. *)

let[@def] is_condition (top : t) (figures : t) (c : condition) : bool = is_from_to 1Z c.figure_ figures && is_from_to 1Z c.op 6Z && is_from_to (0Z - top) c.up_ top && is_from_to 1Z c.down_ top
let[@def] rec are_conditions (top : t) (figures : t) (l : condition list) : bool = match l with [] -> true | c :: rest -> is_condition top figures c && are_conditions top figures rest
let[@def] rec is_table (top : t) (figures : t) (l : pattern list) : bool = match l with [] -> true | p :: rest -> is_from_to 0Z p.counted 1Z && are_conditions top figures p.conditions && is_table top figures rest

let[@def] rec how_many_conditions (l : condition list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many_conditions rest
let[@def] rec none_long (l : pattern list) : bool = match l with [] -> true | p :: rest -> 1Z <= how_many_conditions p.conditions && how_many_conditions p.conditions <= 20Z && none_long rest
let[@def] rec how_many_values (l : value list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many_values rest
let[@def] rec short_lists (l : entry list) : bool = match l with [] -> true | x :: rest -> (match x with Any v -> how_many_values v <= 10_000Z | One _ | Absent _ -> true) && short_lists rest
let[@def] rec all_short (l : entry list list) : bool = match l with [] -> true | x :: rest -> short_lists x && all_short rest

let[@def] is_value (top : t) (x : value) : bool =
  0Z <= x.r && x.r <= 5Z && (match x.f with None -> x.r <> 0Z | Some f -> x.r = 0Z && 0Z - top <= f.up && f.up <= top && 1Z <= f.down && f.down <= top)
let[@def] rec are_values (top : t) (l : value list) : bool = match l with [] -> true | x :: rest -> is_value top x && are_values top rest
let[@def] is_entry (top : t) (x : entry) : bool = match x with One v -> is_value top v | Any l -> are_values top l | Absent r -> 1Z <= r && r <= 5Z
let[@def] rec are_entries (top : t) (l : entry list) : bool = match l with [] -> true | x :: rest -> is_entry top x && are_entries top rest
let[@def] rec are_watersheds (top : t) (l : entry list list) : bool = match l with [] -> true | x :: rest -> are_entries top x && are_watersheds top rest

let[@def] pattern_reply (l : word list) : t option list =
  match l with
  | _ :: unknown :: Word (Some n) :: Word (Some figures) :: Word (Some patterns) :: rest ->
    if not (0Z <= n && 0Z <= figures && 0Z <= patterns) then refuse 2Z
    else
      (match kinds_of figures rest with
       | No_kinds -> refuse 2Z
       | Kinds (kinds, rest) ->
         (match table_of patterns rest with
          | No_table -> refuse 2Z
          | Table (table, rest) ->
            (* Without a figure a watershed has no word, so their number is not counted down: it could be of any size. *)
            if figures = 0Z then
              (match rest with
               | _ :: _ -> refuse 2Z
               | [] -> if is_from_to 0Z unknown 1Z && is_table (ten_to 300Z) figures table then refuse 12Z else refuse 11Z)
            else
            (match watersheds_of kinds n rest with
             | No_watersheds -> refuse 2Z
             | Watersheds all ->
               let top = ten_to 300Z in
               if not (is_from_to 0Z unknown 1Z && is_table top figures table) then refuse 11Z
               else if 100_000Z < n || figures < 1Z || 1_000Z < figures || 100Z < patterns || not (none_long table) || not (all_short all) then refuse 12Z
               else if not (are_watersheds top all) then refuse 13Z
               else Some 0Z :: watershed_answers (number unknown) table all)))
  | _ -> refuse 2Z

(* {1 The published table}  F and P, the kinds, and the patterns. An area is in square centimetres: 1 ha is 100,000,000. *)

let[@def] published (u : unit) : t list =
  [ 13Z; 8Z;
    0Z; 0Z; 0Z; 0Z; 0Z; 0Z; 0Z; 0Z; 0Z; 0Z; 1Z; 1Z; 0Z;
    1Z; 2Z; 1Z; 2Z; 0Z; 1Z; 2Z; 1Z; -1Z; 1Z;                                 (* groundwater stress *)
    1Z; 2Z; 3Z; 5Z; 2Z; 1Z; 4Z; 5Z; 2Z; 1Z;                                  (* drought *)
    1Z; 2Z; 5Z; 4Z; 30Z; 100Z; 6Z; 1Z; -1Z; 1Z;                              (* irrigation risk *)
    1Z; 2Z; 7Z; 3Z; 3_000_000_000Z; 1Z; 8Z; 3Z; 3_000_000_000Z; 1Z;          (* low yield *)
    1Z; 1Z; 9Z; 3Z; 5_000_000_000Z; 1Z;                                      (* forest loss *)
    1Z; 1Z; 10Z; 5Z; 1Z; 1Z;                                                 (* mining *)
    0Z; 2Z; 11Z; 3Z; 17Z; 1Z; 12Z; 3Z; 33Z; 1Z;                              (* castes and tribes *)
    0Z; 1Z; 13Z; 4Z; 100Z; 1Z ]                                              (* few works *)
let[@def] rec in_front (l : t list) (rest : word list) : word list = match l with [] -> rest | v :: more -> Word (Some v) :: in_front more rest
(* [120 unknown W] and the watersheds is a question with this table. *)
let[@def] with_published (l : word list) : word list =
  match l with Word (Some k) :: unknown :: n :: rest when k = 120Z -> Word (Some 12Z) :: unknown :: n :: in_front (published ()) rest | _ -> l

(* Section 12: what pattern_spec.ml reads from a line stands at the places that pattern_plain.ml names, and both refuse the same lines. *)
open Bigint
open Word_spec
open Cell_spec
open Pattern_spec
open Plain
open Pattern_plain
open Place_laws

(* {1 What stands where} *)

let[@def] conditions_end (c : t) (x : condition list) : t = c + 4Z * how_many_conditions x
let[@def] rec conditions_here (l : word list) (c : t) (x : condition list) : bool @ ghost = ghost_ (match x with
  | [] -> true
  | y :: r -> y.figure_ === word_at l c && y.op === word_at l (c + 1Z) && y.up_ === word_at l (c + 2Z) && y.down_ === word_at l (c + 3Z) && conditions_here l (c + 4Z) r)
let[@def] rec table_here (l : word list) (p : t) (x : pattern list) : bool @ ghost = ghost_ (match x with
  | [] -> true
  | y :: r -> y.counted === word_at l p && number_at l (p + 1Z) = how_many_conditions y.conditions && conditions_here l (p + 2Z) y.conditions && table_here l (pattern_end l p) r)
let[@def] rec kinds_here (l : word list) (f : t) (x : t list) : bool @ ghost = ghost_ (match x with
  | [] -> number_at l 3Z < f
  | k :: r -> f <= number_at l 3Z && k = number_at l (4Z + f) && kinds_here l (f + 1Z) r)
let[@def] is_value_at (l : word list) (p : t) (x : value) : bool @ ghost = ghost_ (x === value_of (word_at l p) (word_at l (p + 1Z)) (word_at l (p + 2Z)))
let[@def] rec values_here (l : word list) (p : t) (x : value list) : bool @ ghost = ghost_ (match x with [] -> true | y :: r -> is_value_at l p y && values_here l (p + 3Z) r)
let[@def] entry_here (l : word list) (f : t) (p : t) (x : entry) : bool @ ghost = ghost_ (match x with
  | One y -> is_single l f && is_value_at l p y
  | Any y -> not (is_single l f) && number_at l p = 1Z && number_at l (p + 1Z) = how_many_values y && values_here l (p + 2Z) y
  | Absent r -> not (is_single l f) && number_at l p = 0Z && (match word_at l (p + 1Z) with Word (Some v) -> r = v | _ -> r = -1Z))
let[@def] rec entries_here (l : word list) (f : t) (p : t) (x : entry list) : bool @ ghost = ghost_ (match x with
  | [] -> number_at l 3Z < f
  | y :: r -> f <= number_at l 3Z && entry_here l f p y && entries_here l (f + 1Z) (entry_end l f p) r)
let[@def] rec watersheds_here (l : word list) (w : t) (x : entry list list) : bool @ ghost = ghost_ (match x with [] -> true | y :: r -> entries_here l 1Z w y && watersheds_here l (watershed_end l w) r)
let[@def] rec how_many_patterns (x : pattern list) : t = match x with [] -> 0Z | _ :: r -> 1Z + how_many_patterns r
let[@def] rec how_many_watersheds (x : entry list list) : t = match x with [] -> 0Z | _ :: r -> 1Z + how_many_watersheds r

(* {1 Reading} *)

let rec (conditions_read @ total) (l : word list) (c : {c : t | 0Z <= c && c <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match conditions_of n (rest_at l c) with
      | No_conditions -> amount l < c + 4Z * n
      | Conditions (x, b) -> c + 4Z * n <= amount l && how_many_conditions x = n && conditions_here l c x && b === rest_at l (c + 4Z * n)} =
  let r = rest_at l c in conditions_of_def n r; step l c; step l (c + 1Z); step l (c + 2Z); step l (c + 3Z); how_many_conditions_def []; conditions_here_def l c [];
  if n = 0Z then () else match r with
    | figure_ :: op :: up_ :: down_ :: rest -> conditions_read l (c + 4Z) (n - 1Z);
      (match conditions_of (n - 1Z) rest with Conditions (x, _) -> let y = { figure_; op; up_; down_ } :: x in how_many_conditions_def y; conditions_here_def l c y | No_conditions -> ())
    | _ -> ()
[@@decreases n]
let rec (table_read @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match table_of n (rest_at l p) with
      | No_table -> not (table_fits l p n)
      | Table (x, b) -> table_fits l p n && how_many_patterns x = n && table_here l p x && (let e = table_end l p n in p <= e && e <= amount l && b === rest_at l e)} =
  let r = rest_at l p in table_of_def n r; table_fits_def l p n; table_end_def l p n; pattern_end_def l p; step l p; step l (p + 1Z); word_is l (p + 1Z); how_many_patterns_def []; table_here_def l p [];
  if n = 0Z then () else match r with
    | counted :: Word (Some m) :: rest when 0Z <= m ->
      conditions_read l (p + 2Z) m;
      (match conditions_of m rest with
       | No_conditions -> ()
       | Conditions (conditions, b) -> table_read l (pattern_end l p) (n - 1Z);
         (match table_of (n - 1Z) b with Table (more, _) -> let y = { counted; conditions } :: more in how_many_patterns_def y; table_here_def l p y | No_table -> ()))
    | _ -> ()
[@@decreases n]
let rec (kinds_read @ total) (l : word list) (f : {f : t | 1Z <= f && f <= number_at l 3Z + 1Z && 4Z + f <= amount l}) :
    {u : unit | let e = table_at l in match kinds_of (number_at l 3Z - f + 1Z) (rest_at l (4Z + f)) with
      | No_kinds -> not (kinds_fit l (4Z + f) e)
      | Kinds (x, b) -> kinds_fit l (4Z + f) e && kinds_here l f x && e <= amount l && b === rest_at l e} =
  let n = number_at l 3Z - f + 1Z in let r = rest_at l (4Z + f) in let e = table_at l in table_at_def l; kinds_of_def n r; kinds_fit_def l (4Z + f) e; step l (4Z + f); word_is l (4Z + f); kinds_here_def l f [];
  if n = 0Z then () else match r with
    | Word (Some k) :: rest when k = 0Z || k = 1Z -> kinds_read l (f + 1Z); (match kinds_of (n - 1Z) rest with Kinds (x, _) -> kinds_here_def l f (k :: x) | No_kinds -> ())
    | _ -> ()
[@@decreases number_at l 3Z - f + 1Z]
let rec (values_read @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match values_of n (rest_at l p) with
      | No_values -> amount l < p + 3Z * n
      | Values (x, b) -> p + 3Z * n <= amount l && how_many_values x = n && values_here l p x && b === rest_at l (p + 3Z * n)} =
  let r = rest_at l p in values_of_def n r; step l p; step l (p + 1Z); step l (p + 2Z); how_many_values_def []; values_here_def l p [];
  if n = 0Z then () else match r with
    | a :: b :: c :: rest -> values_read l (p + 3Z) (n - 1Z);
      (match values_of (n - 1Z) rest with Values (x, _) -> let y = value_of a b c in is_value_at_def l p y; how_many_values_def (y :: x); values_here_def l p (y :: x) | No_values -> ())
    | _ -> ()
[@@decreases n]
let (entry_read @ total) (l : word list) (f : t) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match entry_of (number_at l (4Z + f)) (rest_at l p) with
      | No_entry -> not (entry_fits l f p)
      | Entry (x, b) -> entry_fits l f p && entry_here l f p x && (let e = entry_end l f p in p <= e && e <= amount l && b === rest_at l e)} =
  let r = rest_at l p in let k = number_at l (4Z + f) in entry_of_def k r; entry_fits_def l f p; entry_end_def l f p; is_single_def l f; step l p; step l (p + 1Z); step l (p + 2Z); word_is l p; word_is l (p + 1Z);
  if k = 0Z then (match r with a :: b :: c :: _ -> let y = value_of a b c in is_value_at_def l p y; entry_here_def l f p (One y) | _ -> ())
  else match r with
    | Word (Some there) :: w :: rest ->
      if there = 0Z then entry_here_def l f p (Absent (match w with Word (Some r) -> r | _ -> -1Z))
      else if there = 1Z then (match w with Word (Some n) when 0Z <= n -> values_read l (p + 2Z) n; (match values_of n rest with Values (x, _) -> entry_here_def l f p (Any x) | No_values -> ()) | _ -> ())
      else ()
    | _ -> ()
let (end_step @ total) (l : word list) (f : t) (p : t) : {u : unit | let g = number_at l 3Z + 1Z in figure_at l f p g = (if g <= f then p else figure_at l (f + 1Z) (entry_end l f p) g)} = figure_at_def l f p (number_at l 3Z + 1Z)
let rec (entries_read @ total) (l : word list) (f : t) (k : {k : t list | kinds_here l f k}) (p : {p : t | 0Z <= p && p <= amount l}) :
    {u : unit | match watershed_of k (rest_at l p) with
      | No_watershed -> not (entries_fit l f p)
      | Watershed (x, b) -> entries_fit l f p && entries_here l f p x && (let e = figure_at l f p (number_at l 3Z + 1Z) in p <= e && e <= amount l && b === rest_at l e)} =
  let r = rest_at l p in watershed_of_def k r; kinds_here_def l f k; entries_fit_def l f p; end_step l f p; entries_here_def l f p [];
  match k with
  | [] -> ()
  | kind :: more -> entry_read l f p;
    (match entry_of kind r with
     | No_entry -> ()
     | Entry (y, b) -> entries_read l (f + 1Z) more (entry_end l f p); (match watershed_of more b with Watershed (x, _) -> entries_here_def l f p (y :: x) | No_watershed -> ()))
let rec (watersheds_read @ total) (l : word list) (k : {k : t list | kinds_here l 1Z k}) (w : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n}) :
    {u : unit | match watersheds_of k n (rest_at l w) with No_watersheds -> not (watersheds_fit l w n) | Watersheds x -> watersheds_fit l w n && watersheds_here l w x && how_many_watersheds x = n} =
  let r = rest_at l w in watersheds_of_def k n r; watersheds_fit_def l w n; watershed_end_def l w; watersheds_here_def l w []; how_many_watersheds_def []; amount_rest l w; amount_def r;
  if n = 0Z then (match r with [] -> () | _ :: more -> amount_up more)
  else begin entries_read l 1Z k w;
    match watershed_of k r with
    | No_watershed -> ()
    | Watershed (y, b) -> watersheds_read l k (watershed_end l w) (n - 1Z); (match watersheds_of k (n - 1Z) b with Watersheds x -> watersheds_here_def l w (y :: x); how_many_watersheds_def (y :: x) | No_watersheds -> ()) end
[@@decreases n]

(* {1 Refusals} *)

let rec (hundreds @ total) (n : {n : t | 0Z <= n}) : {u : unit | hundred_to n = ten_to (2Z * n)} = hundred_to_def n; ten_to_def (2Z * n); ten_to_def (2Z * n - 1Z); if n = 0Z then () else hundreds (n - 1Z)
[@@decreases n]
let (greatest_is @ total) (u : unit) : {u : unit | greatest () = ten_to 300Z} = greatest_def (); hundreds 150Z

let rec (how_many_up @ total) (x : condition list) : {u : unit | 0Z <= how_many_conditions x} = how_many_conditions_def x; match x with [] -> () | _ :: r -> how_many_up r
let rec (values_up @ total) (x : value list) : {u : unit | 0Z <= how_many_values x} = how_many_values_def x; match x with [] -> () | _ :: r -> values_up r
let rec (conditions_are @ total) (l : word list) (c : t) (x : {x : condition list | conditions_here l c x}) : {u : unit | are_conditions (ten_to 300Z) (number_at l 3Z) x === not (bad_conditions l c (conditions_end c x))} =
  greatest_is (); let top = greatest () in let stop = conditions_end c x in are_conditions_def top (number_at l 3Z) x; conditions_here_def l c x; bad_conditions_def l c stop; how_many_conditions_def x; conditions_end_def c x;
  match x with
  | [] -> ()
  | y :: r -> how_many_up r; is_condition_def top (number_at l 3Z) y; bad_fraction_def l (c + 2Z); argument_is l c 1Z (number_at l 3Z); argument_is l (c + 1Z) 1Z 6Z; argument_is l (c + 2Z) (0Z - top) top; argument_is l (c + 3Z) 1Z top;
    conditions_end_def (c + 4Z) r; conditions_are l (c + 4Z) r
let rec (table_is @ total) (l : word list) (p : t) (x : {x : pattern list | table_here l p x}) :
    {u : unit | is_table (ten_to 300Z) (number_at l 3Z) x === not (bad_table l p (how_many_patterns x)) && none_long x === not (bad_lengths l p (how_many_patterns x)) && 0Z <= how_many_patterns x} =
  let n = how_many_patterns x in is_table_def (ten_to 300Z) (number_at l 3Z) x; none_long_def x; table_here_def l p x; bad_table_def l p n; bad_lengths_def l p n; how_many_patterns_def x; pattern_end_def l p;
  match x with
  | [] -> ()
  | y :: r -> argument_is l p 0Z 1Z; conditions_are l (p + 2Z) y.conditions; conditions_end_def (p + 2Z) y.conditions; outside_def 1Z (number_at l (p + 1Z)) 20Z; table_is l (pattern_end l p) r

let (value_is @ total) (l : word list) (p : t) (x : {x : value | is_value_at l p x}) :
    {u : unit | is_value (ten_to 300Z) x === not (bad_value l p) && (bad_value l p || (x.r = number_at l (p + 2Z) && (match x.f with None -> x.r <> 0Z | Some f -> x.r = 0Z && f.up = number_at l p && f.down = number_at l (p + 1Z))))} =
  greatest_is (); let top = greatest () in is_value_at_def l p x; value_of_def (word_at l p) (word_at l (p + 1Z)) (word_at l (p + 2Z)); is_value_def top x; bad_value_def l p; bad_fraction_def l p;
  word_is l p; word_is l (p + 1Z); word_is l (p + 2Z); argument_is l p (0Z - top) top; argument_is l (p + 1Z) 1Z top; argument_is l (p + 2Z) 0Z 5Z;
  is_from_to_def (0Z - top) (word_at l p) top; is_from_to_def 1Z (word_at l (p + 1Z)) top; is_from_to_def 0Z (word_at l (p + 2Z)) 5Z
let rec (values_are @ total) (l : word list) (p : t) (x : {x : value list | values_here l p x}) : {u : unit | are_values (ten_to 300Z) x === not (bad_values l p (p + 3Z * how_many_values x))} =
  are_values_def (ten_to 300Z) x; values_here_def l p x; how_many_values_def x; bad_values_def l p (p + 3Z * how_many_values x); match x with [] -> () | y :: r -> values_up r; value_is l p y; values_are l (p + 3Z) r
let (entry_is @ total) (l : word list) (f : t) (p : t) (x : {x : entry | entry_here l f p x}) : {u : unit | is_entry (ten_to 300Z) x === not (bad_entry l f p)} =
  is_entry_def (ten_to 300Z) x; entry_here_def l f p x; bad_entry_def l f p; entry_end_def l f p; word_is l (p + 1Z); argument_is l (p + 1Z) 1Z 5Z; is_from_to_def 1Z (word_at l (p + 1Z)) 5Z; match x with One y -> value_is l p y | Any y -> values_are l (p + 2Z) y | Absent _ -> ()
let rec (entries_are @ total) (l : word list) (f : t) (p : t) (x : {x : entry list | entries_here l f p x}) : {u : unit | are_entries (ten_to 300Z) x === not (bad_entries l f p) && short_lists x === not (long_lists l f p)} =
  are_entries_def (ten_to 300Z) x; short_lists_def x; entries_here_def l f p x; bad_entries_def l f p; long_lists_def l f p; match x with [] -> () | y :: r -> entry_is l f p y; entry_here_def l f p y; entries_are l (f + 1Z) (entry_end l f p) r
let rec (watersheds_are @ total) (l : word list) (w : t) (x : {x : entry list list | watersheds_here l w x}) :
    {u : unit | are_watersheds (ten_to 300Z) x === not (bad_watersheds l w (how_many_watersheds x)) && all_short x === not (some_long_list l w (how_many_watersheds x)) && 0Z <= how_many_watersheds x} =
  let n = how_many_watersheds x in are_watersheds_def (ten_to 300Z) x; all_short_def x; watersheds_here_def l w x; how_many_watersheds_def x; bad_watersheds_def l w n; some_long_list_def l w n;
  match x with [] -> () | y :: r -> entries_are l 1Z w y; watersheds_are l (watershed_end l w) r

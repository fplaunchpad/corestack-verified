(* The reason that is given for a refusal is the first one that holds by plain.ml, and none is given exactly when none holds. *)
open Bigint
open Cell_spec
open Question_spec
open Plain
open Place_laws

let rec (how_many_up @ total) (l : line list) : {u : unit | 0Z <= how_many l} = how_many_def l; match l with [] -> () | _ :: r -> how_many_up r
let rec (length_up @ total) (l : t list) : {u : unit | 0Z <= length l} = length_def l; match l with [] -> () | _ :: r -> length_up r
let rec (many_up @ total) (l : value list) : {u : unit | 0Z <= many l} = many_def l; match l with [] -> () | _ :: r -> many_up r

(* {1 Lists of numbers} *)

let rec (outside_is @ total) (l : word list) (i : t) (low : t) (high : t) (a : {a : t list | nums l i a}) : {u : unit | some_outside l i (i + length a) low high === not (all_from_to low high a)} =
  nums_def l i a; length_def a; length_up a; some_outside_def l i (i + length a) low high; all_from_to_def low high a;
  match a with [] -> () | v :: r -> length_up r; from_to_def low v high; outside_is l (i + 1Z) low high r

(* {1 Size} *)

let rec (numbers_short @ total) (l : word list) (i : t) (a : {a : value list | vals l i a}) : {u : unit | values_short a} =
  vals_def l i a; values_short_def a; match a with [] -> () | v :: r -> value_short_def v; numbers_short l (i + 1Z) r
let rec (long_is @ total) (l : word list) (p : t) (f : t) (xs : {xs : line list | lines_stand l p f xs}) : {u : unit | not (lines_short xs) === (f < 0Z && some_long l p (how_many xs))} =
  lines_stand_def l p f xs; lines_short_def xs; how_many_def xs; some_long_def l p (how_many xs);
  match xs with
  | [] -> ()
  | x :: rest ->
    how_many_up rest; line_stands_def l p f x; long_is l (behind_line l p f) f rest;
    if f < 0Z then begin behind_line_def l p f; behind_line_def l p (-1Z); (match x.fields with [ v ] -> values_short_def x.fields; values_short_def []; value_short_def v | _ -> ()) end else numbers_short l (p + 1Z) x.fields
let (large_is @ total) (l : word list) (p : t) (f : t) (layer : {x : layer | layer_stands l p f x}) :
    {u : unit | not (layer_small layer) === (too_many l p || (f < 0Z && number_at l p <> 0Z && some_long l (p + 2Z) (number_at l (p + 1Z))))} =
  layer_stands_def l p f layer; too_many_def l p; layer_small_def layer; match layer with Absent -> () | Lines xs -> long_is l (p + 2Z) f xs

(* {1 Range} *)

let[@def transparent] which (s : topic) : t = match s with Lists -> 1Z | Distances -> 2Z | Animals -> 3Z | People -> 4Z | Kinds _ -> 5Z | Height -> 6Z | Areas -> 7Z
let[@def transparent] sectors_of (s : topic) : t = match s with Kinds n -> n | _ -> 0Z
let (value_is @ total) (sort : topic) (l : word list) (i : t) (j : {j : t | 0Z <= j}) (v : {v : value | v === (if number_at l i = gone () then Blank else Num (number_at l i))}) :
    {u : unit | sort === Lists || bad_value l i (which sort) j (sectors_of sort) === not (value_right sort j v)} =
  let w = which sort in let n = sectors_of sort in let x = number_at l i in
  value_right_def sort j v; bad_value_def l i w j n; lowest_def w j; highest_def w j n;
  from_to_def 0Z x 100_000_000Z; from_to_def 0Z x 10_000_000Z; from_to_def 0Z x 10_000Z; from_to_def 0Z x 1Z; from_to_def 1Z x n; from_to_def (-1_000_000Z) x 10_000_000Z; from_to_def 0Z x 10_000_000_000_000Z
let rec (bad_is @ total) (sort : {s : topic | not (s === Lists)}) (l : word list) (i : t) (j : {j : t | 0Z <= j}) (a : {a : value list | vals l i a}) :
    {u : unit | some_bad l i (i + many a) (which sort) j (sectors_of sort) === not (values_right sort j a)} =
  vals_def l i a; many_def a; many_up a; some_bad_def l i (i + many a) (which sort) j (sectors_of sort); values_right_def sort j a;
  match a with [] -> () | v :: r -> many_up r; value_is sort l i j v; bad_is sort l (i + 1Z) (j + 1Z) r
let rec (bad_lines @ total) (sort : topic) (l : word list) (p : {p : t | 0Z <= p}) (f : {f : t | (f < 0Z) === (sort === Lists)}) (xs : {xs : line list | lines_stand l p f xs}) :
    {u : unit | some_bad_line l p f (how_many xs) (which sort) (sectors_of sort) === not (lines_right sort xs)} =
  lines_stand_def l p f xs; lines_right_def sort xs; how_many_def xs; some_bad_line_def l p f (how_many xs) (which sort) (sectors_of sort);
  match xs with
  | [] -> ()
  | x :: rest ->
    how_many_up rest; line_stands_def l p f x; behind_line_def l p f; bad_lines sort l (behind_line l p f) f rest;
    if f < 0Z then (match x.fields with [ v ] -> values_right_def sort 0Z x.fields; values_right_def sort 1Z []; value_right_def sort 0Z v | _ -> ()) else bad_is sort l (p + 1Z) 0Z x.fields
let (bad_layer_is @ total) (sort : topic) (l : word list) (p : t) (f : {f : t | (f < 0Z) === (sort === Lists)}) (layer : {x : layer | layer_stands l p f x}) :
    {u : unit | bad_layer l p f (which sort) (sectors_of sort) === not (layer_right sort layer)} =
  layer_stands_def l p f layer; bad_layer_def l p f (which sort) (sectors_of sort); layer_right_def sort layer; match layer with Absent -> () | Lines xs -> bad_lines sort l (p + 2Z) f xs
let rec (odd_join @ total) (l : word list) (i : t) (k : {k : t | i <= k}) (stop : {s : t | k <= s}) : {u : unit | some_odd_word l i stop === (some_odd_word l i k || some_odd_word l k stop)} =
  some_odd_word_def l i stop; some_odd_word_def l i k; if i = k then () else odd_join l (i + 1Z) k stop
[@@decreases if i < k then k - i else 0Z]
let rec (odd_lines @ total) (l : word list) (p : {p : t | 0Z <= p}) (f : t) (xs : {xs : line list | lines_stand l p f xs}) : {u : unit | let stop = behind_lines l p f (how_many xs) in p <= stop && some_odd_word l p stop === not (none_odd xs)} =
  lines_stand_def l p f xs; none_odd_def xs; how_many_def xs; behind_lines_def l p f (how_many xs); some_odd_word_def l p p;
  match xs with [] -> () | x :: rest -> how_many_up rest; line_stands_def l p f x; let next = behind_line l p f in odd_lines l next f rest; odd_join l p next (behind_lines l next f (how_many rest))

(* {1 All reasons} *)

let (first_to_hold @ total) (l : word list) (why : {w : t | w = 0Z || (11Z <= w && w <= 13Z)})
    (t : {u : unit | (why = 0Z || wrong l why) && (why = 11Z || not (wrong l 11Z)) && (why = 11Z || why = 12Z || not (wrong l 12Z)) && (why <> 0Z || not (wrong l 13Z))}) :
    {u : unit | if why = 0Z then is_accepted l else is_refused l why && not (is_accepted l)} =
  let last = if why = 0Z then 13Z else why - 1Z in
  is_refused_def l why; is_accepted_def l; none_holds_def l 11Z last; none_holds_def l 12Z last; none_holds_def l 13Z last; none_holds_def l 14Z last;
  none_holds_def l 11Z 13Z; none_holds_def l 12Z 13Z; none_holds_def l 13Z 13Z; none_holds_def l 14Z 13Z

let (villages_refused @ total) (l : word list) (s : {s : section_3 | stands l (Villages s)}) :
    {u : unit | let why = refusal (Villages s) in (why = 11Z) === wrong l 11Z && (why = 11Z || (why = 12Z) === wrong l 12Z) && (why = 11Z || why = 12Z || (why = 13Z) === wrong l 13Z)} =
  refusal_def (Villages s); stands_def l (Villages s); wrong_def l 11Z; wrong_def l 12Z; wrong_def l 13Z;
  zero_or_one_def (number_at l 1Z); zero_or_one_def (number_at l 2Z); zero_or_one_def (number_at l 3Z);
  let p1 = lists_from l in let p2 = distances_from l in let p3 = animals_from l in let p4 = people_from l in lists_from_def l; outside_is l 6Z 1Z s.w s.asked;
  large_is l p1 (-1Z) s.lists; large_is l p2 4Z s.distances; large_is l p3 2Z s.animals; large_is l p4 1Z s.people;
  bad_layer_is Lists l p1 (-1Z) s.lists; bad_layer_is Distances l p2 4Z s.distances; bad_layer_is Animals l p3 2Z s.animals; bad_layer_is People l p4 1Z s.people

let (refused_told @ total) (l : word list) (q : {q : question | stands l q}) : {u : unit | let why = refusal q in if why = 0Z then is_accepted l else is_refused l why && not (is_accepted l)} =
  let why = refusal q in refusal_def q; stands_def l q; wrong_def l 11Z; wrong_def l 12Z; wrong_def l 13Z;
  zero_or_one_def (number_at l 1Z); zero_or_one_def (number_at l 2Z); zero_or_one_def (number_at l 3Z);
  (match q with
   | Villages s -> villages_refused l s; first_to_hold l why ()
   | Features s -> from_to_def 0Z s.s 1_000Z; from_to_def 1Z s.w 100_000Z; large_is l 3Z 2Z s.layer; bad_layer_is (Kinds s.s) l 3Z 2Z s.layer; first_to_hold l why ()
   | Heights s ->
     let p = areas_from l in from_to_def 1Z s.w 100_000Z; large_is l 4Z 3Z s.heights; large_is l p 1Z s.areas; bad_layer_is Height l 4Z 3Z s.heights; bad_layer_is Areas l p 1Z s.areas; first_to_hold l why ()
   | Panchayats s -> source_from_def l; odd_lines l (source_from l) 1Z s.source; first_to_hold l why ())

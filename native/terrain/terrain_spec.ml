(* Terrain of a watershed, and land cover on its plains and slopes. Specification.

   A pixel has a landform, 1 to 11, and a class of land in each of three years, 1 to 13 as in
   [Join_spec.cover]. Landforms are taken as given: they come from an elevation model.
   The rules are those of CoRE Stack's local pipeline. What it leaves open, or what the team
   may want to change, is an argument: the tie of three years, the divisor, the least area
   and the centres. Shares are in hundredths of a percent, rounded down. *)
open Values

(* {1 Arguments} *)

(* The class of three years without a class that most of them have: the smallest number, the
   latest year, or no class. *)
type tie = Lowest | Latest | Nothing

type side = Plains | Slopes

(* [own]: shares on a side are of that side alone. Otherwise they are of plains and slopes
   together. [empty]: land without a class in any of the three years counts in the divisor.
   Otherwise it is left out. Land cover gets a label only in a watershed of more than [least]
   square centimetres. *)
type rule = { tie : tie; own : bool; empty : bool; least : int }

(* The centres of one label, a line for each, in hundredths of a percent. *)
type points = int iarray iarray

(* The three tables of centres, and the terrain labels with which the plains and the slopes
   get a label of their own. Labels are numbered from 0. *)
type centres = {
  of_terrain : points; of_plains : points; of_slopes : points;
  with_plains : int iarray; with_slopes : int iarray }

(* {1 Kinds of terrain}  0 slopes, 1 plains, 2 ridges, 3 valleys, 4 hill slopes, in the order
   of the centres. -1: no landform. *)

(* The kinds of the landforms 1 to 11. *)
let kinds : {o : int iarray | Iarray.length o = 11 && item o 0 = 3 && item o 1 = 3 && item o 2 = 2
    && item o 3 = 3 && item o 4 = 1 && item o 5 = 0 && item o 6 = 2 && item o 7 = 4 && item o 8 = 3
    && item o 9 = 2 && item o 10 = 2} =
    let o = [: 3; 3; 2; 3; 1; 0; 2; 4; 3; 2; 2 :] in
    ghost_ (item_def o 0; item_def o 1; item_def o 2; item_def o 3; item_def o 4; item_def o 5;
    item_def o 6; item_def o 7; item_def o 8; item_def o 9; item_def o 10);
    o
let[@def] terrain (landform : int) = Codes.answer { Codes.first = 1; answers = kinds; other = -1 } landform

(* {1 One class for three years} *)

(* The classes in the order that wins a tie, the smallest or the largest number first. *)
let upward : {o : int iarray | Iarray.length o = 13 && item o 0 = 1 && item o 1 = 2 && item o 2 = 3
    && item o 3 = 4 && item o 4 = 5 && item o 5 = 6 && item o 6 = 7 && item o 7 = 8 && item o 8 = 9
    && item o 9 = 10 && item o 10 = 11 && item o 11 = 12 && item o 12 = 13} =
    let o = [: 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13 :] in
    ghost_ (item_def o 0; item_def o 1; item_def o 2; item_def o 3; item_def o 4; item_def o 5;
    item_def o 6; item_def o 7; item_def o 8; item_def o 9; item_def o 10; item_def o 11; item_def o
    12);
    o
let downward : {o : int iarray | Iarray.length o = 13 && item o 0 = 13 && item o 1 = 12 && item o 2
    = 11 && item o 3 = 10 && item o 4 = 9 && item o 5 = 8 && item o 6 = 7 && item o 7 = 6 && item o
    8 = 5 && item o 9 = 4 && item o 10 = 3 && item o 11 = 2 && item o 12 = 1} =
    let o = [: 13; 12; 11; 10; 9; 8; 7; 6; 5; 4; 3; 2; 1 :] in
    ghost_ (item_def o 0; item_def o 1; item_def o 2; item_def o 3; item_def o 4; item_def o 5;
    item_def o 6; item_def o 7; item_def o 8; item_def o 9; item_def o 10; item_def o 11; item_def o
    12);
    o
(* The key of each year when the latest one wins. *)
let recent : {o : int iarray | Iarray.length o = 3 && item o 0 = 2 && item o 1 = 1 && item o 2 = 0}
    =
    let o = [: 2; 1; 0 :] in
    ghost_ (item_def o 0; item_def o 1; item_def o 2);
    o

let classes : {r : range | r.low = 1 && r.high = 13} = { low = 1; high = 13 }

let (three @ total) (a : int) (b : int) (c : int) :
    {y : int iarray | Iarray.length y = 3 && item y 0 = a && item y 1 = b && item y 2 = c} =
  let y = [: a; b; c :] in
  ghost_ (item_def y 0; item_def y 1; item_def y 2);
  y

(* The most frequent class of the years [a], [b] and [c], the latest last, or 0 for no class.
   A number that is not a class has no vote. There is no tie when the smallest and
   the largest of the most frequent classes are the same. *)
let[@def] usual (tie : tie) (a : int) (b : int) (c : int) =
  let y : int iarray = three a b c in
  match tie with
  | Lowest -> Mode.mode y upward 0
  | Latest ->
    let i : int = Mode.mode_place classes y recent in
    if i < 0 then 0 else item y i
  | Nothing ->
    let m : int = Mode.mode y upward 0 in
    if Mode.mode y downward 0 = m then m else 0

(* {1 Groups of land cover}  1 barren, 2 two crops, 3 shrub, 4 one crop in kharif, 5 one crop in
   another season, 6 trees, 7 three crops. 8: built-up, water and crops of an unknown season,
   which count in the divisor and in no share. 11: no class, because of a tie. *)

(* The groups of the classes 1 to 13. *)
let members : {o : int iarray | Iarray.length o = 13 && item o 0 = 8 && item o 1 = 8 && item o 2 = 8
    && item o 3 = 8 && item o 4 = 8 && item o 5 = 6 && item o 6 = 1 && item o 7 = 4 && item o 8 = 5
    && item o 9 = 2 && item o 10 = 7 && item o 11 = 3 && item o 12 = 6} =
    let o = [: 8; 8; 8; 8; 8; 6; 1; 4; 5; 2; 7; 3; 6 :] in
    ghost_ (item_def o 0; item_def o 1; item_def o 2; item_def o 3; item_def o 4; item_def o 5;
    item_def o 6; item_def o 7; item_def o 8; item_def o 9; item_def o 10; item_def o 11; item_def o
    12);
    o
let[@def] group (kind : int) = Codes.answer { Codes.first = 1; answers = members; other = 11 } kind

(* {1 The code of a pixel, for [Zone]}  1 to 8 and 11: the group, on this side. 9: the other
   side. 12 and 13: this and the other side without a class in any year. 10: other
   terrain. 14: no landform. 15: outside the watershed. *)

let[@def] is_class (v : int) = 1 <= v && v <= 13

let[@def] code (side : side) (tie : tie) (inside : bool) (landform : int) (a : int) (b : int) (c : int) =
  if inside then
    let t : int = terrain landform in
    let here : int = match side with Plains -> 1 | Slopes -> 0 in
    let mapped : bool = is_class a || is_class b || is_class c in
    if t < 0 then 14
    else if t = here then (if mapped then group (usual tie a b c) else 12)
    else if t = 1 - here then (if mapped then 9 else 13)
    else 10
  else 15

(* {1 Areas}  Of a zone [z] with [n] rows of pixels of the areas [a]. *)

(* The area of the landforms below [g] that are of kind [k]. *)
let[@def] rec kind_area (z : Zone.rows) (a : Zone.areas) (n : int) (k : int) (g : int) =
  if 0 < g then
    kind_area z a n k (g - 1) + (if terrain (g - 1) = k then Zone.area z a (g - 1) n else 0)
  else 0
[@@decreases let g : int = g in if 0 < g then g else 0]

(* [p] has the areas of the five kinds, and [w] is their sum. *)
let[@def] terrain_parts (z : Zone.rows) (a : Zone.areas) (p : int iarray) (w : int) =
  let n : int = Iarray.length z in
  Iarray.length p = 5
  && item p 0 = kind_area z a n 0 15 && item p 1 = kind_area z a n 1 15
  && item p 2 = kind_area z a n 2 15 && item p 3 = kind_area z a n 3 15
  && item p 4 = kind_area z a n 4 15
  && w = item p 0 + item p 1 + item p 2 + item p 3 + item p 4

(* [p] has the areas of the groups 1 to 7 on one side, and [w] is the divisor. *)
let[@def] side_parts (own : bool) (empty : bool) (z : Zone.rows) (a : Zone.areas) (p : int iarray) (w : int) =
  let n : int = Iarray.length z in
  Iarray.length p = 7
  && item p 0 = Zone.area z a 1 n && item p 1 = Zone.area z a 2 n && item p 2 = Zone.area z a 3 n
  && item p 3 = Zone.area z a 4 n && item p 4 = Zone.area z a 5 n && item p 5 = Zone.area z a 6 n
  && item p 6 = Zone.area z a 7 n
  && w = item p 0 + item p 1 + item p 2 + item p 3 + item p 4 + item p 5 + item p 6
    + Zone.area z a 8 n + Zone.area z a 11 n + (if own then 0 else Zone.area z a 9 n)
    + (if empty then Zone.area z a 12 n + (if own then 0 else Zone.area z a 13 n) else 0)

(* {1 Shares} *)

let[@def] share (part : int) (whole : int) (q : int) =
  Shares.is_share Rounding.Down Shares.Per_ten_thousand part whole (-1) q

(* The first [n] numbers of [x] are the shares of those of [p]. *)
let[@def] rec all_shares (p : int iarray) (whole : int) (x : int iarray) (n : int) =
  if 0 < n then share (item p (n - 1)) whole (item x (n - 1)) && all_shares p whole x (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 The nearest centre} *)

let[@def] square (x : int) = if x < 0 then Arith.times (- x) (- x) else Arith.times x x

(* The share that coordinate [j] of a centre belongs to. On slopes only barren land, shrub and
   trees count. *)
let[@def] place (slopes : bool) (j : int) =
  if slopes then (if j = 0 then 0 else if j = 1 then 2 else 5) else j

(* The squared distance of the shares [x] to the centre [c], over [n] coordinates. *)
let[@def] rec distance (slopes : bool) (x : int iarray) (c : int iarray) (n : int) =
  if 0 < n then
    distance slopes x c (n - 1) + square (item x (place slopes (n - 1)) - item c (n - 1))
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The squared distance to centre [i], or -1 when there is no such centre. *)
let[@def] far (slopes : bool) (x : int iarray) (cs : points) (i : int) =
  if 0 <= i && i < Iarray.length cs then
    let j : {i : int | 0 <= i && i < Iarray.length cs} = i in
    let c : int iarray = Iarray.Refined.get cs j in
    distance slopes x c (Iarray.length c)
  else -1

(* The same as scores of the places [i]: of all centres, and of all but centre [k]. *)
let[@def] score : bool -> (int iarray @ immutable total -> (points @ immutable total -> (int -> int) @ total)
  @ total) @ total =
  fun slopes x cs i -> far slopes x cs i

let[@def] others : bool -> (int iarray @ immutable total -> (points @ immutable total -> (int -> (int -> int)
  @ total) @ total) @ total) @ total =
  fun slopes x cs k i -> if i = k then -1 else far slopes x cs i

let[@def] no_key (i : int) = 0

(* The smallest distance is the best, and the first of equals. *)
let smallest : {r : Best.rule | not r.largest && r.tie === Best.First && r.range.low = 0
    && r.range.high = 4_611_686_018_427_387_903} =
  { Best.largest = false; tie = Best.First; range = { low = 0; high = 4_611_686_018_427_387_903 } }

let[@def] nearest (slopes : bool) (x : int iarray @ total) (cs : points @ total) =
  Best.best smallest (((score slopes) x) cs) no_key (Iarray.length cs)

(* The nearest centre when centre [k] is left out, or -1 when there is no other. *)
let[@def] second (slopes : bool) (x : int iarray @ total) (cs : points @ total) (k : int) =
  Best.best smallest ((((others slopes) x) cs) k) no_key (Iarray.length cs)

(* The squared distance of the second nearest centre minus that of centre [k], or -1 when there
   is no second one. *)
let[@def] gap (slopes : bool) (x : int iarray @ total) (cs : points @ total) (k : int) =
  let s : int = second slopes x cs k in
  if s < 0 then -1 else far slopes x cs s - far slopes x cs k

(* {1 When rounding cannot have changed the label} *)

(* What rounding can take from the lead of centre [c] over centre [d], when shares are rounded
   down and centres to the nearest whole number. It is [slack] of [Envspec.Terrain] in Lean,
   where [program_safe] proves that a larger lead is safe. *)
let[@def] rec slack (slopes : bool) (x : int iarray) (c : int iarray) (d : int iarray) (n : int) =
  if 0 < n then
    let y : int = item x (place slopes (n - 1)) in
    let a : int = item c (n - 1) in
    let b : int = item d (n - 1) in
    slack slopes x c d (n - 1)
    + (2 * (if a <= b then b - a else 0) + (if y <= a then a - y else y - a) + (if y <= b then b - y else y - b) + 2)
  else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

(* The slack of centre [k] over centre [i], or -1 when one of them is not there. *)
let[@def] slack_to (slopes : bool) (x : int iarray) (cs : points) (k : int) (i : int) =
  if 0 <= k && k < Iarray.length cs && 0 <= i && i < Iarray.length cs then
    let jk : {i : int | 0 <= i && i < Iarray.length cs} = k in
    let ji : {i : int | 0 <= i && i < Iarray.length cs} = i in
    let c : int iarray = Iarray.Refined.get cs jk in
    let d : int iarray = Iarray.Refined.get cs ji in
    slack slopes x c d (Iarray.length c)
  else -1

(* Centre [k] leads over each other one of the first [n] by more than the slack. *)
let[@def] rec safe (slopes : bool) (x : int iarray) (cs : points) (k : int) (n : int) =
  if 0 < n then
    (n - 1 = k || slack_to slopes x cs k (n - 1) < far slopes x cs (n - 1) - far slopes x cs k)
    && safe slopes x cs k (n - 1)
  else true
[@@decreases let n : int = n in if 0 < n then n else 0]

(* {1 Tables of centres that are accepted}  From 1 to 100 centres, each with [size] coordinates
   from 0 to 10,000: 5 for the terrain, 7 for the plains and 3 for the slopes. *)

let[@def] rec coordinates (c : int iarray) (n : int) =
  if 0 < n then 0 <= item c (n - 1) && item c (n - 1) <= 10_000 && coordinates c (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] good_point (size : int) (cs : points) (i : int) =
  if 0 <= i && i < Iarray.length cs then
    let j : {i : int | 0 <= i && i < Iarray.length cs} = i in
    let c : int iarray = Iarray.Refined.get cs j in
    Iarray.length c = size && coordinates c size
  else false

let[@def] rec good_points (size : int) (cs : points) (n : int) =
  if 0 < n then good_point size cs (n - 1) && good_points size cs (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] good_table (size : int) (cs : points) =
  1 <= Iarray.length cs && Iarray.length cs <= 100 && good_points size cs (Iarray.length cs)

(* The first [n] numbers of the list are labels of a table with [size] centres. *)
let[@def] rec labels_of (size : int) (list : int iarray) (n : int) =
  if 0 < n then 0 <= item list (n - 1) && item list (n - 1) < size && labels_of size list (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] good_centres (c : centres) =
  good_table 5 c.of_terrain && good_table 7 c.of_plains && good_table 3 c.of_slopes
  && labels_of (Iarray.length c.of_terrain) c.with_plains (Iarray.length c.with_plains)
  && labels_of (Iarray.length c.of_terrain) c.with_slopes (Iarray.length c.with_slopes)

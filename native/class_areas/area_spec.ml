(* Areas of classes in a watershed. Definition only: it follows section 3 of the rule. *)
open Values
open Borrow_iarray

(* {1 The input} *)

type range = { lo : int; hi : int }
type test = { map : int; ranges : range list }

(* [word] is 1 for "all" and 2 for "any". Any other number is refused. *)
type selection = { word : int; tests : test list }
type term = { weight : int; what : selection }
type figure = { terms : term list; below : selection option }

type grid = int iarray iarray

(* [ids] and each map have [rows] rows of [cols] numbers. [ground] is the area of a pixel of each row. *)
type input = {
  sheds : int; rows : int; cols : int; ground : int iarray; ids : grid; maps : grid iarray;
  fill : int list; figures : figure list }

(* {1 Numbers} *)

let[@def transparent] missing (v : int) = v = -1_000_000

let[@def] cell (g : grid @ immutable total) (r : int) (c : int) = match Vox_iarray.at g r with Some row -> item row c | None -> -1_000_000

module Exact = struct
  open Bigint
  (* [q] is the largest whole number that is at most a / b + 1/2. *)
  let[@def] rounded (a : t) (b : t) (q : t) =
    of_int 2 * q * b <= of_int 2 * a + b && of_int 2 * a + b < of_int 2 * (q + of_int 1) * b
end

(* {1 Steps 1 to 3: one pixel} *)

type status = No | Yes | Open

(* Place [m] of a list, from 0 on. *)
let[@def] rec place (l : int list) (m : int) = match l with [] -> -1_000_000 | v :: later -> if m = 0 then v else place later (m - 1)

(* Step 1. The class of a pixel on a map, with [fill] for a missing one. *)
let[@def] known_class (x : input @ immutable total) (m : int) (r : int) (c : int) =
  match Vox_iarray.at x.maps m with
  | None -> -1_000_000
  | Some g -> if missing (cell g r c) then place x.fill m else cell g r c

let[@def] rec in_a_range (v : int) (l : range list) =
  match l with [] -> false | a :: later -> (a.lo <= v && v <= a.hi) || in_a_range v later

(* Step 2. *)
let[@def] test_status (x : input @ immutable total) (t : test) (r : int) (c : int) =
  let v = known_class x t.map r c in
  if missing v then Open else if in_a_range v t.ranges then Yes else No

let[@def] same (a : status) (b : status) = match a, b with No, No | Yes, Yes | Open, Open -> true | _ -> false

let[@def] rec some_test (x : input @ immutable total) (s : status) (l : test list) (r : int) (c : int) =
  match l with [] -> false | t :: later -> same (test_status x t r c) s || some_test x s later r c

let[@def] rec every_test (x : input @ immutable total) (s : status) (l : test list) (r : int) (c : int) =
  match l with [] -> true | t :: later -> same (test_status x t r c) s && every_test x s later r c

(* Step 3. *)
let[@def] status (x : input @ immutable total) (s : selection) (r : int) (c : int) =
  if s.word = 1 then
    if some_test x No s.tests r c then No else if every_test x Yes s.tests r c then Yes else Open
  else
    if every_test x No s.tests r c then No else if some_test x Yes s.tests r c then Yes else Open

(* {1 Step 4: a watershed} *)

(* What is added up over the pixels of a watershed: their number, or the area of all of them, of those where a
   selection is yes, where two are, or where a term or [below] of a figure is open. *)
type what = Number | Whole | Taken of selection | Both of selection * selection | Unknown of figure

let[@def] rec some_open (x : input @ immutable total) (l : term list) (r : int) (c : int) =
  match l with [] -> false | t :: later -> same (status x t.what r c) Open || some_open x later r c

let[@def] counts (x : input @ immutable total) (q : what) (r : int) (c : int) =
  match q with
  | Number | Whole -> true
  | Taken s -> same (status x s r c) Yes
  | Both (s, b) -> same (status x s r c) Yes && same (status x b r c) Yes
  | Unknown f -> some_open x f.terms r c || (match f.below with Some b -> same (status x b r c) Open | None -> false)

let[@def] amount (x : input @ immutable total) (q : what) (k : int) (r : int) (c : int) : Bigint.t =
  if cell x.ids r c = k && counts x q r c then (match q with Number -> 1Z | _ -> Bigint.of_int (item x.ground r)) else 0Z

(* The first [n] pixels of row [r], and the first [n] rows. *)
let[@def] rec in_row (x : input @ immutable total) (q : what) (k : int) (r : int) (n : int) : Bigint.t =
  if 0 < n then Bigint.add (in_row x q k r (n - 1)) (amount x q k r (n - 1)) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec in_rows (x : input @ immutable total) (q : what) (k : int) (n : int) : Bigint.t =
  if 0 < n then Bigint.add (in_rows x q k (n - 1)) (in_row x q k (n - 1) x.cols) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] total (x : input @ immutable total) (q : what) (k : int) : Bigint.t = in_rows x q k x.rows

(* Weight times area, over the terms. With [below], over the pixels where that is yes too. *)
let[@def] within (t : term) (below : selection option) = match below with None -> Taken t.what | Some b -> Both (t.what, b)

let[@def] rec weighted (x : input @ immutable total) (l : term list) (below : selection option) (k : int) : Bigint.t =
  match l with
  | [] -> 0Z
  | t :: later -> Bigint.add (Bigint.mul (Bigint.of_int t.weight) (total x (within t below) k)) (weighted x later below k)

(* The four results of a figure, one place for each watershed. *)
type column = { area : int iarray; opened : int iarray; under : int iarray; share : int iarray }

(* The results of the watershed [k], which stand at place [k - 1]. *)
let[@def] is_figure (x : input @ immutable total) (f : figure) (o : column) (k : int) =
  let area = item o.area (k - 1) in let opened = item o.opened (k - 1) in let under = item o.under (k - 1) in let share = item o.share (k - 1) in
  if total x Number k = 0Z then missing area && missing opened && missing under && missing share
  else
    Bigint.of_int area = weighted x f.terms None k
    && Bigint.of_int opened = total x (Unknown f) k
    && (match f.below with
        | None -> missing under && missing share
        | Some b ->
          Bigint.of_int under = total x (Taken b) k
          && (if total x (Taken b) k = 0Z then missing share
              else Exact.rounded (Bigint.mul 1_000_000Z (weighted x f.terms f.below k)) (total x (Taken b) k) (Bigint.of_int share)))

let[@def] is_whole (x : input @ immutable total) (whole : int iarray) (k : int) =
  if total x Number k = 0Z then missing (item whole (k - 1)) else Bigint.of_int (item whole (k - 1)) = total x Whole k

(* For the watersheds 1 to [n]. *)
let[@def] rec all_wholes (x : input @ immutable total) (whole : int iarray) (n : int) =
  if 0 < n then is_whole x whole n && all_wholes x whole (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] rec all_figures (x : input @ immutable total) (f : figure) (o : column) (n : int) =
  if 0 < n then is_figure x f o n && all_figures x f o (n - 1) else true
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] is_column (x : input @ immutable total) (f : figure) (o : column) =
  Iarray.length o.area = x.sheds && Iarray.length o.opened = x.sheds && Iarray.length o.under = x.sheds && Iarray.length o.share = x.sheds
  && all_figures x f o x.sheds

let[@def] rec are_columns (x : input @ immutable total) (l : figure list) (o : column list) =
  match l, o with
  | [], [] -> true
  | f :: l, a :: o -> is_column x f a && are_columns x l o
  | _ -> false

type sheet = { whole : int iarray; columns : column list }

let[@def] is_sheet (x : input @ immutable total) (s : sheet) =
  Iarray.length s.whole = x.sheds && all_wholes x s.whole x.sheds && are_columns x x.figures s.columns

(* {1 What is refused}  The ranges of section 2. *)

let[@def] class_ok (v : int) = missing v || (-32_768 <= v && v <= 32_767)

let[@def] id_ok : int -> (int -> (int -> bool) @ total stateless) @ total stateless = fun sheds _ v -> 0 <= v && v <= sheds
let[@def] map_ok : (int -> (int -> bool) @ total stateless) @ total stateless = fun _ v -> class_ok v
let[@def] ground_ok : (int -> (int -> bool) @ total stateless) @ total stateless = fun _ v -> 1 <= v && v <= 100_000_000_000

let[@def] ids_row_ok : int -> (int -> (int -> (int iarray -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun sheds cols _ row -> Iarray.length row = cols && Fill.every (id_ok sheds) row 0 cols

let[@def] map_row_ok : int -> (int -> (int iarray -> bool) @ total stateless) @ total stateless =
  fun cols _ row -> Iarray.length row = cols && Fill.every map_ok row 0 cols

let[@def] grid_ok : int -> (int -> (int -> (grid -> bool) @ total stateless) @ total stateless) @ total stateless =
  fun rows cols _ g -> Iarray.length g = rows && Fill.every (map_row_ok cols) g 0 rows

let[@def] rec sum (a : int iarray) (n : int) : Bigint.t = if 0 < n then Bigint.add (sum a (n - 1)) (Bigint.of_int (item a (n - 1))) else 0Z
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] product (a : int) (b : Bigint.t) : Bigint.t = Bigint.mul (Bigint.of_int a) b

let[@def] pixels_ok (x : input @ immutable total) =
  1 <= x.sheds && x.sheds <= 1_000_000 && 1 <= x.rows && x.rows <= 1_000_000 && 1 <= x.cols && x.cols <= 1_000_000
  && Bigint.( <= ) (product x.rows (Bigint.of_int x.cols)) 1_000_000_000Z
  && Iarray.length x.ground = x.rows && Fill.every ground_ok x.ground 0 x.rows
  && Bigint.( <= ) (product x.cols (sum x.ground x.rows)) 10_000_000_000_000_000Z
  && Iarray.length x.ids = x.rows && Fill.every ((ids_row_ok x.sheds) x.cols) x.ids 0 x.rows
  && 1 <= Iarray.length x.maps && Iarray.length x.maps <= 20 && Fill.every ((grid_ok x.rows) x.cols) x.maps 0 (Iarray.length x.maps)

let[@def] rec ranges_ok (most : int) (l : range list) =
  match l with [] -> true | a :: later -> 0 < most && -32_768 <= a.lo && a.lo <= a.hi && a.hi <= 32_767 && ranges_ok (most - 1) later

let[@def] rec tests_ok (maps : int) (most : int) (l : test list) =
  match l with
  | [] -> true
  | t :: later -> 0 < most && 0 <= t.map && t.map < maps && (match t.ranges with [] -> false | _ -> true) && ranges_ok 64 t.ranges && tests_ok maps (most - 1) later

let[@def] selection_ok (maps : int) (s : selection) = (s.word = 1 || s.word = 2) && tests_ok maps 20 s.tests

let[@def] rec terms_ok (maps : int) (most : int) (l : term list) =
  match l with [] -> true | t :: later -> 0 < most && 1 <= t.weight && t.weight <= 10 && selection_ok maps t.what && terms_ok maps (most - 1) later

let[@def] figure_ok (maps : int) (f : figure) =
  (match f.terms with [] -> false | _ -> true) && terms_ok maps 20 f.terms && (match f.below with None -> true | Some b -> selection_ok maps b)

let[@def] rec figures_ok (maps : int) (most : int) (l : figure list) =
  match l with [] -> true | f :: later -> 0 < most && figure_ok maps f && figures_ok maps (most - 1) later

(* One class or missing for each map. *)
let[@def] rec fill_ok (maps : int) (l : int list) = match l with [] -> maps = 0 | v :: later -> 0 < maps && class_ok v && fill_ok (maps - 1) later

let[@def] table_ok (x : input @ immutable total) =
  fill_ok (Iarray.length x.maps) x.fill
  && (match x.figures with [] -> false | _ -> true) && figures_ok (Iarray.length x.maps) 200 x.figures

let[@def] accepted (x : input @ immutable total) = pixels_ok x && table_ok x

(* The result: nothing for an input that is refused, and all figures otherwise. *)
let[@def] is_answer (x : input @ immutable total) (o : sheet option) =
  match o with None -> not (accepted x) | Some s -> accepted x && is_sheet x s

(* The code for one pixel. For each row the tests of a figure are bound to the rows of their maps. *)
open Values
open Borrow_iarray
open Area_spec
open Area_facts

(* {1 A test bound to a row} *)

(* [line] is the row of the map, [blank] the class for a missing one. The first range stands apart. *)
type probe = { line : int iarray; blank : int; lo : int; hi : int; more : range list }

let[@def] is_probe (x : input @ immutable total) (r : int) (t : test) (p : probe) : bool @ ghost = ghost_ (
  (match Vox_iarray.at x.maps t.map with Some g -> Vox_iarray.at g r === Some p.line | None -> false)
  && Iarray.length p.line = x.cols && p.blank = place x.fill t.map && t.ranges === { lo = p.lo; hi = p.hi } :: p.more)

let[@def] rec are_probes (x : input @ immutable total) (r : int) (l : test list) (p : probe list) : bool @ ghost = ghost_ (
  match l, p with [], [] -> true | t :: l, a :: p -> is_probe x r t a && are_probes x r l p | _ -> false)

(* [pay] is the weight times the area of a pixel of the row. *)
type part = { pay : int; word : int; probes : probe list }

let[@def] is_part (x : input @ immutable total) (r : int) (t : term) (p : part) : bool @ ghost = ghost_ (
  Bigint.of_int p.pay = Bigint.mul (Bigint.of_int t.weight) (Bigint.of_int (item x.ground r)) && p.word = t.what.word && are_probes x r t.what.tests p.probes)

let[@def] rec are_parts (x : input @ immutable total) (r : int) (l : term list) (p : part list) : bool @ ghost = ghost_ (
  match l, p with [], [] -> true | t :: l, a :: p -> is_part x r t a && are_parts x r l p | _ -> false)

(* {1 Binding}  Once for each row and figure. *)

let (bind_test @ total) (x : {x : input | pixels_ok x}) (r : {r : int | 0 <= r && r < x.rows}) (t : {t : test | 0 <= t.map && t.map < Iarray.length x.maps && (match t.ranges with [] -> false | _ -> true)}) :
    {p : probe | is_probe x r t p} =
  ghost_ (map_at x t.map r);
  let g = Iarray.Refined.get x.maps t.map in
  ghost_ (Vox_iarray.at_get x.maps t.map; Vox_iarray.at_outside g r);
  let line = Iarray.Refined.get g r in
  ghost_ (Vox_iarray.at_get g r);
  match t.ranges with
  | [] -> { line; blank = -1_000_000; lo = 1; hi = 0; more = [] }
  | { lo; hi } :: more -> let p = { line; blank = place x.fill t.map; lo; hi; more } in ghost_ (is_probe_def x r t p); p

let rec (bind_tests @ total) (x : {x : input | pixels_ok x}) (r : {r : int | 0 <= r && r < x.rows}) (most : int) (l : {l : test list | tests_ok (Iarray.length x.maps) most l}) :
    {p : probe list | are_probes x r l p} =
  ghost_ (tests_ok_def (Iarray.length x.maps) most l);
  match l with
  | [] -> ghost_ (are_probes_def x r l []); []
  | t :: later -> let a = bind_test x r t in let p = bind_tests x r (most - 1) later in ghost_ (are_probes_def x r l (a :: p)); a :: p

let (pay @ total) (w : {w : int | 1 <= w && w <= 10}) (a : {a : int | 0 <= a && a <= 100_000_000_000}) : {p : int | Bigint.of_int p = Bigint.mul (Bigint.of_int w) (Bigint.of_int a)} =
  if w = 1 then a else if w = 2 then 2 * a else if w = 3 then 3 * a else if w = 4 then 4 * a else if w = 5 then 5 * a
  else if w = 6 then 6 * a else if w = 7 then 7 * a else if w = 8 then 8 * a else if w = 9 then 9 * a else 10 * a

let rec (bind_terms @ total) (x : {x : input | pixels_ok x}) (r : {r : int | 0 <= r && r < x.rows}) (most : int) (l : {l : term list | terms_ok (Iarray.length x.maps) most l}) :
    {p : part list | are_parts x r l p} =
  ghost_ (terms_ok_def (Iarray.length x.maps) most l; ground_at x r);
  match l with
  | [] -> ghost_ (are_parts_def x r l []); []
  | t :: later ->
    ghost_ (selection_ok_def (Iarray.length x.maps) t.what);
    let a = { pay = pay t.weight (get x.ground r); word = t.what.word; probes = bind_tests x r 20 t.what.tests } in
    let p = bind_terms x r (most - 1) later in
    ghost_ (is_part_def x r t a; are_parts_def x r l (a :: p)); a :: p

(* {1 Steps 1 to 3} *)

let rec (in_more @ total) (v : int) (l : range list) : {b : bool | b = in_a_range v l} =
  ghost_ (in_a_range_def v l);
  match l with [] -> false | a :: later -> (a.lo <= v && v <= a.hi) || in_more v later

let[@inline] (try_probe @ total) (x : input @ ghost) (r : int @ ghost) (t : test @ ghost) (p : {p : probe | is_probe x r t p}) (c : {c : int | 0 <= c && c < x.cols}) :
    {s : status | s === test_status x t r c} =
  ghost_ (is_probe_def x r t p; test_status_def x t r c; known_class_def x t.map r c; in_a_range_def (known_class x t.map r c) t.ranges;
    (match Vox_iarray.at x.maps t.map with Some g -> cell_def g r c | None -> ()); item_def p.line c);
  let v = Iarray.Refined.get p.line c in
  let v = if v = -1_000_000 then p.blank else v in
  if v = -1_000_000 then Open else if p.lo <= v && v <= p.hi then Yes else match p.more with [] -> ghost_ (in_a_range_def v []); No | more -> if in_more v more then Yes else No

(* [opened] says that a test before these was open. *)
let rec (all_of @ total) (x : input @ ghost) (r : int @ ghost) (l : test list @ ghost) (p : {p : probe list | are_probes x r l p}) (c : {c : int | 0 <= c && c < x.cols}) (opened : bool) :
    {s : status | s === (if some_test x No l r c then No else if opened then Open else if every_test x Yes l r c then Yes else Open)} =
  ghost_ (are_probes_def x r l p; some_test_def x No l r c; every_test_def x Yes l r c);
  match p with
  | [] -> if opened then Open else Yes
  | a :: later ->
    let t = ghost_ (match l with t :: _ -> t | [] -> { map = 0; ranges = [] }) in
    let rest = ghost_ (match l with _ :: rest -> rest | [] -> []) in
    let s = try_probe x r t a c in
    ghost_ (same_def s No; same_def s Yes);
    match s with
    | No -> No
    | Yes -> all_of x r rest later c opened
    | Open -> all_of x r rest later c true

let rec (any_of @ total) (x : input @ ghost) (r : int @ ghost) (l : test list @ ghost) (p : {p : probe list | are_probes x r l p}) (c : {c : int | 0 <= c && c < x.cols}) (opened : bool) :
    {s : status | s === (if some_test x Yes l r c then Yes else if opened then Open else if every_test x No l r c then No else Open)} =
  ghost_ (are_probes_def x r l p; some_test_def x Yes l r c; every_test_def x No l r c);
  match p with
  | [] -> if opened then Open else No
  | a :: later ->
    let t = ghost_ (match l with t :: _ -> t | [] -> { map = 0; ranges = [] }) in
    let rest = ghost_ (match l with _ :: rest -> rest | [] -> []) in
    let s = try_probe x r t a c in
    ghost_ (same_def s No; same_def s Yes);
    match s with
    | Yes -> Yes
    | No -> any_of x r rest later c opened
    | Open -> any_of x r rest later c true

let rec (apart @ total) (x : input) (l : test list) (r : int) (c : int) : {u : unit | not (every_test x No l r c && some_test x Yes l r c)} =
  every_test_def x No l r c; some_test_def x Yes l r c;
  match l with [] -> () | t :: later -> same_def (test_status x t r c) No; same_def (test_status x t r c) Yes; apart x later r c

let[@inline] (try_probes @ total) (x : input @ ghost) (r : int @ ghost) (s : selection @ ghost) (word : {w : int | w = s.word}) (p : {p : probe list | are_probes x r s.tests p}) (c : {c : int | 0 <= c && c < x.cols}) :
    {o : status | o === status x s r c} =
  let l = ghost_ s.tests in
  ghost_ (status_def x s r c; apart x l r c);
  if word = 1 then all_of x r l p c false else any_of x r l p c false

(* {1 The terms of a figure} *)

type seen = #{ plus : int; unknown : bool }

(* [plus] and [unknown] are of the terms before these, and [goal] is what all of them add. *)
let rec (scan @ total) (x : {x : input | pixels_ok x} @ ghost) (r : {r : int | 0 <= r && r < x.rows} @ ghost) (maps : int @ ghost) (most : {m : int | 0 <= m && m <= 20} @ ghost)
    (l : {l : term list | terms_ok maps most l} @ ghost) (p : {p : part list | are_parts x r l p}) (c : {c : int | 0 <= c && c < x.cols})
    (goal : {g : Bigint.t | Bigint.( <= ) g 20_000_000_000_000Z} @ ghost) (plus : {n : int | 0 <= n && Bigint.add (Bigint.of_int n) (gain x l None r c) = goal}) (unknown : bool) :
    {s : seen | Bigint.of_int s.#plus = goal && 0 <= s.#plus && s.#unknown = (unknown || some_open x l r c)} =
  ghost_ (are_parts_def x r l p; gain_def x l None r c; some_open_def x l r c; terms_ok_def maps most l);
  match p with
  | [] -> #{ plus; unknown }
  | a :: later ->
    let t = ghost_ (match l with t :: _ -> t | [] -> { weight = 0; what = { word = 0; tests = [] } }) in
    let rest = ghost_ (match l with _ :: rest -> rest | [] -> []) in
    ghost_ (is_part_def x r t a; within_def t None; counts_def x (Taken t.what) r c; gain_range x maps (most - 1) rest None r c; ground_at x r);
    let what = ghost_ t.what in
    let s = try_probes x r what a.word a.probes c in
    ghost_ (same_def s Yes; same_def s Open);
    match s with
    | Yes -> scan x r maps (ghost_ (most - 1)) rest later c goal (plus + a.pay) unknown
    | No -> scan x r maps (ghost_ (most - 1)) rest later c goal plus unknown
    | Open -> scan x r maps (ghost_ (most - 1)) rest later c goal plus true

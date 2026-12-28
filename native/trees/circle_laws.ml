(* Trees among shrubs a second time, entry 209. The places in a circle are counted column after column from the west, and not row after row. *)
open Walk_spec
open Window_spec
open File_spec
open Answer_spec
open Read_laws
open Pixel_laws
open Patch_laws
open Patch_laws.Land
open Window_laws

module Circle = struct
  type plant = Shrub | Tree_or_not of bool | No_data
  (* What the land cover says of a place, by the arguments [gaps] and [outside]. *)
  let[@def] plant (b : bytes) (p : place) : plant =
    if on_grid b p then
      (match pixel b 0 p.r p.c with
       | 12 -> Shrub | 6 -> Tree_or_not true | 13 -> Tree_or_not true
       | 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 11 -> Tree_or_not false
       | _ -> if arg b 2 = 1 then No_data else Tree_or_not false)
    else if arg b 3 = 1 then No_data else Tree_or_not false

  type asks = Any | Shrubs | Gaps
  let[@def] answers (b : bytes) (a : asks) (p : place) = match a, plant b p with Any, _ -> true | Shrubs, Shrub -> true | Gaps, No_data -> true | _ -> false
  (* 1 for the place that is [j] columns and [i] rows from [p], when it is in the circle and answers. *)
  let[@def] point (b : bytes) (a : asks) (p : place) (i : int) (j : int) = let q = go p i j in if Ruler.in_circle b p q && answers b a q then 1 else 0
  (* The first [n] places of a column, from 1,000 rows north of [p] on, and the first [n] columns. *)
  let[@def] rec column (b : bytes) (a : asks) (p : place) (j : int) (n : int) : int = if 0 < n then point b a p (n - 1001) j + column b a p j (n - 1) else 0
  [@@decreases let n : int = n in if 0 < n then n else 0]
  let[@def] rec columns (b : bytes) (a : asks) (p : place) (n : int) : int = if 0 < n then column b a p (n - 1001) 2001 + columns b a p (n - 1) else 0
  [@@decreases let n : int = n in if 0 < n then n else 0]
  let[@def] number (b : bytes) (a : asks) (p : place) = columns b a p 2001

  type among = Yes | No | Perhaps
  (* Is the tree in place [p] among shrubs: more than a half of its circle are shrubs, whatever the gaps are, or not even with all of them. *)
  let[@def] among (b : bytes) (p : place) : among =
    match plant b p with
    | No_data -> Perhaps
    | Tree_or_not true ->
      let all = number b Any p in let shrubs = number b Shrubs p in let gaps = number b Gaps p in
      if all - shrubs < shrubs then Yes else if all - shrubs - gaps < shrubs + gaps then Perhaps else No
    | _ -> No
end
open Circle

type shrubland = {b : wide | entry b = 209}
let (parts_of @ total) (b : shrubland) (m : {m : made | made_from b m} @ ghost) : {i : inner | shrubs_right b i.ground && among_right { b; i } && i === m.inner} @ ghost = ghost_ (opened b m; made_right_def b m; m.inner)

(* {1 The definition and these words} *)

let (plant_is @ total) (b : shrubland) (g : {g : field | shrubs_right b g}) (p : place) :
    {u : unit | state g p.r p.c = (match plant b p with Shrub -> 1 | No_data -> 2 | Tree_or_not _ -> 0)
      && (not (on_grid b p) || Rule_spec.has_trees (pixel b 0 p.r p.c) = (match plant b p with Tree_or_not true -> true | _ -> false))} =
  shrubs_right_def b g; beyond_def b; Program.accepted b; maps_def 209; arguments_right_def b; yes_no_def (arg b 2); yes_no_def (arg b 3);
  plant_def b p; on_grid_def b p; state_def g p.r p.c;
  if on_grid b p then begin
    at_place b p; num_def b p; let i = num b p in allowed_is b 0 p.r p.c; Made.known_at (is_shrub b) g.t (pixels b) i; is_shrub_def b i (at g.t i); shrub_def b i;
    let v = pixel b 0 p.r p.c in Rule_spec.known_def v; Rule_spec.missing_def (Rule_spec.known v); Rule_spec.has_trees_def v end
  else ()

let[@def] kind (a : asks) : which = match a with Any -> All | Shrubs -> Is 1 | Gaps -> Is 2
let (point_is @ total) (b : shrubland) (g : {g : field | shrubs_right b g}) (a : asks) (p : {p : place | on_grid b p}) (i : Window_laws.step) (j : Window_laws.step) :
    {u : unit | one g (lens_at b Round p.r) p.r p.c (kind a) i j = point b a p i j} =
  let q = go p i j in circle_is b p i j; plant_is b g q; go_def p i j; point_def b a p i j; answers_def b a q; kind_def a; one_def g (lens_at b Round p.r) p.r p.c (kind a) i j; mark_def (kind a) (state g (p.r + i) (p.c + j))

(* Rows and columns may change places in a sum: the first [n] rows of the first [k] columns. *)
let[@def] rec wide_row (b : bytes) (a : asks) (p : place) (i : int) (k : int) : int = if 0 < k then point b a p i (k - 1001) + wide_row b a p i (k - 1) else 0
[@@decreases let k : int = k in if 0 < k then k else 0]
let[@def] rec block (b : bytes) (a : asks) (p : place) (n : int) (k : int) : int = if 0 < k then column b a p (k - 1001) n + block b a p n (k - 1) else 0
[@@decreases let k : int = k in if 0 < k then k else 0]
let rec (block_row @ total) (b : bytes) (a : asks) (p : place) (n : {n : int | 0 < n}) (k : int) : {u : unit | block b a p n k = wide_row b a p (n - 1001) k + block b a p (n - 1) k} =
  block_def b a p n k; block_def b a p (n - 1) k; wide_row_def b a p (n - 1001) k; if 0 < k then begin column_def b a p (k - 1001) n; block_row b a p n (k - 1) end else ()
[@@decreases let k : int = k in if 0 < k then k else 0]
let rec (block_none @ total) (b : bytes) (a : asks) (p : place) (k : int) : {u : unit | block b a p 0 k = 0} =
  block_def b a p 0 k; if 0 < k then begin column_def b a p (k - 1001) 0; block_none b a p (k - 1) end else ()
[@@decreases let k : int = k in if 0 < k then k else 0]
let rec (block_all @ total) (b : bytes) (a : asks) (p : place) (k : int) : {u : unit | block b a p 2001 k = columns b a p k} =
  block_def b a p 2001 k; columns_def b a p k; if 0 < k then block_all b a p (k - 1) else ()
[@@decreases let k : int = k in if 0 < k then k else 0]

let rec (across_is @ total) (b : shrubland) (g : {g : field | shrubs_right b g}) (a : asks) (p : {p : place | on_grid b p}) (i : Window_laws.step) (k : {k : int | 0 <= k && k <= 2001}) :
    {u : unit | across g (lens_at b Round p.r) p.r p.c (kind a) i k = wide_row b a p i k} =
  across_def g (lens_at b Round p.r) p.r p.c (kind a) i k; wide_row_def b a p i k; if 0 < k then begin point_is b g a p i (k - 1001); across_is b g a p i (k - 1) end else ()
[@@decreases let k : int = k in if 0 < k then k else 0]
let rec (down_is @ total) (b : shrubland) (g : {g : field | shrubs_right b g}) (a : asks) (p : {p : place | on_grid b p}) (n : {n : int | 0 <= n && n <= 2001}) :
    {u : unit | down g (lens_at b Round p.r) p.r p.c (kind a) n = block b a p n 2001} =
  down_def g (lens_at b Round p.r) p.r p.c (kind a) n; if 0 < n then begin across_is b g a p (n - 1001) 2001; block_row b a p n 2001; down_is b g a p (n - 1) end else block_none b a p 2001
[@@decreases let n : int = n in if 0 < n then n else 0]
let (number_is @ total) (b : shrubland) (g : {g : field | shrubs_right b g}) (a : asks) (p : {p : place | on_grid b p}) :
    {u : unit | count g (lens_at b Round p.r) p.r p.c (kind a) = number b a p && 0 <= number b a p && number b a p <= 4_004_001} =
  count_def g (lens_at b Round p.r) p.r p.c (kind a); number_def b a p; down_is b g a p 2001; block_all b a p 2001; down_from g (lens_at b Round p.r) p.r p.c (kind a) 2001 0 0

(* Nothing in the circle lies outside the columns and rows that are counted. *)
let (all_counted @ total) (b : shrubland) (p : {p : place | on_grid b p}) (i : Window_laws.step) (j : {j : Window_laws.step | Ruler.in_circle b p (go p i j)}) : {u : unit | -1000 <= i && i <= 1000 && -1000 <= j && j <= 1000} =
  on_grid_def b p; circle_is b p i j; wide_is b p.r; lens_at_def b Round p.r; seen_near (lens_at b Round p.r) i j

(* {1 Trees among shrubs} *)

let (among_is @ total) (b : shrubland) (i : {i : inner | shrubs_right b i.ground && among_right { b; i }}) (p : place) :
    {u : unit | state i.among p.r p.c = (match among b p with Yes -> 1 | No -> 0 | Perhaps -> 2)} =
  let k = { b; i } in let g = i.ground in let a = i.among in
  among_right_def k; shrubs_right_def b g; beyond_def b; state_def a p.r p.c; state_def g p.r p.c; plant_is b g p; on_grid_def b p; among_def b p; Program.accepted b; maps_def 209;
  if on_grid b p then begin
    at_place b p; num_def b p; pixel_is b 0 p.r p.c; let n = num b p in Made.known_at (is_among k) a.t (pixels b) n; is_among_def k n (at a.t n); among_at_def b g n;
    number_is b g Any p; number_is b g Shrubs p; number_is b g Gaps p; kind_def Any; kind_def Shrubs; kind_def Gaps;
    more_than_half_def (number b Any p) (number b Shrubs p) (number b Gaps p) end
  else plant_def b p

(* {1 The laws} *)

let (context_at_place @ total) (b : shrubland) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p}) :
    {u : unit | m.h = rows b && m.d = cols b && (let v = out m p.r p.c in
      match plant b p with
      | Shrub -> (let a = m.inner.among in let e = lens_at b Round p.r in v = some_of 2 (count a e p.r p.c (Is 1)) (count a e p.r p.c (Is 2)))
      | _ -> v = (match among b p with Yes -> 1 | No -> 0 | Perhaps -> -1_000_000))} = ghost_ (
  let i = parts_of b m in let k = { b; i } in let g = i.ground in let a = i.among in
  opened b m; made_right_def b m; out_rows_def b; out_cols_def b; out_pixels_def b; out_def m p.r p.c; num_def b p; at_place b p; shrubs_right_def b g; among_right_def k;
  Made.known_at (is_context k) m.out (pixels b) (num b p); is_context_def k (num b p) (at m.out (num b p)); context_at_def b g a (num b p);
  plant_is b g p; among_is b i p; on_grid_def b p; state_def g p.r p.c; state_def a p.r p.c)

(* A pixel without shrubs: 1 for a tree among shrubs, -1,000,000 when that is not known, and 0. *)
let (tree_told @ total) (b : shrubland) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p && not (plant b p === Shrub)}) :
    {u : unit | out m p.r p.c = (match among b p with Yes -> 1 | No -> 0 | Perhaps -> -1_000_000)} = ghost_ (context_at_place b m p)

let (one_is @ total) (b : shrubland) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p}) (i : Window_laws.step) (j : Window_laws.step) :
    {u : unit | let a = m.inner.among in let e = lens_at b Round p.r in let q = go p i j in let near = Ruler.in_circle b p q in
      one a e p.r p.c (Is 1) i j = (if near && among b q === Yes then 1 else 0) && one a e p.r p.c (Is 2) i j = (if near && among b q === Perhaps then 1 else 0)} = ghost_ (
  let k = parts_of b m in let a = k.among in let e = lens_at b Round p.r in let q = go p i j in
  circle_is b p i j; among_is b k q; go_def p i j; one_def a e p.r p.c (Is 1) i j; one_def a e p.r p.c (Is 2) i j; let v = state a (p.r + i) (p.c + j) in mark_def (Is 1) v; mark_def (Is 2) v)

(* A shrub with a tree among shrubs in its own circle has 2. With a place in it where that is not known it has 2 or no number. *)
type somewhere = {q : place | -2_000_000_000 <= q.r && q.r <= 2_000_000_000 && -2_000_000_000 <= q.c && q.c <= 2_000_000_000}
let (shrub_told @ total) (b : shrubland) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p && plant b p === Shrub}) (q : {q : somewhere | Ruler.in_circle b p q}) :
    {u : unit | let v = out m p.r p.c in (v = 0 || v = 2 || v = -1_000_000) && (match among b q with Yes -> v = 2 | Perhaps -> v <> 0 | No -> true)} = ghost_ (
  context_at_place b m p; let a = m.inner.among in let e = lens_at b Round p.r in let i = q.r - p.r in let j = q.c - p.c in
  some_of_def 2 (count a e p.r p.c (Is 1)) (count a e p.r p.c (Is 2));
  Program.accepted b; on_grid_def b p; go_def p i j; one_is b m p i j; all_counted b p i j;
  count_def a e p.r p.c (Is 1); count_def a e p.r p.c (Is 2); down_from a e p.r p.c (Is 1) 2001 i j; down_from a e p.r p.c (Is 2) 2001 i j)
(* And each number other than 0 has such a place. *)
let (shrub_why @ total) (b : shrubland) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p && plant b p === Shrub && out m p.r p.c <> 0}) :
    {q : somewhere | Ruler.in_circle b p q && (match among b q with Yes -> out m p.r p.c = 2 | Perhaps -> out m p.r p.c = -1_000_000 | No -> false)} @ ghost = ghost_ (
  context_at_place b m p; let a = m.inner.among in let e = lens_at b Round p.r in let n = count a e p.r p.c (Is 1) in some_of_def 2 n (count a e p.r p.c (Is 2));
  Program.accepted b; on_grid_def b p; count_def a e p.r p.c (Is 1); count_def a e p.r p.c (Is 2);
  let q = if 0 < n then down_some a e p.r p.c (Is 1) 2001 else down_some a e p.r p.c (Is 2) 2001 in one_is b m p (q.r - p.r) (q.c - p.c); go_def p (q.r - p.r) (q.c - p.c); q)

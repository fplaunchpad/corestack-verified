(* The ring a second time, entry 207. [p] and [q] are places, and the size of [p] is that of its patch, as in patch_laws.ml. *)
open Walk_spec
open Window_spec
open File_spec
open Answer_spec
open Read_laws
open Pixel_laws
open Patch_laws
open Patch_laws.Land
open Window_laws

type fringe = {b : on | entry b = 207}

let (ring_at_place @ total) (b : fringe) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p}) :
    {u : unit | let k = known_of b m in m.h = rows b && m.d = cols b && (let v = out m p.r p.c in v = ring_at b k.i.ground k.i.sizes (num b p)
      && (match size_in k p with
          | Large -> (let g = k.i.ground in let e = lens_at b Near p.r in v = some_of 1 (count g e p.r p.c (Is 1)) (count g e p.r p.c (Is 2)))
          | Small -> v = 0 | No_trees -> v = 0 | Not_known -> v = -1_000_000))} = ghost_ (
  let k = known_of b m in size_is k p; opened b m; made_right_def b m; out_rows_def b; out_cols_def b; out_pixels_def b; out_def m p.r p.c; num_def b p; at_place b p;
  Made.known_at (is_ring k) m.out (pixels b) (num b p); is_ring_def k (num b p) (at m.out (num b p)); ring_at_def b k.i.ground k.i.sizes (num b p); code_def (size_in k p);
  Rule_spec.missing_def (at k.i.sizes (num b p)); sizes_right_def k; patches_right_def b k.i; ground_right_def b k.i.ground)

(* One place that is counted. *)
let (one_is @ total) (b : fringe) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p}) (i : Window_laws.step) (j : Window_laws.step) :
    {u : unit | let g = (known_of b m).i.ground in let e = lens_at b Near p.r in let q = go p i j in let near = Ruler.in_ring b p q in
      one g e p.r p.c (Is 1) i j = (if near && what b q === Bare then 1 else 0) && one g e p.r p.c (Is 2) i j = (if near && what b q === Unknown then 1 else 0)} = ghost_ (
  let k = known_of b m in let g = k.i.ground in let e = lens_at b Near p.r in let q = go p i j in
  ring_is b p i j; what_is k q; go_def p i j; one_def g e p.r p.c (Is 1) i j; one_def g e p.r p.c (Is 2) i j; let v = state g (p.r + i) (p.c + j) in mark_def (Is 1) v; mark_def (Is 2) v)
let (counted @ total) (b : fringe) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p}) (q : {q : place | -2_000_000_000 <= q.r && q.r <= 2_000_000_000 && -2_000_000_000 <= q.c && q.c <= 2_000_000_000 && Ruler.in_ring b p q}) :
    {u : unit | let g = (known_of b m).i.ground in let e = lens_at b Near p.r in 
      0 <= count g e p.r p.c (Is 1) && 0 <= count g e p.r p.c (Is 2) && (not (what b q === Bare) || 0 < count g e p.r p.c (Is 1)) && (not (what b q === Unknown) || 0 < count g e p.r p.c (Is 2))} = ghost_ (
  let g = (known_of b m).i.ground in let e = lens_at b Near p.r in let i = q.r - p.r in let j = q.c - p.c in
  Program.accepted b; on_grid_def b p; go_def p i j; one_is b m p i j; ring_is b p i j; wide_is b p.r; lens_at_def b Near p.r; seen_near e i j;
  count_def g e p.r p.c (Is 1); count_def g e p.r p.c (Is 2); down_from g e p.r p.c (Is 1) 2001 i j; down_from g e p.r p.c (Is 2) 2001 i j)

(* {1 The laws} *)

(* What is not large has 0, or no number when it is not known or its size is not. *)
let (not_large_told @ total) (b : fringe) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p && not (size_in (known_of b m) p === Large)}) :
    {u : unit | out m p.r p.c = (match size_in (known_of b m) p with Not_known -> -1_000_000 | _ -> 0)} = ghost_ (ring_at_place b m p)

(* A place without trees that is near enough to a large patch puts the pixel into the ring. One that is not known does so, or it takes the
   number away. This holds for any place, also far beyond the grid. *)
type somewhere = {q : place | -2_000_000_000 <= q.r && q.r <= 2_000_000_000 && -2_000_000_000 <= q.c && q.c <= 2_000_000_000}
let (near_told @ total) (b : fringe) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p && size_in (known_of b m) p === Large}) (q : {q : somewhere | Ruler.in_ring b p q}) :
    {u : unit | let v = out m p.r p.c in (v = 0 || v = 1 || v = -1_000_000) && (match what b q with Bare -> v = 1 | Unknown -> v <> 0 | Tree -> true)} = ghost_ (
  ring_at_place b m p; counted b m p q; let g = (known_of b m).i.ground in let e = lens_at b Near p.r in some_of_def 1 (count g e p.r p.c (Is 1)) (count g e p.r p.c (Is 2)))
(* And each number has such a place: 1 one without trees, and -1,000,000 one that is not known. *)
let (ring_why @ total) (b : fringe) (m : {m : made | made_from b m}) (p : {p : place | on_grid b p && size_in (known_of b m) p === Large && out m p.r p.c <> 0}) :
    {q : somewhere | Ruler.in_ring b p q && (match what b q with Bare -> out m p.r p.c = 1 | Unknown -> out m p.r p.c = -1_000_000 | Tree -> false)} @ ghost = ghost_ (
  ring_at_place b m p; let g = (known_of b m).i.ground in let e = lens_at b Near p.r in let n = count g e p.r p.c (Is 1) in let u = count g e p.r p.c (Is 2) in some_of_def 1 n u;
  Program.accepted b; on_grid_def b p; count_def g e p.r p.c (Is 1); count_def g e p.r p.c (Is 2);
  let q = if 0 < n then down_some g e p.r p.c (Is 1) 2001 else down_some g e p.r p.c (Is 2) 2001 in one_is b m p (q.r - p.r) (q.c - p.c); go_def p (q.r - p.r) (q.c - p.c); q)

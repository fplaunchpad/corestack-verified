(* What the contract of [Grounded_change] says of a pixel, of an area and of a refusal. All of it follows from the contract
   alone. *)
open Outline_spec
open Shared_terrain
open Plane
open Plane_facts

open Grounded_change
module C = Change_source

(* The contract reads each part of the input, and nothing else. *)
let (input_is @ total) (i : input) (g : ground) :
    {u : unit | let s = with_ground i g in s.outline === i.outline && s.a === i.a && s.b === i.b && s.c === i.c && s.d === i.d
      && s.e === i.e && s.f === i.f && s.ground === g && bare i === with_ground i (nothing ())} = with_ground_def i g; bare_def i

let (outside @ total) (i : input) (t : Change_spec.theme)
    (w : {w : window | Outline_answer.window_right (C.grid (bare i)) (C.region (bare i)) w}) (r : int)
    (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | (C.code_at (bare i) t) { r; c } = 15} =
  let s = bare i in let p = { r; c } in
  beyond (C.grid s) (C.region s) w r c; C.code_at_def s t p;
  Change_spec.code_def t false (value_of s.a p) (value_of s.b p) (value_of s.c p) (value_of s.d p) (value_of s.e p)
    (value_of s.f p)

let (below_15 @ total) (i : input) (t : Change_spec.theme) (p : place) :
    {u : unit | let s = bare i in ((C.code_at s t) p = 15) = not (belongs (C.grid s) (C.region s) p.r p.c)
      && (C.code_at s t) p <= 15} =
  let s = bare i in let inside = belongs (C.grid s) (C.region s) p.r p.c in
  let a = value_of s.a p in let b = value_of s.b p in let c = value_of s.c p in
  let d = value_of s.d p in let e = value_of s.e p in let f = value_of s.f p in
  C.code_at_def s t p; Change_spec.code_def t inside a b c d e f;
  Change_spec.change_def t (Change_spec.usual (Change_spec.group t a) (Change_spec.group t b) (Change_spec.group t c))
    (Change_spec.usual (Change_spec.group t d) (Change_spec.group t e) (Change_spec.group t f))

(* For a watershed with figures and any window that holds it: each pixel of it has its area on the ellipsoid, and the area of
   each code of each theme is that of its pixels, row by row. *)
let (figures_are @ total) (i : input) (x : {x : C.figures | is_answer i (Figures x)})
    (w : {w : window | Outline_answer.window_right (C.grid (bare i)) (C.region (bare i)) w}) (t : Change_spec.theme) (g : int)
    (p : place) :
    {u : unit | let s = bare i in let at = C.code_at s t in let c = i.a.corner in
      (not (belongs (grid_of c) (C.region s) p.r p.c) || has_its_area c p.r)
      && Bigint.( = ) (Bigint.of_int (theme_area i t g)) (Sum.area at c g w.row w.height w.col w.width)
        && 0 <= theme_area i t g} =
  let s = bare i in let at = C.code_at s t in let first = C.code_at s 0 in let c = i.a.corner in
  is_answer_def i (Figures x); theme_area_def i t g; C.grid_def s; bare_def i; with_ground_def i (nothing ());
  Outline_answer.window_right_def (C.grid s) (C.region s) w;
  let (one @ total) (r : int) (k : {k : int | out w.row w.height w.col w.width r k}) : {u : unit | at { r; c = k } = 15} =
    outside i t w r k in
  let (zero @ total) (r : int) (k : {k : int | out w.row w.height w.col w.width r k}) : {u : unit | first { r; c = k } = 15} =
    outside i 0 w r k in
  area_counts at c g w one; pixel_has first c w zero p; below_15 i 0 p

(* No input has figures and is refused for its numbers, years, grids or bytes. *)
let (one_answer @ total) (i : input) (x : {x : C.figures | is_answer i (Figures x)})
    (r : {r : refusal | is_answer i (Refused r)}) :
    {u : unit | match r with Not (C.Outline _) -> true | No_area _ -> true | _ -> false} =
  let s = bare i in
  is_answer_def i (Figures x); is_answer_def i (Refused r); refusal_right_def i r; C.accepted_def s;
  match r with
  | Not q -> C.right_def s (C.Refused q)
  | No_area _ -> ()

(* What a refusal says is so. *)
let (reasons_hold @ total) (i : input) (r : {r : refusal | is_answer i (Refused r)}) :
    {u : unit | let s = bare i in match r with
      | Not C.Numbers -> not (C.numbers s) | Not C.Years -> not (C.periods s) | Not C.Grids -> not (C.one_grid s)
      | Not C.Bytes -> not (C.whole_files s) | Not (C.Outline o) -> Outline_answer.right (C.grid s) (C.region s) o
      | Not (C.Ground _) -> false
      | No_area (w, l) -> C.accepted s && is_bare i.a.corner w l && Outline_answer.right (grid_of i.a.corner) (C.region s)
        (Outline w)} =
  let s = bare i in
  is_answer_def i (Refused r); refusal_right_def i r; C.accepted_def s; C.numbers_def s; input_is i (nothing ());
  match r with Not q -> C.right_def s (C.Refused q) | No_area (w, l) -> bare_row i.a.corner (C.region s) w l

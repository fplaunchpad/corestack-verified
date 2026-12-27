(* What a contract on top of [Plane] says of a pixel, of an area and of a refusal, for any map of codes, and then for
   [Grounded_change]. All of it follows from the contract alone. *)
open Outline_spec
open Shared_terrain
open Plane

(* {1 Each pixel that is inside has an area} *)

let rec (along_least @ total) (at : (place -> int) @ total) (c : corner) (r : int) (from : int)
    (n : {n : int | 0 <= n && n <= 2_000_000_000_000}) :
    {u : unit | let x = no_area c in 0 <= along at x 15 r from n && along at x 15 r from n <= n} =
  let x = no_area c in along_def at x 15 r from n;
  if n = 0 then () else begin
    let p = { r; c = from + (n - 1) } in along_least at c r from (n - 1); weight_def at x 15 p; no_area_def c r
  end
[@@decreases let n : int = n in n]

let rec (along_each @ total) (at : (place -> int) @ total) (c : corner) (r : int) (from : int)
    (n : {n : int | 0 <= n && n <= 2_000_000_000_000 && (let x = no_area c in along at x 15 r from n = 0)})
    (k : {k : int | 0 <= k && k < n}) : {u : unit | at { r; c = from + k } >= 15 || (no_area c) r = 0} =
  let x = no_area c in let p = { r; c = from + (n - 1) } in
  along_def at x 15 r from n; along_least at c r from (n - 1); weight_def at x 15 p; meant_def 15 (at p); no_area_def c r;
  if k = n - 1 then () else along_each at c r from (n - 1) k
[@@decreases let n : int = n in n]

(* Up to [n] rows of 2 * 10^12 pixels are summed: for the total to stay a machine number it is enough that each row adds 0. *)
let rec (over_each @ total) (at : (place -> int) @ total) (c : corner) (row : int) (col : int)
    (width : {n : int | 0 <= n && n <= 40_000}) (n : {n : int | 0 <= n && n <= 40_000
      && (let x = no_area c in over at x 15 row n col width = 0)})
    (i : {i : int | 0 <= i && i < n}) (k : {k : int | 0 <= k && k < width}) :
    {u : unit | at { r = row + i; c = col + k } >= 15 || (no_area c) (row + i) = 0} =
  let x = no_area c in
  let rec (least @ total) (n : {n : int | 0 <= n && n <= 40_000}) :
      {u : unit | 0 <= over at x 15 row n col width && over at x 15 row n col width <= 40_000 * n} =
    over_def at x 15 row n col width;
    if n = 0 then () else begin least (n - 1); along_least at c (row + (n - 1)) col width end
  [@@decreases let n : int = n in n] in
  over_def at x 15 row n col width; least (n - 1); along_least at c (row + (n - 1)) col width;
  if i = n - 1 then along_each at c (row + i) col width k else over_each at c row col width (n - 1) i k
[@@decreases let n : int = n in n]

(* A window with all pixels that are inside: outside it the code is 15. *)
type frame_ = {w : window | -1_000_000_000_000 <= w.row && 0 <= w.height && w.height <= 40_000
  && w.row + w.height <= 1_000_000_000_000 && w.row <= 1_000_000_000_000 && -1_000_000_000_000 <= w.col
  && 0 <= w.width && w.width <= 40_000 && w.col <= 1_000_000_000_000 && w.col + w.width <= 1_000_000_000_000}

(* The area of the pixel is that which Lean speaks of: from 1 to 2 * 10^9 cm² of a row that passes no pole. *)
let[@def] has_its_area (c : corner) (r : int) =
  let f = frame_of c in
  Earth.has f r && Ground_answer.Row.fits f r && 1 <= (area_in c) r && (area_in c) r <= 2_000_000_000
  && Bigint.( = ) (Bigint.of_int ((area_in c) r)) (Ground_answer.Row.area f r)

let (pixel_has @ total) (at : (place -> int) @ total) (c : {c : corner | all_have at c}) (w : frame_)
    (outside : ((r : int) -> (c : {c : int | out w.row w.height w.col w.width r c}) -> {u : unit | at { r; c } = 15}) @ total)
    (p : place) : {u : unit | at p >= 15 || has_its_area c p.r} =
  let x = no_area c in
  let (none @ total) (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | meant 15 (at { r;
      c }) = false} =
    outside r c; meant_def 15 (at { r; c }) in
  all_have_def at c; window at x 15 w.row w.height w.col w.width none; out_def w.row w.height w.col w.width p.r p.c;
  has_its_area_def c p.r; no_area_def c p.r; area_in_def c p.r; Earth.cm2_is (frame_of c) p.r; Earth.has_def (frame_of c) p.r;
  if out w.row w.height w.col w.width p.r p.c then outside p.r p.c
  else over_each at c w.row w.col w.width w.height (p.r - w.row) (p.c - w.col)

(* {1 An area is a number of pixels times their area, row by row}  With nothing lost to the size of a machine number.
   lean/Sums.lean has the error of such a sum. *)

(* The number of pixels with code [g] among the [n] of row [r] from column [from] on. *)
let[@def] rec number (at : (place -> int) @ total) (g : int) (r : int) (from : int) (n : int) =
  if 0 < n then number at g r from (n - 1) + (if meant g (at { r; c = from + (n - 1) }) then 1 else 0) else 0
[@@decreases let n : int = n in if 0 < n then n else 0]

module Sum = struct
  open Bigint
  let[@def] rec area (at : (place -> int) @ total) (c : corner) (g : int) (row : int) (n : int) (col : int) (width : int) =
    if Stdlib.( < ) 0 n then
      let r = Stdlib.( + ) row (Stdlib.( - ) n 1) in
      area at c g row (Stdlib.( - ) n 1) col width + of_int (number at g r col width) * of_int ((area_in c) r)
    else 0Z
  [@@decreases let n : int = n in if Stdlib.( < ) 0 n then n else 0]

  let (more @ total) (k : Bigint.t) (a : Bigint.t) : {u : unit | (k + 1Z) * a = k * a + a && 0Z * a = 0Z} = ()
  let (most @ total) (k : {k : Bigint.t | 0Z <= k && k <= 40_000Z}) (a : {a : Bigint.t | 0Z <= a && a <= 2_000_000_000Z}) :
      {u : unit | 0Z <= k * a && k * a <= 80_000_000_000_000Z} =
    let split (k : Bigint.t) (a : Bigint.t) : {u : unit | (40_000Z - k) * a = 40_000Z * a - k * a} = () in
    split k a; Outline_laws.signs k a; Outline_laws.signs (40_000Z - k) a
end

type side = {n : int | 0 <= n && n <= 40_000}

let (area_bounds @ total) (c : corner) (r : int) : {u : unit | 0 <= (area_in c) r && (area_in c) r <= 2_000_000_000} =
  area_in_def c r; Earth.cm2_is (frame_of c) r

let rec (along_counts @ total) (at : (place -> int) @ total) (c : corner) (g : int) (r : int) (from : int) (n : side) :
    {u : unit | let x = area_in c in 0 <= number at g r from n && number at g r from n <= n
      && Bigint.( = ) (Bigint.of_int (along at x g r from n)) (Bigint.mul (Bigint.of_int (number at g r from n))
        (Bigint.of_int (x r)))} =
  let x = area_in c in let a = x r in
  along_def at x g r from n; number_def at g r from n; area_bounds c r;
  Sum.more (Bigint.of_int (number at g r from (n - 1))) (Bigint.of_int a);
  if n = 0 then () else begin
    along_counts at c g r from (n - 1); weight_def at x g { r; c = from + (n - 1) };
    Sum.most (Bigint.of_int (number at g r from (n - 1))) (Bigint.of_int a)
  end
[@@decreases let n : int = n in n]

let rec (over_counts @ total) (at : (place -> int) @ total) (c : corner) (g : int) (row : int) (n : side) (col : int)
    (width : side) :
    {u : unit | let x = area_in c in let v = over at x g row n col width in
      Bigint.( = ) (Bigint.of_int v) (Sum.area at c g row n col width) && 0 <= v
      && Bigint.( <= ) (Bigint.of_int v) (Bigint.mul 80_000_000_000_000Z (Bigint.of_int n))} =
  let x = area_in c in over_def at x g row n col width; Sum.area_def at c g row n col width;
  if n = 0 then () else begin
    let r = row + (n - 1) in
    over_counts at c g row (n - 1) col width; along_counts at c g r col width; area_bounds c r;
    Sum.most (Bigint.of_int (number at g r col width)) (Bigint.of_int (x r))
  end
[@@decreases let n : int = n in n]

let (area_counts @ total) (at : (place -> int) @ total) (c : corner) (g : int) (w : frame_)
    (outside : ((r : int) -> (c : {c : int | out w.row w.height w.col w.width r c}) -> {u : unit | at { r; c } = 15}) @ total) :
    {u : unit | let x = area_in c in
      Bigint.( = ) (Bigint.of_int (everywhere at x g)) (Sum.area at c g w.row w.height w.col w.width) && 0 <= everywhere at x g} =
  let x = area_in c in
  if g = 15 then begin
    let (none @ total) (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | meant g (at { r;
        c }) = false} =
      outside r c; meant_def g (at { r; c }) in
    window at x g w.row w.height w.col w.width none
  end else begin
    let (none @ total) (r : int) (c : {c : int | out w.row w.height w.col w.width r c}) : {u : unit | meant g (at { r;
        c }) = false} =
      outside r c; meant_def g (at { r; c }) in
    window at x g w.row w.height w.col w.width none
  end;
  over_counts at c g w.row w.height w.col w.width

(* {1 A row without an area} *)

(* The row that a refusal names is one of the outline, and has no area. *)
let[@def] is_bare (c : corner) (w : window) (l : Earth.lack) =
  let r = match l with Beyond r | Size r -> r in w.row <= r && r < w.row + w.height && not (Earth.has (frame_of c) r)

let (bare_row @ total) (c : corner) (o : region) (w : window) (l : {l : Earth.lack | lacks_area c o w l}) :
    {u : unit | is_bare c w l && Outline_answer.right (grid_of c) o (Outline w)} =
  let f = frame_of c in
  lacks_area_def c o w l; is_bare_def c w l; Earth.lacks_def f w.row w.height l;
  match l with Beyond r | Size r -> Earth.has_def f r

(* {1 Change} *)

module Change = struct
  open Grounded_change
  module C = Change_source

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
    is_answer_def i (Refused r); refusal_right_def i r;
    match r with Not q -> C.right_def s (C.Refused q) | No_area (w, l) -> bare_row i.a.corner (C.region s) w l
end

(* What a pixel sees, in other words, and how the sums of the definition come from single places. The distances are those between two places
   of the map, wherever they are. *)
open Walk_spec
open Window_spec
open File_spec
open Answer_spec
open Read_laws
open Patch_laws
open Patch_laws.Land

module Ruler = struct
  open Bigint
  let[@def] right_of (b : bytes) (p : place) (steps : int) : t = of_int steps * Says.row b p.r 0
  let[@def] below (b : bytes) (p : place) (steps : int) : t = of_int steps * Says.row b p.r 1
  let[@def] squares (x : t) (y : t) = x * x + y * y
  (* The number from [lo] to [hi] that is nearest to 0. *)
  let[@def] nearest (lo : t) (hi : t) = if 0Z < lo then lo else if hi < 0Z then hi else 0Z

  (* The centre of [q] is at most the fifth argument away from that of [p], in mm. *)
  let[@def] in_circle (b : bytes) (p : place) (q : place) =
    squares (right_of b p (Stdlib.( - ) q.c p.c)) (below b p (Stdlib.( - ) q.r p.r)) <= Says.first b 7 * Says.first b 7
  (* Some point of the pixel [q] is less than the fifth argument away from the centre of [p]. In half millimetres from that centre: its sides
     are at an odd number of half pixels. *)
  let[@def] in_ring (b : bytes) (p : place) (q : place) =
    let c = Stdlib.( * ) 2 (Stdlib.( - ) q.c p.c) in let r = Stdlib.( * ) 2 (Stdlib.( - ) q.r p.r) in
    squares (nearest (right_of b p (Stdlib.( - ) c 1)) (right_of b p (Stdlib.( + ) c 1))) (nearest (below b p (Stdlib.( - ) r 1)) (below b p (Stdlib.( + ) r 1)))
    < (2Z * Says.first b 7) * (2Z * Says.first b 7)

  (* The nearest number is in the range, and no other one of it is nearer. *)
  let (nearest_is @ total) (lo : t) (hi : {h : t | lo <= h}) (x : {x : t | lo <= x && x <= hi}) : {u : unit | let n = nearest lo hi in lo <= n && n <= hi && n * n <= x * x} =
    nearest_def lo hi; let n = ghost_ (nearest lo hi) in
    if 0Z < lo then (let _ : {u : unit | 0Z <= (x - n) * (x + n)} = () in ()) else if hi < 0Z then (let _ : {u : unit | 0Z <= (n - x) * (0Z - (x + n))} = () in ()) else ()
  let (product @ total) (a : t) (w : t) : {u : unit | (0Z - a) * w = 0Z - a * w} = ()
  let (same_square @ total) (a : t) : {u : unit | (0Z - a) * (0Z - a) = a * a} = ()
  let (order @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x < y}) : {u : unit | x * x < y * y} = let _ : {u : unit | 0Z < (y - x) * (y + x)} = () in ()
  let (twice @ total) (a : t) (w : t) : {u : unit | (2Z * a) * w = 2Z * (a * w)} = ()
end

type wide = {b : accepted | entry b = 207 || entry b = 209}
let (wide_is @ total) (b : wide) (r : {r : int | 0 <= r && r < rows b}) :
    {u : unit | Around.far_asked b && Bigint.of_int (arg b 5) = Says.first b 7 && Bigint.of_int (width b r) = Says.row b r 0 && Bigint.of_int (height b r) = Says.row b r 1
      && 1_000 <= width b r && width b r <= 1_000_000 && 1_000 <= height b r && height b r <= 1_000_000 && 1 <= arg b 5 && arg b 5 <= 1_000_000} =
  Program.accepted b; arguments_right_def b; heads b 7; on_ground_def (entry b); ground_is b r; Around.far_asked_def b

(* Steps to one side and to the other. *)
module Side = struct
  open Bigint
  let (round @ total) (j : int) (w : t) : {u : unit | Distance.square (Distance.steps j * w) = (of_int j * w) * (of_int j * w)} =
    Distance.steps_def j; Distance.square_def (Distance.steps j * w); if Stdlib.( < ) j 0 then begin Ruler.product (of_int j) w; Ruler.same_square (of_int j * w) end else ()
  let (edge @ total) (j : {j : int | Stdlib.( && ) (Stdlib.( <= ) (-4_000_000_000) j) (Stdlib.( <= ) j 4_000_000_000)}) (w : {w : int | Stdlib.( < ) 0 w}) :
      {u : unit | let n = Ruler.nearest (of_int (Stdlib.( - ) (Stdlib.( * ) 2 j) 1) * of_int w) (of_int (Stdlib.( + ) (Stdlib.( * ) 2 j) 1) * of_int w) in Distance.square (Distance.edge j w) = n * n} =
    let v = of_int w in let i = of_int j in
    let lo = (2Z * i - 1Z) * v in let hi = (2Z * i + 1Z) * v in
    Ruler.nearest_def lo hi; Distance.edge_def j w; Distance.steps_def j; Distance.square_def (Distance.edge j w);
    if Stdlib.( = ) j 0 then ()
    else if Stdlib.( < ) 0 j then begin let _ : {u : unit | 0Z < (2Z * i - 1Z) * v} = () in () end
    else begin
      let _ : {u : unit | 0Z < (0Z - (2Z * i + 1Z)) * v} = () in Ruler.product (2Z * i + 1Z) v; Ruler.same_square hi;
      let _ : {u : unit | 2Z * (0Z - i) - 1Z = 0Z - (2Z * i + 1Z)} = () in () end
end

type step = {i : int | -4_000_000_000 <= i && i <= 4_000_000_000}
(* The definition sees what these words say. *)
let (circle_is @ total) (b : wide) (p : {p : place | on_grid b p}) (i : step) (j : step) : {u : unit | Distance.seen (lens_at b Round p.r) i j = Ruler.in_circle b p (go p i j)} =
  on_grid_def b p; wide_is b p.r; lens_at_def b Round p.r; let e = lens_at b Round p.r in Distance.seen_def e i j; go_def p i j; Ruler.in_circle_def b p (go p i j); Program.accepted b;
  Ruler.right_of_def b p j; Ruler.below_def b p i; Ruler.squares_def (Ruler.right_of b p j) (Ruler.below b p i); Side.round j (Bigint.of_int e.w); Side.round i (Bigint.of_int e.h);
  Distance.square_def (Bigint.of_int e.far)
let (ring_is @ total) (b : wide) (p : {p : place | on_grid b p}) (i : step) (j : step) : {u : unit | Distance.seen (lens_at b Near p.r) i j = Ruler.in_ring b p (go p i j)} =
  on_grid_def b p; wide_is b p.r; lens_at_def b Near p.r; let e = lens_at b Near p.r in Distance.seen_def e i j; go_def p i j; Ruler.in_ring_def b p (go p i j); Program.accepted b;
  Ruler.right_of_def b p (2 * j - 1); Ruler.right_of_def b p (2 * j + 1); Ruler.below_def b p (2 * i - 1); Ruler.below_def b p (2 * i + 1);
  let x = Ruler.nearest (Ruler.right_of b p (2 * j - 1)) (Ruler.right_of b p (2 * j + 1)) in let y = Ruler.nearest (Ruler.below b p (2 * i - 1)) (Ruler.below b p (2 * i + 1)) in
  Ruler.squares_def x y; Side.edge j e.w; Side.edge i e.h; Distance.square_def (Bigint.mul 2Z (Bigint.of_int e.far))

(* {1 Nothing is seen beyond 1,000 rows or columns} *)

module Far = struct
  open Bigint
  let (one_way @ total) (i : {i : int | Stdlib.( || ) (Stdlib.( < ) i (-1000)) (Stdlib.( < ) 1000 i)}) (h : {h : int | Stdlib.( <= ) 1000 h}) (f : {f : int | Stdlib.( && ) (Stdlib.( <= ) 1 f) (Stdlib.( <= ) f 1_000_000)}) :
      {u : unit | Distance.square (of_int f) < Distance.square (Distance.steps i * of_int h) && Distance.square (2Z * of_int f) < Distance.square (Distance.edge i h)} =
    let k = Distance.steps i in let v = of_int h in Distance.steps_def i; Distance.edge_def i h;
    let _ : {u : unit | 0Z <= (k - 1001Z) * v} = () in let _ : {u : unit | (2Z * k - 1Z) * v = 2Z * (k * v) - v} = () in
    let _ : {u : unit | 0Z <= (2Z * k - 2002Z) * v} = () in
    Distance.square_def (of_int f); Distance.square_def (2Z * of_int f); Distance.square_def (k * v); Distance.square_def (Distance.edge i h);
    Ruler.order (of_int f) (k * v); Ruler.order (2Z * of_int f) ((2Z * k - 1Z) * v)
  let (positive @ total) (x : t) : {u : unit | 0Z <= Distance.square x} = Distance.square_def x
end
type usual = {e : lens | 1_000 <= e.w && 1_000 <= e.h && 1 <= e.far && e.far <= 1_000_000}
let (seen_near @ total) (e : usual) (i : int) (j : {j : int | Distance.seen e i j}) : {u : unit | -1000 <= i && i <= 1000 && -1000 <= j && j <= 1000} =
  Distance.seen_def e i j;
  (if i < -1000 || 1000 < i then Far.one_way i e.h e.far else ()); (if j < -1000 || 1000 < j then Far.one_way j e.w e.far else ());
  Far.positive (Bigint.mul (Distance.steps i) (Bigint.of_int e.h)); Far.positive (Bigint.mul (Distance.steps j) (Bigint.of_int e.w)); Far.positive (Distance.edge i e.h); Far.positive (Distance.edge j e.w)

(* {1 A sum and its places} *)

(* One place that is counted makes the sum positive. *)
let (one_small @ total) (g : field) (e : lens) (r : int) (c : int) (k : which) (i : int) (j : int) : {u : unit | 0 <= one g e r c k i j && one g e r c k i j <= 1} = one_def g e r c k i j; mark_def k (state g (r + i) (c + j))
let rec (across_from @ total) (g : field) (e : lens) (r : int) (c : int) (k : which) (i : int) (n : {n : int | 0 <= n && n <= 2001}) (j : int) :
    {u : unit | let s = across g e r c k i n in 0 <= s && s <= (if 0 < n then n else 0) && (j < -1000 || n - 1001 < j || one g e r c k i j <= s)} =
  across_def g e r c k i n; if 0 < n then begin across_from g e r c k i (n - 1) j; one_small g e r c k i (n - 1001); one_small g e r c k i j end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (down_from @ total) (g : field) (e : lens) (r : int) (c : int) (k : which) (n : {n : int | 0 <= n && n <= 2001}) (i : int) (j : int) :
    {u : unit | let s = down g e r c k n in 0 <= s && s <= (if 0 < n then 2001 * n else 0) && (j < -1000 || 1000 < j || i < -1000 || n - 1001 < i || one g e r c k i j <= s)} =
  down_def g e r c k n; if 0 < n then begin down_from g e r c k (n - 1) i j; across_from g e r c k (n - 1001) 2001 j; across_from g e r c k i 2001 j end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
(* And when the sum is positive there is such a place. *)
let rec (across_some @ total) (g : field) (e : lens) (r : int) (c : int) (k : which) (i : int) (n : {n : int | 0 <= n && n <= 2001 && 0 < across g e r c k i n}) : {j : int | one g e r c k i j = 1 && -1000 <= j && j <= 1000} =
  across_def g e r c k i n; if n <= 0 then 0 else begin one_small g e r c k i (n - 1001); if one g e r c k i (n - 1001) = 1 then n - 1001 else across_some g e r c k i (n - 1) end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (down_some @ total) (g : field) (e : lens) (r : int) (c : int) (k : which) (n : {n : int | 0 <= n && n <= 2001 && 0 < down g e r c k n}) :
    {q : place | let i = q.r - r in let j = q.c - c in one g e r c k i j = 1 && -1000 <= i && i <= 1000 && -1000 <= j && j <= 1000} =
  down_def g e r c k n; if n <= 0 then { r; c } else begin
    across_from g e r c k (n - 1001) 2001 0;
    if 0 < across g e r c k (n - 1001) 2001 then (let j = across_some g e r c k (n - 1001) 2001 in { r = r + (n - 1001); c = c + j }) else down_some g e r c k (n - 1) end
[@@decreases let n : int = n in if 0 < n then n else 0]

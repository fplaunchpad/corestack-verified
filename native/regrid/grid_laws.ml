(* What follows from the definitions of [Grid_spec]. *)
open Grid_spec

type grid_axis = {a : axis | good a}

(* Pixel numbers for which adding does not overflow. *)
type number = {i : int | -1_000_000_000_000_000 <= i && i <= 1_000_000_000_000_000}

module Exact = struct
  open Bigint
  let (positive @ total) (a : {a : Bigint.t | 0Z <= a}) (b : {b : Bigint.t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
  let (apart @ total) (a : Bigint.t) (b : Bigint.t) (c : Bigint.t) : {u : unit | (a - b) * c = a * c - b * c} = ()

  (* From one pixel to a later one is at least the pixels between them. *)
  let (later @ total) (a : {a : axis | 0Z < a.step}) (j : Bigint.t) (k : {k : Bigint.t | j <= k}) :
      {u : unit | j * a.step <= k * a.step} = positive (k - j) a.step; apart k j a.step

  let (next @ total) (a : axis) (j : number) : {u : unit | Twice.start a (Stdlib.( + ) j 1) = Twice.start a j + 2Z * a.step} =
    Twice.start_def a j; Twice.start_def a (Stdlib.( + ) j 1); apart (of_int j + 1Z) (of_int j) a.step

  let (middle @ total) (a : axis) (j : int) : {u : unit | Twice.centre a j = Twice.start a j + a.step} =
    Twice.start_def a j; Twice.centre_def a j; apart (2Z * of_int j + 1Z) (2Z * of_int j) a.step
end

let (ordered @ total) (a : grid_axis) (j : int) (k : {k : int | j <= k}) :
    {u : unit | Twice.start a j <= Twice.start a k && Twice.centre a j <= Twice.centre a k} =
  good_def a; Twice.start_def a j; Twice.start_def a k; Exact.middle a j; Exact.middle a k;
  Exact.later a (Bigint.of_int j) (Bigint.of_int k)

(* {1 There is one source pixel} *)

let (earlier @ total) (e : edge) (a : grid_axis) (j : int) (k : {k : int | j <= k}) (p : {p : place | reached e a k p}) :
    {u : unit | reached e a j p} = reached_def e a j p; reached_def e a k p; ordered a j k

let (unique @ total) (e : edge) (a : grid_axis) (p : place) (j : {j : number | inside e a j p})
    (k : {k : number | inside e a k p}) : {u : unit | j = k} =
  inside_def e a j p; inside_def e a k p;
  if j < k then earlier e a (j + 1) k p else if k < j then earlier e a (k + 1) j p else ()

(* A point in a pixel of the grid is not outside, so -1 and a pixel exclude each other. *)
let (not_both @ total) (e : edge) (a : {a : grid_axis | a.size <= 1_000_000_000_000_000}) (p : place)
    (j : {j : int | 0 <= j && j < a.size && inside e a j p}) : {u : unit | not (outside e a p)} =
  inside_def e a j p; outside_def e a p; earlier e a 0 j p;
  if reached e a a.size p then earlier e a (j + 1) a.size p else ()

(* {1 Where it is} *)

(* In half units: the centre of the source pixel is at most half a source pixel away. *)
let (within_half @ total) (e : edge) (s : grid_axis) (j : number) (p : {p : place | inside e s j p}) :
    {u : unit | Bigint.sub p (Twice.centre s j) <= s.step && Bigint.sub (Twice.centre s j) p <= s.step} =
  good_def s; inside_def e s j p; reached_def e s j p; reached_def e s (j + 1) p; Exact.next s j; Exact.middle s j

(* A grid on itself: each pixel is its own source. *)
let (itself @ total) (e : edge) (a : grid_axis) (i : number) : {u : unit | inside e a i (Twice.centre a i)} =
  good_def a; inside_def e a i (Twice.centre a i); reached_def e a i (Twice.centre a i);
  reached_def e a (i + 1) (Twice.centre a i); Exact.next a i; Exact.middle a i

(* A point on the line where pixel [j] begins. *)
let (on_the_line @ total) (e : edge) (a : grid_axis) (j : {j : number | -1_000_000_000_000_000 < j}) :
    {u : unit | match e with First -> inside e a j (Twice.start a j) | Last -> inside e a (j - 1) (Twice.start a j)} =
  let p = Twice.start a j in
  let b : {b : number | b = (match e with First -> j | Last -> j - 1)} =
    match e with First -> j | Last -> j - 1 in
  good_def a; Exact.next a b; inside_def e a b p; reached_def e a b p; reached_def e a (b + 1) p

(* {1 A grid that is given at the wrong place} *)

module Move = struct
  open Bigint
  let[@def] shifted (a : axis) (d : place) = { origin = a.origin + d; step = a.step; size = a.size }
  let (start_of @ total) (a : axis) (d : place) (j : int) :
      {u : unit | Twice.start (shifted a d) j = Twice.start a j + 2Z * d} =
    shifted_def a d; Twice.start_def a j; Twice.start_def (shifted a d) j
  let[@def] twice (d : place) = 2Z * d
end

(* The grid is said to begin [d] later than it does, or earlier when [d] is below 0, by less than a
   pixel. Of the points in pixel [j], those less than [d] from its beginning are then taken for
   pixel [j - 1], or those less than [- d] from its end for pixel [j + 1], and only the others for pixel [j].
   So the part [d / step] of each pixel is wrong. *)
let (moved @ total) (e : edge) (a : grid_axis) (d : {d : place | Bigint.neg a.step < d && d < a.step})
    (j : {j : number | -1_000_000_000_000_000 < j && j < 1_000_000_000_000_000}) (p : {p : place | inside e a j p}) :
    {u : unit | let b : axis = Move.shifted a d in
      if 0Z <= d then (if reached e b j p then inside e b j p else inside e b (j - 1) p)
      else (if reached e b (j + 1) p then inside e b (j + 1) p else inside e b j p)} =
  let b = Move.shifted a d in
  Move.shifted_def a d; good_def a;
  Move.start_of a d (j - 1); Move.start_of a d j; Move.start_of a d (j + 1); Move.start_of a d (j + 2);
  Exact.next a (j - 1); Exact.next a j; Exact.next a (j + 1);
  inside_def e a j p; inside_def e b j p; inside_def e b (j - 1) p; inside_def e b (j + 1) p;
  reached_def e a j p; reached_def e a (j + 1) p;
  reached_def e b (j - 1) p; reached_def e b j p; reached_def e b (j + 1) p; reached_def e b (j + 2) p

(* Every pixel has such a point, for any [d] but 0. *)
let (moved_somewhere @ total) (e : edge) (a : grid_axis) (d : {d : place | Bigint.neg a.step < d && d < a.step && d <> 0Z}) (j : number) :
    {p : place | inside e a j p && not (inside e (Move.shifted a d) j p)} =
  let b = Move.shifted a d in
  let from = Twice.start a j in let upto = Twice.start a (j + 1) in
  let p = if 0Z < d then (match e with First -> from | Last -> Bigint.add from 1Z)
    else (match e with First -> Bigint.sub upto 1Z | Last -> upto) in
  good_def a; Exact.next a j; Move.start_of a d j; Move.start_of a d (j + 1);
  inside_def e a j p; reached_def e a j p; reached_def e a (j + 1) p;
  inside_def e b j p; reached_def e b j p; reached_def e b (j + 1) p;
  p

(* {1 The unit does not matter} *)

module Unit = struct
  open Bigint
  let[@def] scaled (k : place) (a : axis) = { origin = k * a.origin; step = k * a.step; size = a.size }
  let (start_of @ total) (k : place) (a : axis) (j : int) :
      {u : unit | Twice.start (scaled k a) j = k * Twice.start a j
        && Twice.centre (scaled k a) j = k * Twice.centre a j} =
    scaled_def k a; Twice.start_def a j; Twice.start_def (scaled k a) j;
    Twice.centre_def a j; Twice.centre_def (scaled k a) j
  let (same_order @ total) (k : {k : place | 0Z < k}) (a : place) (b : place) :
      {u : unit | (if a <= b then k * a <= k * b else k * b < k * a) && (if a < b then k * a < k * b else k * b <= k * a)} =
    if a <= b then Exact.positive (b - a) k else begin Exact.positive (a - b - 1Z) k; Exact.apart a b k end;
    Exact.apart b a k;
    if a < b then begin Exact.positive (b - a - 1Z) k; Exact.apart b a k end else begin Exact.positive (a - b) k; Exact.apart a b k end
end

let (unit_free @ total) (e : edge) (k : {k : place | 0Z < k}) (s : axis) (t : axis) (i : int) (j : int) :
    {u : unit | under e (Unit.scaled k s) (Unit.scaled k t) i j = under e s t i j} =
  let (same @ total) (l : int) : {u : unit |
      reached e (Unit.scaled k s) l (Twice.centre (Unit.scaled k t) i) = reached e s l (Twice.centre t i)} =
    reached_def e s l (Twice.centre t i); reached_def e (Unit.scaled k s) l (Twice.centre (Unit.scaled k t) i);
    Unit.start_of k s l; Unit.start_of k t i; Unit.same_order k (Twice.start s l) (Twice.centre t i) in
  Unit.scaled_def k s;
  under_def e s t i j; under_def e (Unit.scaled k s) (Unit.scaled k t) i j;
  outside_def e s (Twice.centre t i); outside_def e (Unit.scaled k s) (Twice.centre (Unit.scaled k t) i);
  inside_def e s j (Twice.centre t i); inside_def e (Unit.scaled k s) j (Twice.centre (Unit.scaled k t) i);
  same 0; same s.size; same j; same (j + 1)

let (unit_free_cut @ total) (e : edge) (k : {k : place | 0Z < k}) (s : axis) (t : axis) (j : int) (n : int) :
    {u : unit | cut e (Unit.scaled k s) (Unit.scaled k t) j n = cut e s t j n} =
  let (same @ total) (i : int) : {u : unit |
      reached e (Unit.scaled k t) j (Twice.centre (Unit.scaled k s) i) = reached e t j (Twice.centre s i)} =
    reached_def e t j (Twice.centre s i); reached_def e (Unit.scaled k t) j (Twice.centre (Unit.scaled k s) i);
    Unit.start_of k t j; Unit.start_of k s i; Unit.same_order k (Twice.start t j) (Twice.centre s i) in
  Unit.scaled_def k s; cut_def e s t j n; cut_def e (Unit.scaled k s) (Unit.scaled k t) j n;
  same (n - 1); same n

(* {1 A window of a grid} *)

module Window = struct
  open Bigint
  (* The [size] pixels of [a] from pixel [first] on. *)
  let[@def] window (a : axis) (first : int) (size : int) =
    { origin = a.origin + of_int first * a.step; step = a.step; size }
  let (same_centre @ total) (a : axis) (first : number) (size : int) (i : number) :
      {u : unit | Twice.centre (window a first size) i = Twice.centre a (Stdlib.( + ) first i)} =
    window_def a first size; Twice.centre_def (window a first size) i; Twice.centre_def a (Stdlib.( + ) first i)
  let (same_start @ total) (a : axis) (first : number) (size : int) (j : number) :
      {u : unit | Twice.start (window a first size) j = Twice.start a (Stdlib.( + ) first j)} =
    window_def a first size; Twice.start_def (window a first size) j; Twice.start_def a (Stdlib.( + ) first j)
end

(* The window has the size that was asked for and the pixels of its grid, so it is a grid when that is. *)
let (window_is @ total) (a : axis) (first : int) (size : int) :
    {u : unit | (Window.window a first size).size = size && (Window.window a first size).step === a.step} =
  Window.window_def a first size

(* {1 A target pixel that is a part of a source pixel} *)

module Nested = struct
  open Bigint
  (* Pixel [i] of [t] is part [r] of [k] of pixel [j] of [s], when [k] pixels of [t] had exactly
     the width of one of [s] and pixel [first] of [t] began exactly where [s] begins. *)
  let[@def] part (k : int) (first : int) (i : int) (j : int) (r : int) =
    of_int i - of_int first = of_int k * of_int j + of_int r && 0Z <= of_int r && of_int r < of_int k

  (* How far this is from true: [off] is how much later pixel [first] of [t] begins, and [more] how
     much wider a pixel of [s] is than [k] of [t]. *)
  let[@def] off (s : axis) (t : axis) (first : int) = t.origin + of_int first * t.step - s.origin
  let[@def] more (s : axis) (t : axis) (k : int) = s.step - of_int k * t.step

  (* How much earlier than source pixel [j] its first part begins, in half units, with the other sign. *)
  let[@def] drift (s : axis) (t : axis) (k : int) (first : int) (j : int) =
    2Z * off s t first - 2Z * of_int j * more s t k

  let[@def] small (t : axis) (d : place) = d < t.step && - t.step < d

  (* The drift is less than half a target pixel where the grid of [s] begins and where it ends. *)
  let[@def] near (s : axis) (t : axis) (k : int) (first : int) =
    small t (drift s t k first 0) && small t (drift s t k first s.size)

  let (between @ total) (s : axis) (t : {t : axis | 0Z < t.step}) (k : int)
      (first : {f : int | near s t k f}) (j : {j : int | 0Z <= of_int j && of_int j <= of_int s.size}) :
      {u : unit | small t (drift s t k first j)} =
    let m = more s t k in
    near_def s t k first; drift_def s t k first j; drift_def s t k first 0; drift_def s t k first s.size;
    small_def t (drift s t k first 0); small_def t (drift s t k first s.size); small_def t (drift s t k first j);
    let a = of_int j in let n = of_int s.size in
    if 0Z <= m then begin Exact.positive a m; Exact.positive (n - a) m; Exact.apart n a m end
    else begin Exact.positive a (0Z - m); Exact.positive (n - a) (0Z - m); Exact.apart n a m; Exact.apart 0Z m a; Exact.apart 0Z m n; Exact.apart 0Z m (n - a) end

  let (places @ total) (s : axis) (t : axis) (k : int) (first : int) (i : int) (j : int)
      (r : {r : int | part k first i j r}) :
      {u : unit | Twice.centre t i = Twice.start s j + drift s t k first j + (2Z * of_int r + 1Z) * t.step} =
    part_def k first i j r; off_def s t first; more_def s t k; drift_def s t k first j;
    Twice.centre_def t i; Twice.start_def s j

  let (rest @ total) (t : {t : axis | 0Z < t.step}) (k : int) (r : {r : int | 0Z <= of_int r && of_int r < of_int k}) :
      {u : unit | t.step <= (2Z * of_int r + 1Z) * t.step
        && (2Z * of_int r + 1Z) * t.step + t.step <= 2Z * of_int k * t.step} =
    Exact.positive (of_int r) t.step; Exact.positive (of_int k - of_int r - 1Z) t.step

  let (width @ total) (s : axis) (t : axis) (k : int) (first : int) (j : number) :
      {u : unit | drift s t k first (Stdlib.( + ) j 1) = drift s t k first j - 2Z * s.step + 2Z * of_int k * t.step} =
    drift_def s t k first j; drift_def s t k first (Stdlib.( + ) j 1); more_def s t k;
    Exact.apart (of_int j + 1Z) (of_int j) (more s t k)
end

(* Nearly [k] target pixels to a source pixel, and nearly on its lines: then target pixel
   [first + k * j + r] has source pixel [j], for each [r] from 0 to [k - 1]. An exact multiple is the
   case without drift. *)
let (parts_of @ total) (e : edge) (s : {s : grid_axis | s.size <= 1_000_000_000_000_000}) (t : grid_axis) (k : int)
    (first : {f : int | Nested.near s t k f}) (i : int) (j : {j : int | 0 <= j && j < s.size})
    (r : {r : int | Nested.part k first i j r}) : {u : unit | under e s t i j} =
  let p = Twice.centre t i in
  good_def s; good_def t; Nested.part_def k first i j r;
  Nested.between s t k first j; Nested.between s t k first (j + 1);
  Nested.small_def t (Nested.drift s t k first j); Nested.small_def t (Nested.drift s t k first (j + 1));
  Nested.places s t k first i j r; Nested.rest t k r; Nested.width s t k first j; Exact.next s j;
  under_def e s t i j; inside_def e s j p; reached_def e s j p; reached_def e s (j + 1) p

module Multiple = struct
  open Bigint
  (* [k] pixels of [t] are just one of [s], and pixel [first] of [t] begins where [s] begins. *)
  let[@def] multiple (s : axis) (t : axis) (k : int) (first : int) =
    of_int k * t.step = s.step && t.origin + of_int first * t.step = s.origin
  let (exact @ total) (s : axis) (t : {t : axis | 0Z < t.step}) (k : int) (first : {f : int | multiple s t k f}) :
      {u : unit | Nested.near s t k first} =
    multiple_def s t k first; Nested.near_def s t k first; Nested.off_def s t first; Nested.more_def s t k;
    Nested.drift_def s t k first 0; Nested.drift_def s t k first s.size;
    Nested.small_def t (Nested.drift s t k first 0); Nested.small_def t (Nested.drift s t k first s.size)
end

(* {1 The other way} *)

(* The source pixels from the cut of [j] to that of [j + 1] are those with their centres in target
   pixel [j]. As both use the same cuts, no source pixel is in two target pixels, and none
   between the first cut and the last is left out. *)
let (between_cuts @ total) (e : edge) (s : grid_axis) (t : grid_axis) (j : number)
    (low : {k : int | cut e s t j k}) (high : {k : int | cut e s t (j + 1) k}) (k : {k : int | 0 <= k && k < s.size}) :
    {u : unit | (low <= k && k < high) = inside e t j (Twice.centre s k) && low <= high} =
  let p = Twice.centre s k in
  cut_def e s t j low; cut_def e s t (j + 1) high; inside_def e t j p;
  reached_def e t j p; reached_def e t (j + 1) p;
  if low <= k then begin ordered s low k; reached_def e t j (Twice.centre s low) end
  else begin ordered s k (low - 1); reached_def e t j (Twice.centre s (low - 1)) end;
  if high <= k then begin ordered s high k; reached_def e t (j + 1) (Twice.centre s high) end
  else begin ordered s k (high - 1); reached_def e t (j + 1) (Twice.centre s (high - 1)) end;
  if high < low then begin
    earlier e t j (j + 1) (Twice.centre s high);
    ordered s high (low - 1); reached_def e t j (Twice.centre s high); reached_def e t j (Twice.centre s (low - 1))
  end else ()

(* {1 Lists}  What a list says about each pixel. *)

let rec (placed_at @ total) (e : edge) (s : axis) (t : axis) (p : int iarray)
    (n : {n : int | 0 <= n && all_under e s t p n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | under e s t i (Values.item p i)} =
  all_under_def e s t p n;
  if i = n - 1 then () else placed_at e s t p (n - 1) i
[@@decreases let n : int = n in n]

let rec (cut_at @ total) (e : edge) (s : axis) (t : axis) (c : int iarray)
    (n : {n : int | 0 <= n && all_cut e s t c n}) (i : {i : int | 0 <= i && i < n}) :
    {u : unit | cut e s t i (Values.item c i)} =
  all_cut_def e s t c n;
  if i = n - 1 then () else cut_at e s t c (n - 1) i
[@@decreases let n : int = n in n]

(* And the other way: right at each place is right. *)
let rec (under_when @ total) (e : edge) (s : axis) (t : axis) (l : int iarray) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | under e s t i (Values.item l i)}) @ total) : {u : unit | all_under e s t l n} =
  all_under_def e s t l n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | under e s t i (Values.item l i)} = each i in
    under_when e s t l k fewer; each k
  end
[@@decreases let n : int = n in n]

let rec (cut_when @ total) (e : edge) (s : axis) (t : axis) (l : int iarray) (n : {n : int | 0 <= n})
    (each : ((i : {i : int | 0 <= i && i < n}) -> {u : unit | cut e s t i (Values.item l i)}) @ total) : {u : unit | all_cut e s t l n} =
  all_cut_def e s t l n;
  if n = 0 then () else begin
    let k : {k : int | k = n - 1 && 0 <= k} = n - 1 in
    let (fewer @ total) (i : {i : int | 0 <= i && i < k}) : {u : unit | cut e s t i (Values.item l i)} = each i in
    cut_when e s t l k fewer; each k
  end
[@@decreases let n : int = n in n]

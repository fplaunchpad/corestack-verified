(* A question about rings: places, circles, marks and codes. Both statements agree, and the second one allows one answer. *)
open Number_spec
open Ring_spec
open Asked_spec
open Plain
open Plain_rings
open Circle_laws
open Figure_laws

let[@def] counted (b : bytes) : bool = 11 <= count b && 0 <= pixels b && pixels b <= 10_000_000 && 1 <= number b 2 && number b 2 <= 255 && 1 <= asked_for b && asked_for b <= 256
let (counts_told @ total) (b : {b : bytes | 11 <= count b}) :
    {u : unit | (outside 0Z (whole b 1) 10_000_000Z || outside 1Z (whole b 2) 255Z || outside 1Z (whole b 3) 256Z) = not (counted b)
      && (not (counted b) || (many b = pixels b && last_ring b = number b 2 && wishes b = asked_for b && Bigint.equal (whole b 1) (Bigint.of_int (many b)) && Bigint.equal (whole b 3) (Bigint.of_int (wishes b))))} =
  counted_def b; pixels_def b; asked_for_def b; many_def b; last_ring_def b; wishes_def b; near_def 0; near_def 1; near_def 10_000_000; near_def 255; near_def 256; outside_told b 1 0 10_000_000; outside_told b 2 1 255; outside_told b 3 1 256
let[@def] shaped (b : bytes) : bool = counted b && Iarray.length b = 8 * (spots_start b + 4 * pixels b)
let (shaped_told @ total) (b : {b : bytes | shaped b}) :
    {u : unit | let n = pixels b in let p = spots_start b in let c = count b in counted b && 11 <= c && many b = n && last_ring b = number b 2 && wishes b = asked_for b && 0 <= n && n <= 10_000_000 && 12 <= p && p <= 267 && p = 11 + asked_for b
      && c - n = p + 3 * n && c - 2 * n = p + 2 * n && c - 3 * n = p + n && c - 4 * n = p && c = p + 4 * n && 1 <= last_ring b && last_ring b <= 255 && 1 <= asked_for b && asked_for b <= 256} =
  shaped_def b; counted_def b; spots_start_def b; count_def b; counts_told b
let (accepted_told @ total) (b : {b : bytes | Ring_code.accepted b}) :
    {u : unit | let p = spots_start b in let n = pixels b in shaped b && is_east (number b 4) && fits (number b 5) (-60_000_000_000) 60_000_000_000 false && fits (number b 7) 1 112_000_000 false && fits (number b 8) 1 112_000_000 false
      && fits (number b 9) 0 10_000_000 false && fits (number b 10) 1 10_000_000 false && all_fit b p n (-180_000_000_000) 180_000_000_000 false && all_fit b (p + n) n (-60_000_000_000) 60_000_000_000 false && all_fit b (p + 2 * n) n 0 255 true
      && all_fit b 11 (asked_for b) 0 255 false && fits (number b 6) (-100_000) 1_000_000 true && all_fit b (p + 3 * n) n (-100_000) 1_000_000 true} =
  Ring_code.accepted_def b; rings_refusal_def b; shaped_def b; counted_def b

(* {1 The numbers} *)

let (same_told @ total) (b : bytes) (k : {k : int | 0 <= k && k < count b}) (low : {low : int | near low}) (high : {high : int | near high && fits (number b k) low high false}) : {u : unit | Bigint.equal (whole b k) (big (number b k))} =
  fits_def (number b k) low high false; outside_told b k low high; big_def (number b k)
let (gap_told @ total) (b : bytes) (k : {k : int | 0 <= k && k < count b}) (low : {low : int | near low}) (high : {high : int | near high && fits (number b k) low high true}) :
    {u : unit | match big_there (number b k) with None -> is_gone (whole b k) | Some v -> not (is_gone (whole b k)) && Bigint.equal (whole b k) v} =
  fits_def (number b k) low high true; outside_told b k low high; big_there_def (number b k); Tally_code.missing_is ()
let (point_told @ total) (b : {b : bytes | Ring_code.accepted b}) :
    {u : unit | let c = point_of b in is_point c && Bigint.equal (whole b 4) c.px && Bigint.equal (whole b 5) c.py && Bigint.equal (whole b 7) c.kx && Bigint.equal (whole b 8) c.ky && Bigint.equal (whole b 9) c.inner && Bigint.equal (whole b 10) c.step && c.rings = last_ring b
      && (match c.h with None -> is_gone (whole b 6) | Some v -> not (is_gone (whole b 6)) && Bigint.equal (whole b 6) v) && c.wanted === run b 11 (wishes b)} =
  accepted_told b; shaped_told b; Ring_code.point_told b; point_of_def b; is_east_def (number b 4); near_def 0; near_def 1; near_def (-180_000_000_000); near_def 180_000_000_000; near_def (-60_000_000_000); near_def 60_000_000_000; near_def 112_000_000; near_def 10_000_000;
  near_def (-100_000); near_def 1_000_000; same_told b 4 (-180_000_000_000) 180_000_000_000; same_told b 5 (-60_000_000_000) 60_000_000_000; same_told b 7 1 112_000_000; same_told b 8 1 112_000_000; same_told b 9 0 10_000_000; same_told b 10 1 10_000_000; gap_told b 6 (-100_000) 1_000_000
let (spot_told @ total) (b : {b : bytes | Ring_code.accepted b}) (i : {i : int | 0 <= i && i < pixels b}) :
    {u : unit | let p = spot_at b i in Bigint.equal (x_at b i) p.x && Bigint.equal (y_at b i) p.y && (match p.height with None -> is_gone (height_at b i) | Some v -> not (is_gone (height_at b i)) && Bigint.equal (height_at b i) v)
      && (match p.class_ with None -> is_gone (class_at b i) | Some v -> not (is_gone (class_at b i)) && Bigint.equal (class_at b i) (Bigint.of_int v) && 0 <= v && v <= 255)} =
  accepted_told b; shaped_told b; spot_at_def b i; x_at_def b i; y_at_def b i; class_at_def b i; height_at_def b i; let p = spots_start b in let n = pixels b in
  near_def 0; near_def 255; near_def (-180_000_000_000); near_def 180_000_000_000; near_def (-60_000_000_000); near_def 60_000_000_000; near_def (-100_000); near_def 1_000_000;
  Layout_laws.fit_at b p n (-180_000_000_000) 180_000_000_000 false i; Layout_laws.fit_at b (p + n) n (-60_000_000_000) 60_000_000_000 false i; Layout_laws.fit_at b (p + 2 * n) n 0 255 true i; Layout_laws.fit_at b (p + 3 * n) n (-100_000) 1_000_000 true i;
  same_told b (p + i) (-180_000_000_000) 180_000_000_000; same_told b (p + n + i) (-60_000_000_000) 60_000_000_000; gap_told b (p + 3 * n + i) (-100_000) 1_000_000;
  let k = p + 2 * n + i in fits_def (number b k) 0 255 true; outside_told b k 0 255; there_def (number b k); Tally_code.missing_is ()

(* {1 The ring} *)

(* The same sums with their parts in another order. *)
let (side_told @ total) (a : Bigint.t) (b : Bigint.t) (k : Bigint.t) : {u : unit | Bigint.mul k (Bigint.sub a b) = Bigint.mul (Bigint.sub a b) k} = ()
let (circle_told @ total) (first : Bigint.t) (step : Bigint.t) (j : Bigint.t) : {u : unit | Bigint.mul 1_000_000_000Z (Bigint.add first (Bigint.mul step j)) = Bigint.mul (Bigint.add first (Bigint.mul j step)) 1_000_000_000Z} = ()
let (two_sides @ total) (r : Bigint.t) (e : Bigint.t) : {u : unit | Bigint.mul (Bigint.sub r e) (Bigint.add r e) = Bigint.sub (Bigint.mul r r) (Bigint.mul e e)} = ()
(* north^2 is more than (r - east) (r + east) exactly when the distance is beyond the circle. *)
let (east_told @ total) (b : {b : bytes | Ring_code.accepted b}) (i : {i : int | 0 <= i && i < pixels b}) :
    {u : unit | let c = point_of b in let p = spot_at b i in east b i = Bigint.mul (Bigint.sub p.x c.px) c.kx && north b i = Bigint.mul (Bigint.sub p.y c.py) c.ky} =
  point_told b; spot_told b i; let c = point_of b in let p = spot_at b i in east_def b i; north_def b i; side_told p.x c.px c.kx; side_told p.y c.py c.ky
let (radius_told @ total) (b : {b : bytes | Ring_code.accepted b}) (j : int) : {u : unit | let c = point_of b in radius b j = Bigint.mul (Bigint.add c.inner (Bigint.mul (Bigint.of_int j) c.step)) 1_000_000_000Z} =
  point_told b; let c = point_of b in radius_def b j; circle_told c.inner c.step (Bigint.of_int j)
let (beyond_told @ total) (b : {b : bytes | Ring_code.accepted b}) (i : {i : int | 0 <= i && i < pixels b}) (j : {j : int | 0 <= j}) : {u : unit | is_beyond b i j = Bigint.( < ) (circle (point_of b) j) (distance (point_of b) (spot_at b i))} =
  let c = point_of b in let p = spot_at b i in is_beyond_def b i j; circle_def c j; distance_def c p; east_told b i; radius_told b j; two_sides (radius b j) (east b i); square_def (radius b j); square_def (east b i); square_def (north b i)
(* The pixel is beyond the circles before circle [k], and not beyond [k]: [k] of the first [n] when [n] is more. *)
let rec (passed_told @ total) (b : {b : bytes | Ring_code.accepted b}) (i : {i : int | 0 <= i && i < pixels b}) (k : {k : int | 0 <= k && k <= 256 && (k = 0 || Bigint.( < ) (circle (point_of b) (k - 1)) (distance (point_of b) (spot_at b i)))})
    (n : {n : int | 0 <= n && n <= 256 && (n <= k || Bigint.( <= ) (distance (point_of b) (spot_at b i)) (circle (point_of b) k))}) : {u : unit | passed b i n = (if n <= k then n else k)} =
  passed_def b i n; if 0 < n then begin point_told b; let c = point_of b in beyond_told b i (n - 1); (if n <= k then circle_grows c (n - 1) (k - 1) else circle_grows c k (n - 1)); passed_told b i k (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (at_the_point @ total) (b : {b : bytes | Ring_code.accepted b}) (i : {i : int | 0 <= i && i < pixels b}) : {u : unit | is_the_point b i = Bigint.equal (distance (point_of b) (spot_at b i)) 0Z && Bigint.( <= ) 0Z (distance (point_of b) (spot_at b i))} =
  point_told b; spot_told b i; let c = point_of b in let p = spot_at b i in is_point_def c; is_the_point_def b i; distance_def c p; let dx = Bigint.sub p.x c.px in let dy = Bigint.sub p.y c.py in let e = Bigint.mul dx c.kx in let n = Bigint.mul dy c.ky in square_def e; square_def n;
  let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.mul e e) && Bigint.( <= ) 0Z (Bigint.mul n n) && Bigint.equal (Bigint.mul e e) 0Z = Bigint.equal e 0Z && Bigint.equal (Bigint.mul n n) 0Z = Bigint.equal n 0Z} = () in
  let _ : {u : unit | Bigint.equal e 0Z = Bigint.equal dx 0Z && Bigint.equal n 0Z = Bigint.equal dy 0Z} = () in ()
let (ring_told @ total) (b : {b : bytes | Ring_code.accepted b}) (i : {i : int | 0 <= i && i < pixels b}) : {u : unit | ring_number b i = ring_from (point_of b) (distance (point_of b) (spot_at b i)) 1} =
  accepted_told b; shaped_told b; point_told b; at_the_point b i; let c = point_of b in let d = distance c (spot_at b i) in let all = c.rings in ring_number_def b i; inner_told c; circle_grows c 0 all;
  if Bigint.( < ) (circle c all) d then begin passed_told b i (all + 1) (all + 1); no_ring c d 1 end
  else if Bigint.( <= ) d (circle c 0) then begin
    passed_told b i 0 (all + 1); if Bigint.equal c.inner 0Z && Bigint.equal d 0Z then begin in_ring_def c d 1; ring_is c d 1 1 end else no_ring c d 1 end
  else begin
    let k = Ring_code.halved c d 0 all in let rec (found @ total) (from : {j : int | 1 <= j && j <= 256 && k = ring_from c d j && k <> 0}) : {u : unit | in_ring c d k && 1 <= k && k <= all} =
      ring_from_def c d from; if from <= all && not (in_ring c d from) then found (from + 1) else () [@@decreases let from : int = from in 257 - from] in
    found 1; in_ring_def c d k; passed_told b i k (all + 1) end

(* {1 The code} *)

let rec (wish_told @ total) (b : {b : bytes | Ring_code.accepted b}) (c : {c : int | 0 <= c && c <= 255}) (e : {e : int | 0 <= e && e <= wishes b}) :
    {u : unit | Group_spec.among c (run b 11 (wishes b)) = (is_wish b (Bigint.of_int c) e || Group_spec.among c (run b (11 + e) (wishes b - e)))} =
  is_wish_def b (Bigint.of_int c) e;
  if 0 < e then begin accepted_told b; shaped_told b; let k = 11 + (e - 1) in let n = wishes b - (e - 1) in run_def b k n; Group_spec.among_def c (run b k n); Number_laws.number_is b k; wish_told b c (e - 1) end else ()
[@@decreases let e : int = e in if 0 < e then e else 0]
let (code_is @ total) (b : {b : bytes | Ring_code.accepted b}) (i : {i : int | 0 <= i && i < pixels b}) (f : Pixel_spec.field) : {u : unit | code_says b i f === (f === code (point_of b) (spot_at b i))} =
  accepted_told b; shaped_told b; point_told b; spot_told b i; ring_told b i; let c = point_of b in let p = spot_at b i in code_def c p; code_says_def b i f; class_mark_def b i; height_mark_def b i; is_nothing_def f; is_number_def f 0Z; is_number_def f (Bigint.of_int (ring_number b i));
  let x = class_mark b i in let y = height_mark b i in lesser_def x y; lesser_def (if ring_number b i = 0 then 0 else 2) (lesser x y);
  match p.class_ with None -> () | Some v -> let e = wishes b in wish_told b v e; run_def b (11 + e) 0; Group_spec.among_def v []
let rec (codes_told @ total) (b : {b : bytes | Ring_code.accepted b}) (i : {i : int | 0 <= i}) : {u : unit | codes_say b i (codes_from b i)} =
  accepted_told b; shaped_told b; codes_from_def b i; codes_say_def b i (codes_from b i); if i < pixels b then begin code_is b i (code (point_of b) (spot_at b i)); codes_told b (i + 1) end else ()
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]
let rec (one_codes @ total) (b : {b : bytes | Ring_code.accepted b}) (i : {i : int | 0 <= i}) (a : {a : Pixel_spec.field list | codes_say b i a}) : {u : unit | a === codes_from b i} =
  accepted_told b; shaped_told b; codes_from_def b i; codes_say_def b i a; if i < pixels b then (match a with [] -> () | f :: rest -> code_is b i f; one_codes b (i + 1) rest) else ()
[@@decreases let i : int = i in let n : int = pixels b in if 0 <= i && i < n then n - i else 0]

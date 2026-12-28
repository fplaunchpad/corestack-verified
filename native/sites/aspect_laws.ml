(* The two statements about the direction agree. *)
open Number_spec
open Pixel_spec
open Plain
open Number_laws
open Aspect_code
module B = Bigint
module D = Aspect_spec
module P = Aspect_plain

(* {1 The sector}  No whole numbers have the root of 2 as their quotient, so that a direction is never on the limit between two sectors. *)

let rec (no_root @ total) (p : {p : B.t | B.( <= ) 0Z p}) (q : {q : B.t | B.( < ) 0Z q}) : {u : unit | not (B.mul p p = B.mul 2Z (B.mul q q))} =
  if B.equal (B.mul p p) (B.mul 2Z (B.mul q q)) then begin
    let h = B.div p 2Z in let r = B.modulo p 2Z in
    let _ : {u : unit | p = B.add (B.mul 2Z h) r && (r = 0Z || r = 1Z) && B.( <= ) 0Z h} = () in
    if B.equal r 1Z then begin
      let e = B.sub (B.mul q q) (B.add (B.mul 2Z (B.mul h h)) (B.mul 2Z h)) in
      let _ : {u : unit | B.mul p p = B.add (B.mul 4Z (B.mul h h)) (B.add (B.mul 4Z h) 1Z)} = () in let _ : {u : unit | B.mul 2Z e = 1Z} = () in () end
    else begin
      let _ : {u : unit | B.mul p p = B.mul 4Z (B.mul h h)} = () in let _ : {u : unit | B.mul q q = B.mul 2Z (B.mul h h)} = () in
      let _ : {u : unit | B.( < ) 0Z h} = () in
      if B.( <= ) p q then Quarter_code.more p q p else (); if B.( <= ) p q then Quarter_code.more p q q else ();
      let _ : {u : unit | B.( < ) q p} = () in no_root q h end end
  else ()
[@@decreases if B.( < ) p 0Z then 0Z else p]
let (squares @ total) (a : {a : B.t | B.( <= ) 0Z a}) (b : {b : B.t | B.( <= ) a b}) : {u : unit | B.( <= ) (B.mul a a) (B.mul b b)} = Quarter_code.more a b a; Quarter_code.more a b b
(* Near an axis the way across is the shorter one. *)
let (axis_told @ total) (go : B.t) (off : {v : B.t | B.( <= ) 0Z v}) : {u : unit | P.near_middle go off = (B.( < ) 0Z go && B.( < ) off go && B.( < ) (D.square (B.add off go)) (B.mul 2Z (D.square go)))} =
  P.near_middle_def go off; D.square_def (B.add off go); D.square_def go;
  if B.( < ) 0Z go && B.( <= ) go off then begin squares (B.mul 2Z go) (B.add go off); let _ : {u : unit | B.mul (B.mul 2Z go) (B.mul 2Z go) = B.mul 4Z (B.mul go go) && B.( <= ) 0Z (B.mul go go)} = () in () end else ()
(* Near a diagonal both ways go forward, and neither axis is near. *)
let (corner_told @ total) (p : B.t) (q : B.t) : {u : unit | let off = B.sub p q in let m = if B.( < ) p q then q else p in
      P.near_middle (B.add p q) (if B.( < ) off 0Z then B.neg off else off) = (B.( < ) 0Z p && B.( < ) 0Z q && not (B.( < ) (D.square (B.add p q)) (B.mul 2Z (D.square m))))} =
  let off = B.sub p q in let o = if B.( < ) off 0Z then B.neg off else off in let m = if B.( < ) p q then q else p in let go = B.add p q in
  P.near_middle_def go o; D.square_def go; D.square_def m;
  let _ : {u : unit | B.add go o = B.mul 2Z m} = () in let _ : {u : unit | B.mul (B.mul 2Z m) (B.mul 2Z m) = B.mul 4Z (B.mul m m)} = () in
  if B.( < ) 0Z p && B.( < ) 0Z q then no_root go m
  else if B.( < ) 0Z go then begin squares go m; let _ : {u : unit | B.( <= ) 0Z (B.mul go go) && B.( <= ) (B.mul go go) (B.mul m m)} = () in () end else ()
(* What the definition says of a sector near an axis or a diagonal. *)
let[@def] off_axes (p : B.t) (q : B.t) : bool = let m = if B.( < ) p q then q else p in B.( < ) 0Z p && B.( < ) 0Z q && not (B.( < ) (D.square (B.add p q)) (B.mul 2Z (D.square m)))
type odd = {k : int | k = 1 || k = 3 || k = 5 || k = 7}
let[@def] forward_x (k : int) (x : B.t) : B.t = if k = 1 || k = 3 then x else B.neg x
let[@def] forward_y (k : int) (y : B.t) : B.t = if k = 1 || k = 7 then y else B.neg y
let (sizes_told @ total) (k : odd) (x : B.t) (y : B.t) : {u : unit | let p = forward_x k x in let q = forward_y k y in not (B.( < ) 0Z p && B.( < ) 0Z q) || (D.size x = p && D.size y = q)} =
  forward_x_def k x; forward_y_def k y; D.size_def x; D.size_def y
(* Whether an axis is near does not depend on the signs. *)
let[@def] by_axis (a : B.t) (b : B.t) : bool = let s = D.square (B.add a b) in (B.( < ) a b && B.( < ) s (B.mul 2Z (D.square b))) || (B.( < ) b a && B.( < ) s (B.mul 2Z (D.square a)))
let (even_told @ total) (x : B.t) (y : B.t) : {u : unit | let s = D.sector x y in if by_axis (D.size x) (D.size y) then s = 0 || s = 2 || s = 4 || s = 6
    else s = (if B.( < ) 0Z x then (if B.( < ) 0Z y then 1 else 3) else if B.( < ) y 0Z then 5 else 7)} = D.sector_def x y; by_axis_def (D.size x) (D.size y)
let (axis_or_not @ total) (p : {p : B.t | B.( < ) 0Z p}) (q : {q : B.t | B.( < ) 0Z q}) : {u : unit | off_axes p q = not (by_axis p q)} =
  off_axes_def p q; by_axis_def p q; if B.equal p q then begin D.square_def (B.add p q); D.square_def p; let _ : {u : unit | B.mul (B.add p p) (B.add p p) = B.mul 4Z (B.mul p p) && B.( < ) 0Z (B.mul p p)} = () in () end else ()
(* With no way along one axis the other one is near. *)
let (one_side @ total) (x : B.t) (y : {y : B.t | (x = 0Z || y = 0Z) && not (x = 0Z && y = 0Z)}) : {u : unit | by_axis (D.size x) (D.size y)} =
  let a = D.size x in let b = D.size y in D.size_def x; D.size_def y; by_axis_def a b; let m = B.add a b in D.square_def m; Quarter_code.more 1Z m m
let (diagonal_told @ total) (k : odd) (x : B.t) (y : {y : B.t | not (x = 0Z && y = 0Z)}) : {u : unit | (k = D.sector x y) = off_axes (forward_x k x) (forward_y k y)} =
  let p = forward_x k x in let q = forward_y k y in sizes_told k x y; even_told x y; forward_x_def k x; forward_y_def k y;
  if B.( < ) 0Z p && B.( < ) 0Z q then axis_or_not p q else begin off_axes_def p q; if B.equal x 0Z || B.equal y 0Z then one_side x y else () end
let (corner_way @ total) (k : odd) (x : B.t) (y : B.t) : {u : unit | P.in_sector k x y = off_axes (forward_x k x) (forward_y k y)} =
  let p = forward_x k x in let q = forward_y k y in forward_x_def k x; forward_y_def k y;
  P.in_sector_def k x y; P.east_of_def k; P.north_of_def k; off_axes_def p q; corner_told p q;
  let go = B.add (B.mul (P.east_of k) x) (B.mul (P.north_of k) y) in let off = B.sub (B.mul (P.north_of k) x) (B.mul (P.east_of k) y) in let d = B.sub p q in
  let _ : {u : unit | go = B.add p q && (off = d || off = B.neg d)} = () in ()
let (axis_way @ total) (k : {k : int | k = 0 || k = 2 || k = 4 || k = 6}) (x : B.t) (y : {y : B.t | not (x = 0Z && y = 0Z)}) : {u : unit | P.in_sector k x y = (k = D.sector x y)} =
  P.in_sector_def k x y; P.east_of_def k; P.north_of_def k; D.sector_def x y; let a = D.size x in let b = D.size y in D.size_def x; D.size_def y; let _ : {u : unit | B.add a b = B.add b a} = () in
  if k = 0 then axis_told y a else if k = 4 then axis_told (B.neg y) a else if k = 2 then axis_told x b else axis_told (B.neg x) b
let (sector_told @ total) (k : int) (x : B.t) (y : {y : B.t | not (x = 0Z && y = 0Z)}) : {u : unit | P.in_sector k x y = (k = D.sector x y)} =
  if k = 0 || k = 2 || k = 4 || k = 6 then axis_way k x y else if k = 1 || k = 3 || k = 5 || k = 7 then begin diagonal_told k x y; corner_way k x y end else begin P.in_sector_def k x y; D.sector_def x y end

(* {1 The map} *)

let (sides_told @ total) (b : accepted) : {u : unit | P.high b = B.of_int (D.rows b) && P.wide b = B.of_int (D.cols b) && as_int (P.high b) = D.rows b} = accepted b; P.high_def b; P.wide_def b; D.rows_def b; D.cols_def b; number_is b 1; number_is b 2
let (place_told @ total) (b : accepted) (r : {r : int | 0 <= r && r < D.rows b}) (c : {c : int | 0 <= c && c < D.cols b}) :
    {u : unit | let k = 7 + 2 * D.rows b + D.spot (D.cols b) r c in P.level b r c = whole b k && D.there b r c = number b k && 0 <= k && k < count b} =
  accepted b; sides_told b; let h = D.rows b in let w = D.cols b in D.pixels_def b; D.there_def b r c; let p = D.spot w r c in spot_before w r c h; spot_is w r c; spot_is w h 0; D.height_def b p; P.level_def b r c;
  let q = B.add (B.sub (B.of_int (count b)) (B.mul (B.sub (P.high b) (B.of_int r)) (P.wide b))) (B.of_int c) in let k = 7 + 2 * h + p in
  let _ : {u : unit | q = B.of_int k} = () in as_int_def q
let (level_told @ total) (b : accepted) (r : {r : int | 0 <= r && r < D.rows b}) (c : {c : int | 0 <= c && c < D.cols b}) : {u : unit | P.level b r c = B.of_int (D.there b r c) && P.stands b r c = (D.there b r c <> missing)} =
  place_told b r c; sides_told b; height_there b r c; let k = 7 + 2 * D.rows b + D.spot (D.cols b) r c in number_is b k; let v = D.there b r c in let _ : {u : unit | P.level b r c = B.of_int v} = () in P.stands_def b r c; no_value_def ()
let (beside_map @ total) (b : accepted) (r : int) (c : {c : int | not (0 <= r && r < D.rows b && 0 <= c && c < D.cols b)}) : {u : unit | not (P.stands b r c) && D.there b r c = missing} = sides_told b; P.stands_def b r c; D.there_def b r c
let (stands_told @ total) (b : accepted) (r : int) (c : int) : {u : unit | P.stands b r c = (D.there b r c <> missing) && (D.there b r c = missing || P.level b r c = B.of_int (D.there b r c))} =
  if 0 <= r && r < D.rows b && 0 <= c && c < D.cols b then level_told b r c else beside_map b r c

(* {1 The two ways down} *)

let (row_told @ total) (b : accepted) (r : {r : int | 0 <= r && r < D.rows b}) (c : {c : int | 0 <= c && c < D.cols b && D.there b r c <> missing}) :
    {u : unit | let v = D.to_east b r c in P.fall_east b r c = B.of_int v.drop && P.way_east b r c = B.of_int v.over && (P.east b r c = P.west b r c) = (v.over = 0)} =
  accepted b; D.to_east_def b r c; D.downhill_def (D.there b r (c - 1)) (D.there b r c) (D.there b r (c + 1)) (D.east b r); stands_told b r (c - 1); stands_told b r c; stands_told b r (c + 1);
  height_there b r (c - 1); height_there b r c; height_there b r (c + 1);
  P.west_def b r c; P.east_def b r c; P.fall_east_def b r c; P.way_east_def b r c; D.east_def b r; each_side b 7 (2 * D.rows b) r; number_is b (7 + r)
let (column_told @ total) (b : accepted) (r : {r : int | 0 <= r && r < D.rows b}) (c : {c : int | 0 <= c && c < D.cols b && D.there b r c <> missing}) :
    {u : unit | let v = D.to_north b r c in P.fall_north b r c = B.of_int v.drop && P.way_north b r c = B.of_int v.over && (P.south b r c = P.north b r c) = (v.over = 0)} =
  accepted b; D.to_north_def b r c; D.downhill_def (D.there b (r + 1) c) (D.there b r c) (D.there b (r - 1) c) (D.south b r); stands_told b (r - 1) c; stands_told b r c; stands_told b (r + 1) c;
  height_there b (r - 1) c; height_there b r c; height_there b (r + 1) c; sides_told b;
  P.north_def b r c; P.south_def b r c; P.fall_north_def b r c; P.way_north_def b r c; D.south_def b r; each_side b 7 (2 * D.rows b) (D.rows b + r); number_is b (7 + D.rows b + r)

(* {1 A pixel} *)

let[@def] on_it (b : bytes) (r : int) (c : int) : bool = 0 <= r && r < D.rows b && 0 <= c && c < D.cols b
(* What both statements ask of a pixel first. *)
let (kind_told @ total) (b : accepted) (r : int) (c : {c : int | on_it b r c}) :
    {u : unit | let v = D.to_east b r c in let w = D.to_north b r c in P.no_way b r c = (D.there b r c = missing || v.over = 0 || w.over = 0)
      && (P.no_way b r c || (P.level_ground b r c = (v.drop = 0 && w.drop = 0) && P.to_east b r c = D.beside v w && P.to_north b r c = D.beside w v && (P.level_ground b r c || not (D.beside v w = 0Z && D.beside w v = 0Z))))} =
  on_it_def b r c; level_told b r c; P.no_way_def b r c;
  if D.there b r c = missing then () else begin
    row_told b r c; column_told b r c; P.level_ground_def b r c; P.to_east_def b r c; P.to_north_def b r c; let v = D.to_east b r c in let w = D.to_north b r c in D.beside_def v w; D.beside_def w v;
    east_fits b r c; if v.over <> 0 && w.over <> 0 && not (v.drop = 0 && w.drop = 0) then not_flat v w else () end
let (bytes_told @ total) (a : {a : int | 0 <= a && a < 360_000}) : {u : unit | let x = D.low_byte a 0 in let y = D.low_byte a 1 in let z = D.low_byte a 2 in P.is_byte x && P.is_byte y && P.is_byte z && P.is_byte 0 && P.four_bytes x y z 0 = B.of_int a} =
  let x = D.low_byte a 0 in let y = D.low_byte a 1 in let z = D.low_byte a 2 in D.low_byte_def a 0; D.low_byte_def a 1; D.low_byte_def a 2; P.is_byte_def x; P.is_byte_def y; P.is_byte_def z; P.is_byte_def 0; P.four_bytes_def x y z 0
let (aspect_range @ total) (a : int) (x : B.t) (y : {y : B.t | Bounds_spec.aspect_is (B.of_int a) x y}) : {u : unit | 0 <= a && a < 360_000} =
  let a = B.of_int a in Bounds_spec.(aspect_is_def a x y; from_north_def a x y; from_east_def a x y; from_south_def a x y; from_west_def a x y; full_turn_def a x y;
    quarter_is_def a x y; quarter_is_def (B.sub a 90_000Z) (B.sub 0Z y) x; quarter_is_def (B.sub a 180_000Z) (B.sub 0Z x) (B.sub 0Z y); quarter_is_def (B.sub a 270_000Z) y (B.sub 0Z x))
let[@def] six_say (b : bytes) (r : int) (c : int) (o : int list) (later : int list) : bool @ ghost = ghost_ (
  match o with k :: e :: a0 :: a1 :: a2 :: a3 :: l -> l === later && P.pixel_says b r c k e a0 a1 a2 a3 | _ -> false)
let (pixel_told @ total) (b : accepted) (r : int) (c : {c : int | on_it b r c}) (f : {f : D.facing | D.faces_so b r c f}) (later : int list) :
    {u : unit | six_say b r c (D.six f later) later} =
  let o = D.six f later in D.six_def f later; six_say_def b r c o later; D.faces_so_def b r c f; kind_told b r c;
  match f with
  | D.Unknown -> P.pixel_says_def b r c 9 2 255 255 255 255
  | D.Flat -> P.pixel_says_def b r c 8 2 255 255 255 255
  | D.Way (s, a, sure) -> let e = if sure then 1 else 0 in P.pixel_says_def b r c s e (D.low_byte a 0) (D.low_byte a 1) (D.low_byte a 2) 0; aspect_range a (P.to_east b r c) (P.to_north b r c); bytes_told a; sector_told s (P.to_east b r c) (P.to_north b r c)

(* {1 The refusals} *)

let rec (sides_checked @ total) (b : bytes) (at : {a : int | 0 <= a && a <= 100_000}) (n : {n : int | n <= 100_000 && (n <= 0 || at + n <= count b)}) : {u : unit | P.some_beyond b at 1_000Z 1_000_000Z false n = not (D.sides_right b at n)} =
  P.some_beyond_def b at 1_000Z 1_000_000Z false n; D.sides_right_def b at n; if 0 < n then begin number_is b (at + n - 1); sides_checked b at (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (one_height @ total) (b : bytes) (k : {k : int | 0 <= k && k < count b}) : {u : unit | let v = whole b k in (not (within (-100_000Z) v 1_000_000Z) && not (B.equal v (no_value ()))) = not (D.height_right (number b k))} =
  number_is b k; no_value_def (); D.height_right_def (number b k); let _ : {u : unit | missing = -1_000_000_000_000_000_000} = () in ()
let rec (heights_checked @ total) (b : bytes) (h : {h : int | h = D.rows b && 1 <= h && h <= 40_000}) (n : {n : int | n <= 2_000_000_000 && (n <= 0 || 7 + 2 * h + n <= count b)}) :
    {u : unit | P.some_beyond b (7 + 2 * h) (-100_000Z) 1_000_000Z true n = not (D.heights_right b n)} =
  let at = 7 + 2 * h in P.some_beyond_def b at (-100_000Z) 1_000_000Z true n; D.heights_right_def b n;
  if 0 < n then begin D.height_def b (n - 1); one_height b (at + n - 1); heights_checked b h (n - 1) end else ()
[@@decreases let n : int = n in if 0 < n then n else 0]
let (reason_told @ total) (b : bytes) : {u : unit | P.map_reason b = B.of_int (D.refusal b)} =
  P.map_reason_def b; D.refusal_def b; count_def b; P.high_def b; P.wide_def b; D.rows_def b; D.cols_def b;
  if 7 <= count b then begin
    number_is b 1; number_is b 2; number_is b 3; number_is b 4; number_is b 5; number_is b 6; let h = D.rows b in let w = D.cols b in
    if 1 <= h && h <= 40_000 && 1 <= w && w <= 40_000 then begin
      as_int_def (P.high b); P.area_def b; D.pixels_def b; spot_is w h 0; as_int_def (P.area b);
      if 7 + 2 * h <= count b then sides_checked b 7 (2 * h) else ();
      if Iarray.length b = 8 * (7 + 2 * h + D.pixels b) then heights_checked b h (D.pixels b) else () end else () end
  else ()

(* {1 All bytes of OUT} *)

let (six_before @ total) (f : D.facing) (l : int list) : {u : unit | Answer_spec.append (D.six f []) l === D.six f l} =
  D.six_def f []; D.six_def f l; let ap (x : int list) : {u : unit | Answer_spec.append x l === (match x with [] -> l | c :: later -> c :: Answer_spec.append later l)} = Answer_spec.append_def x l in
  match D.six f [] with k :: e :: a0 :: a1 :: a2 :: a3 :: z -> ap (k :: e :: a0 :: a1 :: a2 :: a3 :: z); ap (e :: a0 :: a1 :: a2 :: a3 :: z); ap (a0 :: a1 :: a2 :: a3 :: z); ap (a1 :: a2 :: a3 :: z); ap (a2 :: a3 :: z); ap (a3 :: z); ap z | _ -> ()

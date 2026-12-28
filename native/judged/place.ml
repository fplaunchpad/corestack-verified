(* Rows, columns and places. The pixels of a grid with [w] columns are numbered from 0 on, the northern row first and in a row from
   west to east. Cells are numbered in the same way, by [a] and then [b]. *)

(* The number at place [i] of an array, and 0 outside. *)
let[@def] at (a : int iarray) (i : int) =
  if 0 <= i && i < Iarray.length a then
    let j : {i : int | 0 <= i && i < Iarray.length a} = i in let v : int = Iarray.Refined.get a j in v
  else 0

(* An exact number as one of the machine, and -1 when it does not fit there. *)
let[@def] whole (v : Bigint.t) : int = match Bigint.to_int_opt v with Some v -> v | None -> -1
let[@def] spot (w : int) (r : int) (c : int) = whole (Bigint.add (Bigint.mul (Bigint.of_int r) (Bigint.of_int w)) (Bigint.of_int c))
let[@def] row (w : int) (i : int) = if 0 < w then (let d : {d : int | d <> 0} = w in Int.Refined.div i d) else 0
let[@def] col (w : int) (i : int) = if 0 < w then (let d : {d : int | d <> 0} = w in Int.Refined.rem i d) else 0

(* {1 Laws} *)

type side = {n : int | 0 < n && n <= 16_777_216}

module Exact = struct
  open Bigint
  let (inside @ total) (r : {r : t | 0Z <= r}) (h : {h : t | r < h}) (w : {w : t | 0Z < w}) : {u : unit | 0Z <= r * w && r * w + w <= h * w} =
    let _ : {u : unit | 0Z <= (h - 1Z - r) * w} = () in ()
  let (row_below @ total) (r : t) (w : {w : t | 0Z < w}) (c : {c : t | 0Z <= c && c < w}) (h : {h : t | r * w + c < h * w}) : {u : unit | r < h} =
    if h <= r then begin let _ : {u : unit | 0Z <= (r - h) * w} = () in () end else ()
  let (grows @ total) (x : {x : t | 0Z <= x}) (y : {y : t | x <= y}) (w : {w : t | 0Z <= w}) : {u : unit | 0Z <= x * w && x * w <= y * w} =
    let _ : {u : unit | 0Z <= (y - x) * w} = () in ()
  let (next @ total) (r : t) (w : t) (c : t) : {u : unit | (r + 1Z) * w + c = r * w + c + w} = ()
end

(* The number of a place, exactly. *)
let (spot_is @ total) (w : side) (r : {r : int | 0 <= r && r <= 16_777_216}) (c : {c : int | 0 <= c && c <= 16_777_216}) :
    {u : unit | Bigint.of_int (spot w r c) = Bigint.add (Bigint.mul (Bigint.of_int r) (Bigint.of_int w)) (Bigint.of_int c) && spot w r c = spot w r 0 + c
      && 0 <= spot w r c && spot w r c <= 281_474_993_488_000} =
  let r' = Bigint.of_int r in let w' = Bigint.of_int w in
  Exact.grows 0Z r' w'; Exact.grows r' 16_777_216Z w'; spot_def w r c; spot_def w r 0;
  let p = Bigint.mul r' w' in whole_def (Bigint.add p (Bigint.of_int c)); whole_def (Bigint.add p 0Z)

(* A place on a grid of [h] rows, [w] columns and [n] places has a number below [n], and the row and the column of this number are its own. *)
let (spot_on @ total) (h : side) (w : side) (n : {n : int | Bigint.equal (Bigint.of_int n) (Bigint.mul (Bigint.of_int h) (Bigint.of_int w))})
    (r : {r : int | 0 <= r && r < h}) (c : {c : int | 0 <= c && c < w}) :
    {u : unit | let p = spot w r c in 0 <= p && p < n && row w p = r && col w p = c} =
  spot_is w r c; Exact.inside (Bigint.of_int r) (Bigint.of_int h) (Bigint.of_int w); row_def w (spot w r c); col_def w (spot w r c)
(* And the other way round. *)
let (place_on @ total) (h : side) (w : side) (n : {n : int | Bigint.equal (Bigint.of_int n) (Bigint.mul (Bigint.of_int h) (Bigint.of_int w))}) (p : {p : int | 0 <= p && p < n}) :
    {u : unit | let r = row w p in let c = col w p in 0 <= r && r < h && 0 <= c && c < w && spot w r c = p} =
  row_def w p; col_def w p; let r = row w p in let c = col w p in
  let _ : {u : unit | Bigint.of_int p = Bigint.add (Bigint.mul (Bigint.of_int r) (Bigint.of_int w)) (Bigint.of_int c)} = () in
  Exact.row_below (Bigint.of_int r) (Bigint.of_int w) (Bigint.of_int c) (Bigint.of_int h); spot_is w r c
(* Of two places the one with the smaller row, or with the same row and the smaller column, has the smaller number. *)
let (in_order @ total) (w : side) (r : {r : int | 0 <= r && r < 16_777_216}) (c : {c : int | 0 <= c && c < w}) (r' : {r : int | 0 <= r && r < 16_777_216}) (c' : {c : int | 0 <= c && c < w}) :
    {u : unit | (spot w r c < spot w r' c') = (r < r' || (r = r' && c < c')) && (spot w r c = spot w r' c') = (r = r' && c = c')} =
  spot_is w r c; spot_is w r' c'; let w1 = Bigint.of_int w in
  if r < r' then Exact.inside (Bigint.of_int r) (Bigint.of_int r') w1 else if r' < r then Exact.inside (Bigint.of_int r') (Bigint.of_int r) w1 else ()

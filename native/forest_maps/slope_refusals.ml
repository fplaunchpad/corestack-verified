(* Program C: what is refused, a second time. An accepted file has no fault, a refused one has one of the kind that is said and none of a lower
   rank. *)
open Bytes_spec
open Bytes_laws
open Slope_spec
open Slope
open Slope_laws

module Fault = struct
  type fault =
    | Short                   (* fewer than six numbers *)
    | Bad_number of int       (* the number at this place of the first four *)
    | No_lists                (* the file ends before the two lists do *)
    | Bad_size of bool * int  (* to the south ([true]) or to the east, and the row *)
    | Other_size of int       (* 4: the rows of the map, 5: its columns *)
    | Bad_length
    | Bad_height of int * int (* the row and the column *)

  let[@def] fits (b : bytes) (k : int) =
    let v = Says.first b k in if k <= 1 then Bigint.( < ) 0Z v && Bigint.( < ) v 40_001Z else Bigint.equal v (Says.first b 0)
  let[@def] long (b : bytes) = Bigint.of_int (Iarray.length b)
  let[@def] lists_end (b : bytes) = Bigint.( + ) 48Z (Bigint.( * ) 16Z (Says.first b 0))
  let[@def] complete (b : bytes) = fits b 0 && fits b 1 && Bigint.equal (long b) (Bigint.( + ) (lists_end b) (Bigint.( * ) 4Z (Bigint.( * ) (Says.first b 0) (Says.first b 1))))
  let[@def] wrong (b : bytes) (f : fault) =
    if Iarray.length b < 48 then (match f with Short -> true | _ -> false)
    else match f with
      | Short -> false
      | Bad_number k -> 0 <= k && k <= 3 && not (fits b k)
      | No_lists -> Bigint.( < ) (long b) (lists_end b)
      | Bad_size (down, r) -> fits b 0 && Bigint.( <= ) (lists_end b) (long b) && 0 <= r && r < side b 0 && not (Bigint.( <= ) 1_000Z (step_of b down r) && Bigint.( <= ) (step_of b down r) 1_000_000Z)
      | Other_size k -> (k = 4 || k = 5) && not (Bigint.equal (Says.first b k) (Says.first b (k - 4)))
      | Bad_length -> fits b 0 && fits b 1 && not (complete b)
      (* A height that is missing is right. *)
      | Bad_height (r, c) -> complete b && (match height_at b r c with None -> false | Some v -> v < -100_000 || 1_000_000 < v)
  let[@def] rank (f : fault) = match f with
    | Short -> 0 | Bad_number k -> 1 + k | No_lists -> 5 | Bad_size (down, _) -> if down then 7 else 6 | Other_size _ -> 8 | Bad_length -> 9 | Bad_height (_, _) -> 10
  let[@def] rank_said (why : reason) = match why with
    | Short -> 0 | Rows -> 1 | Columns -> 2 | Easts -> 3 | Souths -> 4 | Lists -> 5 | East -> 6 | South -> 7 | Size -> 8 | Length -> 9 | Height -> 10
end
open Fault

let (number_fits @ total) (b : {b : bytes | 48 <= Iarray.length b}) :
    {u : unit | fits b 0 = (1 <= rows b && rows b <= 40_000) && fits b 1 = (1 <= cols b && cols b <= 40_000)
      && (not (fits b 0) || (Says.first b 0 = Bigint.of_int (rows b) && side b 0 = rows b && lists_end b = Bigint.of_int (48 + 16 * rows b) && fits b 2 = (easts b = rows b) && fits b 3 = (souths b = rows b)
          && (Says.first b 4 = Says.first b 0) = (map_rows b = rows b)))
      && (not (fits b 1) || (Says.first b 1 = Bigint.of_int (cols b) && side b 1 = cols b && (Says.first b 5 = Says.first b 1) = (map_cols b = cols b)))} =
  fits_def b 0; fits_def b 1; fits_def b 2; fits_def b 3; rows_def b; cols_def b; easts_def b; souths_def b; map_rows_def b; map_cols_def b; side_def b 0; side_def b 1; lists_end_def b;
  head_is b 0; head_is b 1; head_is b 2; head_is b 3; head_is b 4; head_is b 5;
  held_def (Says.first b 0); held_def (Says.first b 1); held_def (Says.first b 2); held_def (Says.first b 3); held_def (Says.first b 4); held_def (Says.first b 5)
let (complete_is @ total) (b : {b : laid | fits b 0 && fits b 1}) : {u : unit | complete b = full b} =
  number_fits b; complete_def b; full_def b; pixels_def b; spot_is (cols b) (rows b) 0; long_def b
let (step_is @ total) (b : laid) (down : bool) (r : {r : int | 0 <= r && r < rows b}) :
    {u : unit | let v = if down then south b r else east b r in (1_000 <= v && v <= 1_000_000) = (Bigint.( <= ) 1_000Z (step_of b down r) && Bigint.( <= ) (step_of b down r) 1_000_000Z)
      && v = number b ((if down then 6 + rows b else 6) + r)} =
  size_is b r; held_def (step_of b down r); east_def b r; south_def b r

let rec (bad_size @ total) (b : bytes) (k : int) (n : {n : int | not (sizes_right b k n)}) : {i : int | 0 <= i && i < n && not (1_000 <= number b (k + i) && number b (k + i) <= 1_000_000)} =
  sizes_right_def b k n; if n <= 0 then 0 else if 1_000 <= number b (k + n - 1) && number b (k + n - 1) <= 1_000_000 then bad_size b k (n - 1) else n - 1
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (bad_height @ total) (b : bytes) (n : {n : int | not (heights_right b n)}) : {i : int | 0 <= i && i < n && not (height_right (height b i))} =
  heights_right_def b n; if n <= 0 then 0 else if height_right (height b (n - 1)) then bad_height b (n - 1) else n - 1
[@@decreases let n : int = n in if 0 < n then n else 0]

let (sizes_fine @ total) (b : {b : laid | fits b 0}) (down : bool) (r : int) : {u : unit | not (sizes_right b (if down then 6 + rows b else 6) (rows b)) || not (wrong b (Bad_size (down, r)))} =
  number_fits b; wrong_def b (Bad_size (down, r)); let k = if down then 6 + rows b else 6 in
  if 0 <= r && r < rows b then begin step_is b down r; if sizes_right b k (rows b) then each_size b k (rows b) r else () end else ()
let (heights_fine @ total) (b : {b : laid | fits b 0 && fits b 1 && full b}) (r : int) (c : int) : {u : unit | not (heights_right b (pixels b)) || not (wrong b (Bad_height (r, c)))} =
  number_fits b; complete_is b; wrong_def b (Bad_height (r, c)); height_is b r c; height_at_def b r c; sides_told b;
  if 0 <= r && r < rows b && 0 <= c && c < cols b then begin let p = spot (cols b) r c in height_right_def (height b p); if heights_right b (pixels b) then each_height b (pixels b) p else () end else ()

let (nothing_wrong @ total) (b : accepted) (f : fault) : {u : unit | not (wrong b f)} =
  accepted b; accepted_laid b; number_fits b; complete_is b; wrong_def b f; long_def b;
  match f with
  | Bad_size (down, r) -> sizes_fine b down r
  | Bad_height (r, c) -> heights_fine b r c
  | _ -> ()

let (something_wrong @ total) (b : bytes) (why : {w : reason | refused b === Some w}) : {f : fault | wrong b f && rank f = rank_said why} =
  refused_def b; rank_said_def why;
  if Iarray.length b < 48 then begin wrong_def b Short; rank_def Short; Short end
  else begin
    number_fits b; long_def b; let number (k : {k : int | 0 <= k && k <= 3 && not (fits b k)}) : {f : fault | wrong b f && rank f = 1 + k} = wrong_def b (Bad_number k); rank_def (Bad_number k); Bad_number k in
    if not (fits b 0) then number 0 else if not (fits b 1) then number 1 else if not (fits b 2) then number 2 else if not (fits b 3) then number 3
    else if Iarray.length b < 48 + 16 * rows b then begin wrong_def b No_lists; rank_def No_lists; No_lists end
    else begin
      let size (down : {d : bool | not (sizes_right b (if d then 6 + rows b else 6) (rows b))}) : {f : fault | wrong b f && rank f = (if down then 7 else 6)} =
        let r = bad_size b (if down then 6 + rows b else 6) (rows b) in let f = Bad_size (down, r) in step_is b down r; wrong_def b f; rank_def f; f in
      if not (sizes_right b 6 (rows b)) then size false else if not (sizes_right b (6 + rows b) (rows b)) then size true
      else if map_rows b <> rows b then begin wrong_def b (Other_size 4); rank_def (Other_size 4); Other_size 4 end
      else if map_cols b <> cols b then begin wrong_def b (Other_size 5); rank_def (Other_size 5); Other_size 5 end
      else begin
        full_def b; complete_is b;
        if not (full b) then begin wrong_def b Bad_length; rank_def Bad_length; Bad_length end
        else begin
          let p = bad_height b (pixels b) in pixels_def b; place_is (rows b) (cols b) p; let r = Walk_spec.row (cols b) p in let c = Walk_spec.col (cols b) p in
          height_is b r c; height_right_def (height b p); let f = Bad_height (r, c) in wrong_def b f; rank_def f; f end end end end

let (first_told @ total) (b : bytes) (why : {w : reason | refused b === Some w}) (f : {f : fault | wrong b f}) : {u : unit | rank_said why <= rank f} =
  refused_def b; rank_said_def why; rank_def f; wrong_def b f;
  if 48 <= Iarray.length b then begin
    number_fits b; long_def b;
    match f with
    | Bad_size (down, r) -> if fits b 1 && 48 + 16 * rows b <= Iarray.length b then sizes_fine b down r else ()
    | Bad_length -> if fits b 0 && fits b 1 && 48 + 16 * rows b <= Iarray.length b then begin complete_is b; full_def b end else ()
    | Bad_height (r, c) -> if fits b 0 && fits b 1 && 48 + 16 * rows b <= Iarray.length b then begin complete_is b; full_def b; if full b then heights_fine b r c else () end else ()
    | _ -> () end
  else ()

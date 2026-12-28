(* Program A: what is refused, a second time. [Fault] names one thing that is wrong in a file, in the numbers of [Bytes_laws.Says]. An accepted
   file has none of them. A refused one has one of the kind that is said, and none that comes before it. *)
open Bytes_spec
open Bytes_laws
open Maps_spec
open Maps
open Maps_numbers

module Fault = struct
  type fault =
    | Short                         (* fewer than 21 numbers *)
    | Bad_number of int             (* the number at this place of the first 21 is not one that it may be *)
    | Outside of int                (* with degrees: 0 the west side, 1 the north, 2 the east, 3 the south *)
    | Other_size of int * int       (* the map, and 0 for its rows or 1 for its columns *)
    | Bad_length
    | Bad_value of int * int * int  (* the map, the row and the column *)
    | Crowded of Bigint.t * Bigint.t  (* the new grid has this many rows and columns *)

  let[@def] between (lo : Bigint.t) (v : Bigint.t) (hi : Bigint.t) = Bigint.( <= ) lo v && Bigint.( <= ) v hi
  let[@def] in_degrees (b : bytes) = Bigint.equal (Says.first b 0) 1Z
  (* Number [k] may be [v]: kind 1 or 2, sides to a million, sizes of pixels to a million mm, two of 0 or 1 and a share of a thousand. *)
  let[@def] fits (b : bytes) (k : int) =
    let v = Says.first b k in
    if k = 0 then between 1Z v 2Z
    else if k = 1 || k = 2 then between 1Z v 1_000_000Z
    else if k = 5 || k = 6 then Bigint.( < ) 0Z v && (in_degrees b || Bigint.( < ) v 1_000_001Z)
    else if k = 7 || k = 8 || k = 9 then between 0Z v 1Z
    else if k = 10 then between 1Z v 1_000Z
    else true
  (* The sides of the source in units, from its corner and the sizes of all its pixels. *)
  let[@def] beyond (b : bytes) (side : int) =
    let n k = Says.first b k in
    if side = 0 then Bigint.( < ) (n 3) (-180_000_000_000_000_000Z)
    else if side = 1 then Bigint.( < ) 60_000_000_000_000_000Z (n 4)
    else if side = 2 then Bigint.( < ) (Bigint.sub 180_000_000_000_000_000Z (n 3)) (Bigint.( * ) (n 2) (n 5))
    else side = 3 && Bigint.( < ) (Bigint.( + ) (n 4) 60_000_000_000_000_000Z) (Bigint.( * ) (n 1) (n 6))
  let[@def] value (m : int) (v : int) = if m = 0 then v = 0 || v = 1 else if m = 1 then -1 < v && v < 1_000 else v = -1 || v = 0 || v = 1

  (* The length of the source from north to south ([down]) or from west to east on the new map, and the parts of a mm that it is in. With
     degrees it is the lower bound of Bounds_spec. *)
  let[@def] length (b : bytes) (down : bool) : Bigint.t =
    let n k = Says.first b k in
    if in_degrees b then (if down then Bounds_spec.down_low (n 4) (n 6) (n 1) else Bounds_spec.across_low (n 5) (n 2)) else if down then Bigint.( * ) (n 1) (n 6) else Bigint.( * ) (n 2) (n 5)
  let[@def] mm (b : bytes) (down : bool) : Bigint.t = if in_degrees b then (if down then Bounds_spec.down_parts () else Bounds_spec.across_parts ()) else 1Z
  (* [n] new pixels of 25 m cover it and one less does not, or it is one. *)
  let[@def] covers (b : bytes) (down : bool) (n : Bigint.t) =
    let p = Bigint.( * ) 25_000Z (mm b down) in
    Bigint.( <= ) 1Z n && Bigint.( <= ) (length b down) (Bigint.( * ) n p) && (Bigint.equal n 1Z || Bigint.( < ) (Bigint.( * ) (Bigint.sub n 1Z) p) (length b down))

  let[@def] on (b : bytes) (r : int) (c : int) = 0 <= r && 0 <= c && Bigint.( < ) (Bigint.of_int r) (Says.first b 1) && Bigint.( < ) (Bigint.of_int c) (Says.first b 2)
  let[@def] wrong (b : bytes) (f : fault) =
    if Iarray.length b < 168 then (match f with Short -> true | _ -> false)
    else match f with
      | Short -> false
      | Bad_number k -> 0 <= k && k <= 10 && not (fits b k)
      | Outside side -> in_degrees b && beyond b side
      | Other_size (m, way) -> 0 <= m && m <= 4 && (way = 0 || way = 1) && not (Bigint.equal (Says.first b (11 + 2 * m + way)) (Says.first b (1 + way)))
      | Bad_length -> not (Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.( + ) 168Z (Bigint.( * ) 20Z (Bigint.( * ) (Says.first b 1) (Says.first b 2)))))
      | Bad_value (m, r, c) -> 0 <= m && m <= 4 && on b r c && not (value m (pixel b m r c))
      | Crowded (h, d) -> covers b true h && covers b false d && Bigint.( < ) 16_777_216Z (Bigint.( * ) h d)
  (* Of several faults that of the lowest number is said. *)
  let[@def] rank (f : fault) = match f with
    | Short -> 0
    | Bad_number k -> if k <= 2 then k + 1 else if k <= 6 then k - 1 else k
    | Outside _ -> 6 | Other_size (m, _) -> 11 + m | Bad_length -> 16 | Bad_value (m, _, _) -> 17 + m | Crowded (_, _) -> 22
  let[@def] rank_said (why : reason) = match why with
    | Short -> 0 | Kind -> 1 | Rows -> 2 | Columns -> 3 | Width -> 4 | Height -> 5 | Sides -> 6 | Regrown -> 7 | Border -> 8 | Blank -> 9 | Share -> 10
    | Size m -> 11 + m | Length -> 16 | Value m -> 17 + m | Too_many -> 22
end
open Fault

(* {1 The parts of the definition in these words} *)

let (number_fits @ total) (b : headed) (k : {k : int | 0 <= k && k <= 10}) :
    {u : unit | fits b k = (if k = 0 then kind b = 1 || kind b = 2 else if k = 1 then 1 <= rows b && rows b <= 1_000_000 else if k = 2 then 1 <= cols b && cols b <= 1_000_000
      else if k = 5 then 1 <= wide b && (kind b = 1 || wide b <= 1_000_000) else if k = 6 then 1 <= tall b && (kind b = 1 || tall b <= 1_000_000)
      else if k = 7 then yes_no (regrown b) else if k = 8 then yes_no (border b) else if k = 9 then yes_no (blank b) else if k = 10 then 1 <= share b && share b <= 1_000 else true)
      && in_degrees b = (kind b = 1)} =
  fits_def b k; in_degrees_def b; head_is b 0; head_is b k; held_def (Says.first b 0); let v = Says.first b k in held_def v;
  between_def 1Z v 2Z; between_def 1Z v 1_000_000Z; between_def 0Z v 1Z; between_def 1Z v 1_000Z;
  yes_no_def (regrown b); yes_no_def (border b); yes_no_def (blank b)

module Far = struct
  open Bigint
  (* A product with a factor beyond a limit is beyond it. *)
  let (large @ total) (h : {h : t | 1Z <= h}) (d : {d : t | 1Z <= d}) : {u : unit | d <= h * d && h <= h * d} =
    let _ : {u : unit | 0Z <= (h - 1Z) * d && 0Z <= (d - 1Z) * h} = () in ()
end
let (sides_fit @ total) (b : {b : headed | fits b 1 && fits b 2 && fits b 5 && fits b 6}) : {u : unit | Side.right b = not (beyond b 0 || beyond b 1 || beyond b 2 || beyond b 3)} =
  number_fits b 1; number_fits b 2; number_fits b 5; number_fits b 6; Side.right_def b; beyond_def b 0; beyond_def b 1; beyond_def b 2; beyond_def b 3;
  head_is b 1; head_is b 2; head_is b 3; head_is b 4; head_is b 5; head_is b 6;
  held_def (Says.first b 1); held_def (Says.first b 2); held_def (Says.first b 3); held_def (Says.first b 4); held_def (Says.first b 5); held_def (Says.first b 6);
  Far.large (Bigint.of_int (rows b)) (Bigint.of_int (tall b)); Far.large (Bigint.of_int (cols b)) (Bigint.of_int (wide b));
  fits_def b 5; fits_def b 6; Far.large (Says.first b 1) (Says.first b 6); Far.large (Says.first b 2) (Says.first b 5)

let (size_fits @ total) (b : {b : headed | fits b 1 && fits b 2}) (m : {m : int | 0 <= m && m <= 4}) : {u : unit | size_right b m = not (wrong b (Other_size (m, 0)) || wrong b (Other_size (m, 1)))} =
  number_fits b 1; number_fits b 2; size_right_def b m; size_is b m; head_is b 1; head_is b 2; wrong_def b (Other_size (m, 0)); wrong_def b (Other_size (m, 1));
  held_def (Says.first b 1); held_def (Says.first b 2); held_def (Says.first b (11 + 2 * m)); held_def (Says.first b (12 + 2 * m))

let (length_fits @ total) (b : {b : headed | fits b 1 && fits b 2}) : {u : unit | length_right b = not (wrong b Bad_length)} =
  number_fits b 1; number_fits b 2; length_right_def b; wrong_def b Bad_length; head_is b 1; head_is b 2; held_def (Says.first b 1); held_def (Says.first b 2);
  pixels_def b; spot_is (cols b) (rows b) 0 0; before_def 5 (pixels b);
  let h = ghost_ (Bigint.of_int (rows b)) in let d = ghost_ (Bigint.of_int (cols b)) in
  let _ : {u : unit | Bigint.( <= ) 0Z (Bigint.( * ) (Bigint.sub 1_000_000Z h) d)} = () in
  let _ : {u : unit | Bigint.( * ) (Bigint.sub 1_000_000Z h) d = Bigint.sub (Bigint.( * ) 1_000_000Z d) (Bigint.( * ) h d)} = () in ()

module Cover = struct
  open Bigint
  let (ceiling_is @ total) (v : t) (d : {d : t | 0Z < d}) : {u : unit | let c = Axis_spec.ceiling v d in v <= c * d && (c - 1Z) * d < v} =
    Axis_spec.ceiling_def v d; let q = ghost_ ((0Z - v) / d) in let _ : {u : unit | q * d <= 0Z - v && 0Z - v < q * d + d} = () in
    let _ : {u : unit | (0Z - q) * d = 0Z - q * d && (0Z - q - 1Z) * d = 0Z - q * d - d} = () in ()
  (* Only one number of pixels covers a length. *)
  let (only_one @ total) (v : t) (d : {d : t | 0Z < d}) (n : {n : t | 1Z <= n && v <= n * d && (n = 1Z || (n - 1Z) * d < v)}) (m : {m : t | 1Z <= m && v <= m * d && (m = 1Z || (m - 1Z) * d < v)}) : {u : unit | n = m} =
    if n < m then begin let _ : {u : unit | 0Z <= (m - 1Z - n) * d} = () in let _ : {u : unit | (m - 1Z - n) * d = (m - 1Z) * d - n * d} = () in () end
    else if m < n then begin let _ : {u : unit | 0Z <= (n - 1Z - m) * d} = () in let _ : {u : unit | (n - 1Z - m) * d = (n - 1Z) * d - m * d} = () in () end else ()
end

(* The numbers of the grid are those of the file. *)
let[@def] measured (b : bytes) = 168 <= Iarray.length b && fits b 0 && fits b 1 && fits b 2 && fits b 5 && fits b 6 && (kind b <> 1 || Side.right b)
type measured = {b : bytes | measured b}
let (grid_told @ total) (b : measured) :
    {u : unit | Bigint.of_int (rows b) = Says.first b 1 && Bigint.of_int (cols b) = Says.first b 2 && Bigint.of_int (wide b) = Says.first b 5 && Bigint.of_int (tall b) = Says.first b 6
      && (kind b <> 1 || (Bigint.of_int (west b) = Says.first b 3 && Bigint.of_int (north b) = Says.first b 4)) && in_degrees b = (kind b = 1)
      && 1 <= rows b && rows b <= 1_000_000 && 1 <= cols b && cols b <= 1_000_000 && 1 <= wide b && 1 <= tall b} =
  measured_def b; number_fits b 0; number_fits b 1; number_fits b 2; number_fits b 5; number_fits b 6; fits_def b 5; fits_def b 6;
  head_is b 1; head_is b 2; head_is b 3; head_is b 4; head_is b 5; head_is b 6; Side.right_def b;
  held_def (Says.first b 1); held_def (Says.first b 2); held_def (Says.first b 3); held_def (Says.first b 4); held_def (Says.first b 5); held_def (Says.first b 6);
  if kind b = 1 then begin Far.large (Bigint.of_int (rows b)) (Bigint.of_int (tall b)); Far.large (Bigint.of_int (cols b)) (Bigint.of_int (wide b)) end else ()

let (side_covers @ total) (b : measured) (down : bool) : {u : unit | covers b down (if down then new_rows b else new_cols b)} =
  grid_told b; let a = if down then down_axis b else across_axis b in let n = if down then rows b else cols b in
  let p = Bigint.( * ) 25_000Z (Axis_spec.parts a) in let v = Axis_spec.low a n in
  new_rows_def b; new_cols_def b; down_axis_def b; across_axis_def b; Axis_spec.side_def a n; Axis_spec.low_def a n; Axis_spec.parts_def a; Axis_spec.at_least_one_def (Axis_spec.ceiling v p);
  length_def b down; mm_def b down; Axis.Steps.parts_above a; Cover.ceiling_is v p; covers_def b down (Axis_spec.side a n)
let (side_only @ total) (b : measured) (down : bool) (n : {n : Bigint.t | covers b down n}) : {u : unit | n = (if down then new_rows b else new_cols b)} =
  let m = if down then new_rows b else new_cols b in
  side_covers b down; covers_def b down n; covers_def b down m; mm_def b down; let a = if down then down_axis b else across_axis b in Axis.Steps.parts_above a;
  Axis_spec.parts_def a; down_axis_def b; across_axis_def b; grid_told b;
  Cover.only_one (length b down) (Bigint.( * ) 25_000Z (mm b down)) n m

(* {1 The values} *)

let (value_is @ total) (m : {m : int | 0 <= m && m <= 4}) (v : int) : {u : unit | allowed m v = value m v} = allowed_def m v; value_def m v
let rec (value_known @ total) (b : bytes) (m : int) (n : {n : int | map_right b m n}) (p : {p : int | 0 <= p && p < n}) : {u : unit | allowed m (cell b m p)} =
  map_right_def b m n; if p = n - 1 then () else value_known b m (n - 1) p
[@@decreases let n : int = n in if 0 < n then n else 0]
(* The row and the column of a pixel of the source. *)
let (source_place @ total) (b : laid) (p : {p : int | 0 <= p && p < pixels b}) : {u : unit | let r = Walk_spec.row (cols b) p in let c = Walk_spec.col (cols b) p in
    0 <= r && r < rows b && 0 <= c && c < cols b && spot (cols b) r c = p && on b r c} =
  pixels_are b; laid_def b; let w = cols b in Walk_spec.row_def w p; Walk_spec.col_def w p; let r = Walk_spec.row w p in let c = Walk_spec.col w p in
  (if rows b <= r then Count.inside (Bigint.of_int (rows b)) (Bigint.( + ) (Bigint.of_int r) 1Z) (Bigint.of_int w) else ());
  spot_def w r c; whole_def (Bigint.( + ) (Bigint.( * ) (Bigint.of_int r) (Bigint.of_int w)) (Bigint.of_int c)); on_def b r c
let rec (wrong_value @ total) (b : laid) (m : {m : int | 0 <= m && m <= 4}) (n : {n : int | 0 <= n && n <= pixels b && not (map_right b m n)}) : {f : fault | wrong b f && rank f = 17 + m} =
  map_right_def b m n; let p = n - 1 in laid_def b;
  if n <= 0 then Short
  else if allowed m (cell b m p) then wrong_value b m p
  else begin
    let r = Walk_spec.row (cols b) p in let c = Walk_spec.col (cols b) p in
    source_place b p; pixel_laid b m r c; value_is m (cell b m p); let f = Bad_value (m, r, c) in wrong_def b f; rank_def f; f end
[@@decreases let n : int = n in if 0 < n then n else 0]
let (values_right @ total) (b : laid) (m : {m : int | 0 <= m && m <= 4 && map_right b m (pixels b)}) (r : int) (c : int) : {u : unit | not (wrong b (Bad_value (m, r, c)))} =
  wrong_def b (Bad_value (m, r, c)); on_def b r c; pixels_are b;
  if on b r c then begin pixel_laid b m r c; let p = spot (cols b) r c in value_known b m (pixels b) p; value_is m (cell b m p) end else ()

(* {1 The laws} *)

(* An accepted file has nothing wrong. *)
let (nothing_wrong @ total) (b : accepted) (f : fault) : {u : unit | not (wrong b f)} =
  accepted b; is_laid b; wrong_def b f; number_fits b 0; number_fits b 1; number_fits b 2; number_fits b 5; number_fits b 6;
  match f with
  | Bad_number k -> if 0 <= k && k <= 10 then number_fits b k else ()
  | Outside side -> if in_degrees b then begin sides_fit b; beyond_def b side end else ()
  | Other_size (m, _) -> if 0 <= m && m <= 4 then begin size_fits b m; size_right_def b m; wrong_def b (Other_size (m, 0)); wrong_def b (Other_size (m, 1)) end else ()
  | Bad_length -> length_fits b
  | Bad_value (m, r, c) -> if 0 <= m && m <= 4 then values_right b m r c else ()
  | Crowded (h, d) -> if covers b true h && covers b false d then begin measured_def b; side_only b true h; side_only b false d; grid_right_def b end else ()
  | Short -> ()

(* A refused file has something wrong of the kind that is said. *)
let (something_wrong @ total) (b : bytes) (why : {w : reason | refused b === Some w}) : {f : fault | wrong b f && rank f = rank_said why} =
  refused_def b; rank_said_def why;
  let bad (k : {k : int | 0 <= k && k <= 10 && 168 <= Iarray.length b && not (fits b k)}) : {f : fault | wrong b f && f === Bad_number k && rank f = (if k <= 2 then k + 1 else if k <= 6 then k - 1 else k)} =
    wrong_def b (Bad_number k); rank_def (Bad_number k); Bad_number k in
  if Iarray.length b < 168 then (wrong_def b Short; rank_def Short; Short)
  else begin
    number_fits b 0; number_fits b 1; number_fits b 2; number_fits b 5; number_fits b 6; number_fits b 7; number_fits b 8; number_fits b 9; number_fits b 10;
    if not (fits b 0) then bad 0 else if not (fits b 1) then bad 1 else if not (fits b 2) then bad 2 else if not (fits b 5) then bad 5 else if not (fits b 6) then bad 6
    else if kind b = 1 && not (Side.right b) then begin
      sides_fit b; let out side : {f : fault | f === Outside side && rank f = 6 && wrong b f = beyond b side} = wrong_def b (Outside side); rank_def (Outside side); Outside side in
      if beyond b 0 then out 0 else if beyond b 1 then out 1 else if beyond b 2 then out 2 else out 3 end
    else if not (fits b 7) then bad 7 else if not (fits b 8) then bad 8 else if not (fits b 9) then bad 9 else if not (fits b 10) then bad 10
    else begin
      size_fits b 0; size_fits b 1; size_fits b 2; size_fits b 3; size_fits b 4;
      let other (m : {m : int | 0 <= m && m <= 4 && (wrong b (Other_size (m, 0)) || wrong b (Other_size (m, 1)))}) : {f : fault | wrong b f && rank f = 11 + m} =
        rank_def (Other_size (m, 0)); rank_def (Other_size (m, 1)); if wrong b (Other_size (m, 0)) then Other_size (m, 0) else Other_size (m, 1) in
      if not (size_right b 0) then other 0 else if not (size_right b 1) then other 1 else if not (size_right b 2) then other 2 else if not (size_right b 3) then other 3 else if not (size_right b 4) then other 4
      else if not (length_right b) then begin length_fits b; rank_def Bad_length; Bad_length end
      else begin
        refused_maps_def b; laid_def b; pixels_are b; let n = pixels b in
        if not (map_right b 0 n) then wrong_value b 0 n else if not (map_right b 1 n) then wrong_value b 1 n else if not (map_right b 2 n) then wrong_value b 2 n
        else if not (map_right b 3 n) then wrong_value b 3 n else if not (map_right b 4 n) then wrong_value b 4 n
        else begin
          measured_def b; side_covers b true; side_covers b false; grid_right_def b;
          let f = Crowded (new_rows b, new_cols b) in wrong_def b f; rank_def f; f end end end end

(* A refused file has no fault that comes before the one that is said. *)
let (first_told @ total) (b : bytes) (why : {w : reason | refused b === Some w}) (f : {f : fault | wrong b f}) : {u : unit | rank_said why <= rank f} =
  refused_def b; rank_said_def why; rank_def f; wrong_def b f;
  if 168 <= Iarray.length b then begin
    number_fits b 0; number_fits b 1; number_fits b 2; number_fits b 5; number_fits b 6; number_fits b 7; number_fits b 8; number_fits b 9; number_fits b 10;
    (match f with
     | Bad_number k -> if 0 <= k && k <= 10 then begin number_fits b k; fits_def b k end else ()
     | Outside side -> beyond_def b side; if fits b 1 && fits b 2 && fits b 5 && fits b 6 then sides_fit b else ()
     | Other_size (m, _) -> if fits b 1 && fits b 2 && 0 <= m && m <= 4 then begin size_fits b m; wrong_def b (Other_size (m, 0)); wrong_def b (Other_size (m, 1)) end else ()
     | Bad_length -> if fits b 1 && fits b 2 then length_fits b else ()
     | Bad_value (m, r, c) -> refused_maps_def b; laid_def b; if laid b && 0 <= m && m <= 4 && map_right b m (pixels b) then values_right b m r c else ()
     | _ -> refused_maps_def b) end
  else ()

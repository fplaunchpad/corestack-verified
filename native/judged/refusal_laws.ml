(* What is refused, a second time. [fault] names one thing that is wrong in a file, in the numbers of [Read_laws.Says], and each has a rank. An accepted
   file has no fault. A refused one has a fault of the rank that is said, and none of a lower one. *)
open Place
open Input_spec
open Input
open Read_laws

type fault =
  | Short                         (* fewer than 17 numbers *)
  | No_row | No_column | Too_many
  | Bad_period | Bad_hectares | Bad_whole
  | Other_rows of int | Other_columns of int  (* the map *)
  | Bad_length
  | Bad_value of int * int * int  (* the map, the row and the column *)

let[@def] outside (low : Bigint.t) (v : Bigint.t) (high : Bigint.t) = Bigint.( < ) v low || Bigint.( < ) high v
(* The number [v] has no meaning in map [m]. *)
let[@def] meaningless (m : int) (v : int) =
  match m with 0 -> v <> 0 && v <> 1 | 1 | 2 | 3 | 4 -> v <> -1 && v <> 0 && v <> 1 | 5 -> v < -2 || 625_000_000 < v | _ -> false
let[@def] wrong (b : bytes) (f : fault) =
  if Iarray.length b < 136 then (match f with Short -> true | _ -> false)
  else match f with
    | Short -> false
    | No_row -> Bigint.( <= ) (Says.rows b) 0Z
    | No_column -> Bigint.( <= ) (Says.columns b) 0Z
    | Too_many -> Bigint.( <= ) 16_777_217Z (Bigint.mul (Says.rows b) (Says.columns b))
    | Bad_period -> Says.period b <> 1Z && Says.period b <> 2Z
    | Bad_hectares -> outside 1Z (Says.hectares b) 1_000_000Z
    | Bad_whole -> Says.whole b <> 0Z && Says.whole b <> 1Z
    | Other_rows m -> 0 <= m && m <= 5 && Says.rows_of b m <> Says.rows b
    | Other_columns m -> 0 <= m && m <= 5 && Says.columns_of b m <> Says.columns b
    | Bad_length -> Bigint.of_int (Iarray.length b) <> Bigint.add 136Z (Bigint.mul (Bigint.mul 6Z 4Z) (Bigint.mul (Says.rows b) (Says.columns b)))
    | Bad_value (m, r, c) -> 0 <= m && m <= 5 && Says.on_grid b r c && meaningless m (Says.pixel b m r c)

let[@def] rank (f : fault) = match f with
  | Short -> 0 | No_row -> 1 | No_column -> 2 | Too_many -> 3 | Bad_period -> 4 | Bad_hectares -> 5 | Bad_whole -> 6 | Other_rows m | Other_columns m -> 7 + m | Bad_length -> 13 | Bad_value (m, _, _) -> 14 + m
(* The rank of what is said. The length is said for a file that is too short for its first numbers and for one with too few or too many pixels. *)
let[@def] rank_said (b : bytes) (why : reason) = match why with
  | Length -> if Iarray.length b < 136 then 0 else 13
  | Rows -> 1 | Columns -> 2 | Pixels -> 3 | Period -> 4 | Hectares -> 5 | Whole -> 6 | Size m -> 7 + m | Value m -> 14 + m

(* {1 The parts of the definition in these words} *)

let (value_same @ total) (m : {m : int | 0 <= m && m < 6}) (v : int) : {u : unit | allowed m v = not (meaningless m v)} = allowed_def m v; meaningless_def m v

(* The first map with another size, and the first with a wrong number. *)
let rec (first_size @ total) (b : bytes) (k : {k : int | 0 <= k}) (m : {m : int | k <= m && m < 6}) :
    {u : unit | let z = wrong_size b k in z <= 6 && k <= z && (z <= m || same_size b m) && (z < k || z = 6 || not (same_size b z))} =
  wrong_size_def b k; size_up b k; if k < m then first_size b (k + 1) m else begin wrong_size_def b (k + 1); size_up b (k + 1); if k < 5 then first_size b (k + 1) (k + 1) else () end
[@@decreases let k : int = k in if k < 6 then 6 - k else 0]
let rec (first_value @ total) (b : bytes) (k : {k : int | 0 <= k}) (m : {m : int | k <= m && m < 6}) :
    {u : unit | let z = wrong_value b k in z <= 6 && k <= z && (z <= m || map_right b m (pixels b)) && (z < k || z = 6 || not (map_right b z (pixels b)))} =
  wrong_value_def b k; value_up b k; if k < m then first_value b (k + 1) m else begin wrong_value_def b (k + 1); value_up b (k + 1); if k < 5 then first_value b (k + 1) (k + 1) else () end
[@@decreases let k : int = k in if k < 6 then 6 - k else 0]

(* The last pixel of a map with a number that has no meaning. *)
let rec (bad_pixel @ total) (b : laid) (m : {m : int | 0 <= m && m < 6}) (n : {n : int | 0 <= n && n <= pixels b && not (map_right b m n)}) : {f : fault | wrong b f && rank f = 14 + m} =
  map_right_def b m n; let p = n - 1 in
  if n = 0 then Short
  else if allowed m (value b m p) then bad_pixel b m p
  else begin
    grid_is b; place_on (rows b) (cols b) (pixels b) p; let r = row (cols b) p in let c = col (cols b) p in pixel_is b m r c; on_grid_is b r c; value_same m (value b m p);
    let f = Bad_value (m, r, c) in wrong_def b f; rank_def f; f end
[@@decreases let n : int = n in n]
(* A map without one. *)
let (good_pixel @ total) (b : laid) (m : {m : int | 0 <= m && m < 6 && map_right b m (pixels b)}) (r : int) (c : int) : {u : unit | not (wrong b (Bad_value (m, r, c)))} =
  wrong_def b (Bad_value (m, r, c)); on_grid_is b r c;
  if Says.on_grid b r c then begin pixel_is b m r c; map_allows b m (pixels b) (spot (cols b) r c); value_same m (Says.pixel b m r c) end else ()

let (sizes_same @ total) (b : long_enough) (m : {m : int | 0 <= m && m < 6}) : {u : unit | same_size b m = not (wrong b (Other_rows m) || wrong b (Other_columns m))} =
  same_size_def b m; heads b; heads_of b m; wrong_def b (Other_rows m); wrong_def b (Other_columns m)

(* {1 The laws} *)

(* A fault of a file is not before what is said, and there is none in an accepted file. *)
let (first_told @ total) (b : bytes) (f : {f : fault | wrong b f}) : {u : unit | match refused b with Some why -> rank_said b why <= rank f | None -> false} =
  refused_def b; wrong_def b f; rank_def f;
  let said = refused b in (match said with Some why -> rank_said_def b why | None -> ());
  if Iarray.length b < 136 then () else begin
    heads b; places_def b; from_to_def 1Z (head b 2) 2Z; from_to_def 1Z (head b 3) 1_000_000Z; from_to_def 0Z (head b 4) 1Z; outside_def 1Z (Says.hectares b) 1_000_000Z; size_up b 0; value_up b 0;
    match f with
    | Other_rows m | Other_columns m -> first_size b 0 m; sizes_same b m
    | Bad_value (m, r, c) ->
      first_value b 0 m;
      if Bigint.( <= ) 1Z (head b 0) && Bigint.( <= ) 1Z (head b 1) && Bigint.( <= ) (places b) 16_777_216Z && Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.add 136Z (Bigint.mul 24Z (places b)))
      then (if map_right b m (pixels b) then good_pixel b m r c else ()) else ()
    | _ -> () end

(* What is said is a fault of the file. *)
let (refused_told @ total) (b : {b : bytes | not (refused b === None)}) : {f : fault | wrong b f && (match refused b with Some why -> rank f = rank_said b why | None -> false)} =
  refused_def b; let said = refused b in (match said with Some why -> rank_said_def b why | None -> ());
  let say (f : {f : fault | wrong b f}) : {g : fault | g === f && wrong b g && rank g = (match f with Short -> 0 | No_row -> 1 | No_column -> 2 | Too_many -> 3 | Bad_period -> 4 | Bad_hectares -> 5 | Bad_whole -> 6
      | Other_rows m | Other_columns m -> 7 + m | Bad_length -> 13 | Bad_value (m, _, _) -> 14 + m)} = rank_def f; f in
  if Iarray.length b < 136 then begin wrong_def b Short; say Short end else begin
    heads b; places_def b; from_to_def 1Z (head b 2) 2Z; from_to_def 1Z (head b 3) 1_000_000Z; from_to_def 0Z (head b 4) 1Z; outside_def 1Z (Says.hectares b) 1_000_000Z; first_size b 0 0; first_value b 0 0;
    wrong_def b No_row; wrong_def b No_column; wrong_def b Too_many; wrong_def b Bad_period; wrong_def b Bad_hectares; wrong_def b Bad_whole; wrong_def b Bad_length;
    if wrong b No_row then say No_row else if wrong b No_column then say No_column else if wrong b Too_many then say Too_many else if wrong b Bad_period then say Bad_period else if wrong b Bad_hectares then say Bad_hectares
    else if wrong b Bad_whole then say Bad_whole
    else begin
      let z = wrong_size b 0 in
      if z < 6 then begin sizes_same b z; if wrong b (Other_rows z) then say (Other_rows z) else say (Other_columns z) end
      else if wrong b Bad_length then say Bad_length else (grid_is b; bad_pixel b (wrong_value b 0) (pixels b)) end end

(* An accepted file has no fault, and a file without one is accepted. *)
let (accepted_told @ total) (b : accepted) (f : fault) : {u : unit | not (wrong b f)} = if wrong b f then first_told b f else ()
(* Two reasons with the same rank are the same, for one file, when the maps that they name are there. So the rank says which reason it is. *)
let[@def] names_map (why : reason) = match why with Size m | Value m -> 0 <= m && m <= 5 | _ -> true
let (rank_names @ total) (b : bytes) (x : {x : reason | names_map x}) (y : {y : reason | names_map y && rank_said b x = rank_said b y}) : {u : unit | x === y} =
  rank_said_def b x; rank_said_def b y; names_map_def x; names_map_def y
let (said_names @ total) (b : bytes) : {u : unit | match refused b with Some why -> names_map why | None -> true} =
  refused_def b; size_up b 0; value_up b 0; match refused b with Some why -> names_map_def why | None -> ()

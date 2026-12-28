(* What is refused, a second time. [Fault] names one thing that is wrong in a file, in the numbers of [Read_laws.Says]. An accepted file has
   none of them, and a refused one has one of the kind that is said. *)
open Window_spec
open File_spec
open Answer_spec
open Read_laws
open Pixel_laws

module Fault = struct
  type fault =
    | Short                       (* fewer than eight numbers *)
    | Unknown_entry
    | No_grid                     (* no row or no column *)
    | Too_large                   (* more than a thousand million pixels *)
    | Bad_argument of int         (* the argument with this number, 1 to 5 *)
    | Bad_length
    | Bad_row of int * int        (* the row, and which of its three numbers *)
    | Bad_value of int * int * int  (* the map, the row and the column *)

  let[@def] between (lo : Bigint.t) (v : Bigint.t) (hi : Bigint.t) = Bigint.( <= ) lo v && Bigint.( <= ) v hi
  let[@def] none_or_one (v : Bigint.t) = Bigint.equal v 0Z || Bigint.equal v 1Z
  (* How many maps an entry has. *)
  let[@def] maps_of (b : bytes) : Bigint.t =
    let e = Says.first b 0 in let is n = Bigint.equal e n in
    if is 206Z || is 210Z || is 213Z then 3Z else if is 212Z || is 218Z then 2Z else if is 182Z || is 207Z || is 209Z || is 216Z || is 217Z then 1Z else 0Z

  (* The argument [k] of the file is one of its values. *)
  let[@def] argument (b : bytes) (k : int) =
    let e = Says.first b 0 in let is n = Bigint.equal e n in let v = Says.first b (k + 2) in let first = Says.first b 3 in let nothing = Bigint.equal v 0Z in
    match k with
    | 1 -> if is 207Z || is 217Z then Bigint.equal v 4Z || Bigint.equal v 8Z else if is 206Z || is 210Z || is 212Z || is 213Z || is 216Z then none_or_one v else nothing
    | 2 -> if is 207Z || is 209Z || is 212Z || is 213Z || is 217Z then none_or_one v
      else if is 206Z then nothing || (Bigint.equal v 1Z && Bigint.equal first 1Z) else if is 216Z then nothing || (Bigint.equal v 1Z && Bigint.equal first 0Z) else nothing
    | 3 -> if is 207Z || is 209Z || is 212Z || is 213Z || is 217Z then none_or_one v else nothing
    | 4 -> if is 207Z || is 217Z then between 1Z v 10_000_000_000_000_000Z else nothing
    | 5 -> if is 207Z || is 209Z then between 1Z v 1_000_000Z else nothing
    | _ -> true

  (* The number [v] may stand in map [m]. *)
  let[@def] value (b : bytes) (m : int) (v : int) =
    let e = Says.first b 0 in let is n = Bigint.equal e n in
    v = -1_000_000 || is 182Z
    || (if is 213Z then (if m = 2 then -3 < v && v < 6 else -1 < v && v < 6)
        else -1 < v && v < (if is 206Z || is 209Z || (is 216Z && not (Bigint.equal (Says.first b 4) 1Z)) then 14 else if is 210Z || is 218Z then 3
          else if is 212Z && m = 0 then (if Bigint.equal (Says.first b 3) 1Z then 4 else 3) else 2))

  let[@def] of_ground (k : int) (v : Bigint.t) = if k = 2 then between 1Z v 100_000_000_000Z else between 1_000Z v 1_000_000Z
  let[@def] length (b : bytes) : Bigint.t =
    let e = Says.first b 0 in let h = Says.first b 1 in let d = Says.first b 2 in
    let ground = if Bigint.equal e 207Z || Bigint.equal e 209Z || Bigint.equal e 217Z then Bigint.mul 24Z h else 0Z in
    Bigint.add (Bigint.add 64Z ground) (Bigint.mul (Bigint.mul 4Z (maps_of b)) (Bigint.mul h d))

  let[@def] on (b : bytes) (r : int) = 0 <= r && Bigint.( < ) (Bigint.of_int r) (Says.first b 1)
  let[@def] in_row (b : bytes) (c : int) = 0 <= c && Bigint.( < ) (Bigint.of_int c) (Says.first b 2)
  let[@def] wrong (b : bytes) (f : fault) =
    if Iarray.length b < 64 then (match f with Short -> true | _ -> false)
    else match f with
      | Short -> false
      | Unknown_entry -> Bigint.equal (maps_of b) 0Z
      | No_grid -> Bigint.( < ) (Says.first b 1) 1Z || Bigint.( < ) (Says.first b 2) 1Z
      | Too_large -> Bigint.( < ) 0Z (Says.first b 1) && Bigint.( < ) 0Z (Says.first b 2) && Bigint.( < ) 1_000_000_000Z (Bigint.mul (Says.first b 1) (Says.first b 2))
      | Bad_argument k -> not (argument b k)
      | Bad_length -> not (Bigint.equal (Bigint.of_int (Iarray.length b)) (length b))
      | Bad_row (r, k) -> (Bigint.equal (Says.first b 0) 207Z || Bigint.equal (Says.first b 0) 209Z || Bigint.equal (Says.first b 0) 217Z)
        && on b r && 0 <= k && k <= 2 && not (of_ground k (Says.row b r k))
      | Bad_value (m, r, c) -> 0 <= m && Bigint.( < ) (Bigint.of_int m) (maps_of b) && on b r && in_row b c && not (value b m (pixel b m r c))
  let[@def] reason (f : fault) : reason = match f with
    | Short -> Length | Bad_length -> Length | Unknown_entry -> Entry | No_grid -> Grid | Too_large -> Grid | Bad_argument _ -> Argument | Bad_row (_, _) -> Row | Bad_value (_, _, _) -> Value
  (* Of several faults that of the lowest number is said. *)
  let[@def] rank (f : fault) = match f with Short -> 0 | Unknown_entry -> 1 | No_grid -> 2 | Too_large -> 2 | Bad_argument _ -> 3 | Bad_length -> 4 | Bad_row (_, _) -> 5 | Bad_value (_, _, _) -> 6
  let[@def] rank_said (b : bytes) (why : reason) = match why with Entry -> 1 | Grid -> 2 | Argument -> 3 | Length -> if Iarray.length b < 64 then 0 else 4 | Row -> 5 | Value -> 6
end
open Fault

(* {1 The parts of the definition in these words} *)

type whole = {b : bytes | 64 <= Iarray.length b}
let (entry_is @ total) (b : whole) : {u : unit | Bigint.of_int (maps (entry b)) = maps_of b && on_ground (entry b) = (Bigint.equal (Says.first b 0) 207Z || Bigint.equal (Says.first b 0) 209Z || Bigint.equal (Says.first b 0) 217Z)
      && (maps (entry b) = 0 || Bigint.of_int (entry b) = Says.first b 0)} =
  heads b 0; maps_of_def b; maps_def (entry b); on_ground_def (entry b)

let (grid_is @ total) (b : whole) : {u : unit | let h = Says.first b 1 in let d = Says.first b 2 in 
      Size.grid_right b = (Bigint.( <= ) 1Z h && Bigint.( <= ) 1Z d && Bigint.( <= ) (Bigint.mul h d) 1_000_000_000Z) && (not (Size.grid_right b) || (Bigint.of_int (rows b) = h && Bigint.of_int (cols b) = d))} =
  heads b 1; heads b 2; Size.grid_right_def b; Size.places_def b; let h = Says.first b 1 in let d = Says.first b 2 in
  if Bigint.( <= ) 1Z h && Bigint.( <= ) 1Z d then begin Window.Grid.inside (Bigint.sub h 1Z) h d; Window.Grid.inside (Bigint.sub d 1Z) d h; Window.Grid.inside 0Z h d end else ()

let (arguments_is @ total) (b : {b : whole | maps (entry b) <> 0}) : {u : unit | arguments_right b = (argument b 1 && argument b 2 && argument b 3 && argument b 4 && argument b 5)} =
  entry_is b; maps_def (entry b); arguments_right_def b; heads b 3; heads b 4; heads b 5; heads b 6; heads b 7;
  argument_def b 1; argument_def b 2; argument_def b 3; argument_def b 4; argument_def b 5;
  yes_no_def (arg b 1); yes_no_def (arg b 2); yes_no_def (arg b 3);
  none_or_one_def (Says.first b 3); none_or_one_def (Says.first b 4); none_or_one_def (Says.first b 5); between_def 1Z (Says.first b 6) 10_000_000_000_000_000Z; between_def 1Z (Says.first b 7) 1_000_000Z

let (length_is @ total) (b : {b : whole | maps (entry b) <> 0 && Size.grid_right b}) : {u : unit | Size.has_length b = Bigint.equal (Bigint.of_int (Iarray.length b)) (length b)} =
  entry_is b; grid_is b; Size.has_length_def b; Size.wanted_def b; Size.rows_bytes_def b; Size.places_def b; length_def b

let (value_is @ total) (b : {b : whole | maps (entry b) <> 0 && arguments_right b}) (m : {m : int | 0 <= m && m < maps (entry b)}) (v : int) :
    {u : unit | allowed (entry b) (arg b 1) (arg b 2) m v = value b m v} =
  entry_is b; heads b 3; heads b 4; maps_def (entry b); arguments_right_def b; yes_no_def (arg b 1); value_def b m v; allowed_def (entry b) (arg b 1) (arg b 2) m v; is_class_def v; is_answer_def v; up_to_def 2 v; up_to_def 3 v; up_to_def 5 v

(* {1 The laws} *)

(* An accepted file has nothing wrong. *)
let (nothing_wrong @ total) (b : accepted) (f : fault) : {u : unit | not (wrong b f)} =
  Program.accepted b; refused_def b; entry_is b; grid_is b; arguments_is b; length_is b; wrong_def b f;
  match f with
  | Bad_argument k -> argument_def b k
  | Bad_row (r, k) -> on_def b r; let v = Says.row b r k in of_ground_def k v; between_def 1Z v 100_000_000_000Z; between_def 1_000Z v 1_000_000Z; if on b r && on_ground (entry b) then ground_is b r else ()
  | Bad_value (m, r, c) -> on_def b r; in_row_def b c; if on b r && in_row b c && 0 <= m && m < maps (entry b) then begin
      pixel_is b m r c; let p = spot (cols b) r c in maps_allowed b (maps (entry b)) m p; value_is b m (cell b m p) end else ()
  | _ -> ()

(* The first number that is wrong in a row, or in a map. *)
let rec (wrong_row @ total) (b : {b : laid | on_ground (entry b)}) (n : {n : int | 0 <= n && n <= rows b && not (rows_right b n)}) : {f : fault | wrong b f && reason f === Row} =
  rows_right_def b n; let r = n - 1 in laid_is b; entry_is b; grid_is b;
  let here = 1_000 <= width b r && width b r <= 1_000_000 && 1_000 <= height b r && height b r <= 1_000_000 && 1 <= area b r && area b r <= 100_000_000_000 in
  if n <= 0 then Short
  else if here then wrong_row b r
  else begin
    let k = if width b r < 1_000 || 1_000_000 < width b r then 0 else if height b r < 1_000 || 1_000_000 < height b r then 1 else 2 in
    let v = Says.row b r k in row_laid b r k; on_def b r; of_ground_def k v; between_def 1Z v 100_000_000_000Z; between_def 1_000Z v 1_000_000Z;
    let f = Bad_row (r, k) in wrong_def b f; reason_def f; f end
[@@decreases let n : int = n in if 0 < n then n else 0]

type ready = {b : laid | arguments_right b}
let rec (wrong_value @ total) (b : ready) (m : {m : int | 0 <= m && m < maps (entry b)}) (n : {n : int | 0 <= n && n <= pixels b && not (map_right b m n)}) : {f : fault | wrong b f && reason f === Value} =
  map_right_def b m n; let p = n - 1 in laid_is b; entry_is b; grid_is b;
  if n <= 0 then Short
  else if allowed (entry b) (arg b 1) (arg b 2) m (cell b m p) then wrong_value b m p
  else begin
    let r = Walk_spec.row (cols b) p in let c = Walk_spec.col (cols b) p in
    Patch.row_of b p; Forest.place_is (cols b) p; Forest.B.placed_def (cols b) r c p; Window.spot_steps (cols b) r c;
    pixel_laid b m r c; value_is b m (cell b m p); on_def b r; in_row_def b c; let f = Bad_value (m, r, c) in wrong_def b f; reason_def f; f end
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (wrong_map @ total) (b : ready) (k : {k : int | 0 <= k && k <= maps (entry b) && not (maps_right b k)}) : {f : fault | wrong b f && reason f === Value} =
  maps_right_def b k; laid_is b; if k <= 0 then Short else if map_right b (k - 1) (pixels b) then wrong_map b (k - 1) else wrong_value b (k - 1) (pixels b)
[@@decreases let k : int = k in if 0 < k then k else 0]

(* A refused file has something wrong of the kind that is said. *)
let (something_wrong @ total) (b : {b : bytes | not (refused b === None)}) : {f : fault | wrong b f && Some (reason f) === refused b} =
  refused_def b;
  let say (f : fault) : {g : fault | g === f && (match f with Short -> reason f === Length | Bad_length -> reason f === Length | Unknown_entry -> reason f === Entry | No_grid -> reason f === Grid | Too_large -> reason f === Grid
      | Bad_argument _ -> reason f === Argument | _ -> true)} = reason_def f; f in
  if Iarray.length b < 64 then (wrong_def b Short; say Short)
  else if maps (entry b) = 0 then (entry_is b; wrong_def b Unknown_entry; say Unknown_entry)
  else if not (Size.grid_right b) then (grid_is b; wrong_def b No_grid; wrong_def b Too_large; if wrong b No_grid then say No_grid else say Too_large)
  else if not (arguments_right b) then begin
    arguments_is b; wrong_def b (Bad_argument 1); wrong_def b (Bad_argument 2); wrong_def b (Bad_argument 3); wrong_def b (Bad_argument 4); wrong_def b (Bad_argument 5);
    if not (argument b 1) then say (Bad_argument 1) else if not (argument b 2) then say (Bad_argument 2) else if not (argument b 3) then say (Bad_argument 3) else if not (argument b 4) then say (Bad_argument 4) else say (Bad_argument 5) end
  else if not (Size.has_length b) then (length_is b; wrong_def b Bad_length; say Bad_length)
  else if on_ground (entry b) && not (rows_right b (rows b)) then (laid_is b; wrong_row b (rows b))
  else (laid_is b; maps_def (entry b); wrong_map b (maps (entry b)))

(* The same of the answer of the program. *)
let (made_told @ total) (b : bytes) (a : {a : answer | right b a}) (f : fault) : {u : unit | match a with Made _ -> not (wrong b f) | Refused _ -> true} = ghost_ (
  right_def b a; match a with Made m -> made_right_def b m; nothing_wrong b f | Refused _ -> ())
let (refused_told @ total) (b : bytes) (why : {w : reason | right b (Refused w)}) : {f : fault | wrong b f && reason f === why} @ ghost = ghost_ (right_def b (Refused why); something_wrong b)

(* The rows of a file are right when none has a fault. *)
let (row_right @ total) (b : {b : laid | on_ground (entry b) && rows_right b (rows b)}) (r : int) (k : int) : {u : unit | not (wrong b (Bad_row (r, k)))} =
  laid_is b; entry_is b; grid_is b; wrong_def b (Bad_row (r, k)); on_def b r;
  if on b r && 0 <= k && k <= 2 then begin
    Patch.area_above b (rows b) r; row_laid b r k; let v = Says.row b r k in of_ground_def k v; between_def 1Z v 100_000_000_000Z; between_def 1_000Z v 1_000_000Z end else ()
(* A refused file has no fault that comes before the one that is said. *)
let (first_told @ total) (b : bytes) (why : {w : reason | right b (Refused w)}) (f : {f : fault | wrong b f}) : {u : unit | rank_said b why <= rank f} = ghost_ (
  right_def b (Refused why); refused_def b; rank_said_def b why; rank_def f; wrong_def b f;
  if 64 <= Iarray.length b then begin
    entry_is b; grid_is b;
    if maps (entry b) <> 0 then begin
      arguments_is b; (match f with Bad_argument k -> argument_def b k | _ -> ());
      if Size.grid_right b then begin
        length_is b;
        (match f with Bad_row (r, k) -> if Size.has_length b && on_ground (entry b) && rows_right b (rows b) then row_right b r k else () | _ -> ()) end else () end else () end else ())

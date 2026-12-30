(* The question `pet of a month` of rule_11.md, section 6, and how a line says it. Definition, and shared by both statements: [pet_words] is the format, and the laws say that
   [pet_in] finds the question of a line exactly when the line is written like this for it. The scale and the flags are those of native/stored_forest. *)
open Bigint
open Word_spec
open Asked_spec

(* Where the pixel is: [Point (x, y, under)], or [Grid (west, north, size, under, column, row)]. *)
type spot = Point of t * t * t | Grid of t * t * t * t * t * t
type block = { first_column : t; first_row : t; width : t; height : t }
(* The first day of an image, how many days it covers, and its stored numbers in the block, row by row from the north-west. *)
type shot = { day : t; span : t; stored : t option list }
(* [way] to [how] are the six numbers that native/images has for a list of windows. [leave] is [short] = leave, [by_days] is [by] = days, and [of_mean] is [what] = mean. *)
type pet =
  { way : t; w2 : t; w3 : t; w4 : t; w5 : t; how : t; spot : spot; block : block; lo : t; hi : t; leave : bool; by_days : bool; of_mean : bool; least : t; scale : scale; shots : shot list }

(* {1 Writing}  The words of a part, and behind them [l]. *)

let[@def] rec many_shots (l : shot list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_shots r
let[@def] rec many_values (l : t option list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_values r
let[@def] rec put_values (n : t option list) (l : word list) : word list = match n with [] -> l | v :: r -> Word v :: put_values r l
let[@def] rec put_shots (n : shot list) (l : word list) : word list = match n with [] -> l | s :: r -> Word (Some s.day) :: Word (Some s.span) :: put_values s.stored (put_shots r l)
let[@def] put_spot (s : spot) (l : word list) : word list =
  match s with
  | Point (x, y, under) -> Word (Some 0Z) :: Word (Some x) :: Word (Some y) :: Word (Some under) :: l
  | Grid (west, north, size, under, column, row) ->
    Word (Some 1Z) :: Word (Some west) :: Word (Some north) :: Word (Some size) :: Word (Some under) :: Word (Some column) :: Word (Some row) :: l
let[@def] put_rest (c : pet) : word list =
  Word (Some c.block.first_column) :: Word (Some c.block.first_row) :: Word (Some c.block.width) :: Word (Some c.block.height) :: Word (Some c.lo) :: Word (Some c.hi)
  :: flag_word c.leave :: flag_word c.by_days :: flag_word c.of_mean :: Word (Some c.least) :: Word (Some c.scale.a) :: Word (Some c.scale.b) :: Word (Some (many_shots c.shots)) :: put_shots c.shots []
(* The words of a question. *)
let[@def] pet_words (c : pet) : word list =
  Word (Some c.way) :: Word (Some c.w2) :: Word (Some c.w3) :: Word (Some c.w4) :: Word (Some c.w5) :: Word (Some c.how) :: put_spot c.spot (put_rest c)
(* An image has one number for each cell of the block, so none when the width or the height is not above 0. A line has room for no other. *)
let[@def] cells_of (b : block) : t = if b.width <= 0Z || b.height <= 0Z then 0Z else b.width * b.height
let[@def] rec are_full (n : t) (l : shot list) : bool = match l with [] -> true | s :: r -> many_values s.stored = n && are_full n r
let[@def] blocks_full (c : pet) : bool = are_full (cells_of c.block) c.shots

(* {1 Reading}  A part, and the words behind it. *)

type got_values = { values_ : t option list; behind_values : word list }
type got_shots = { shots_ : shot list; behind_shots : word list }
type got_spot = { spot_ : spot; behind_spot : word list }
let[@def] rec take_values (n : t) (l : word list) : got_values option =
  if n = 0Z then Some { values_ = []; behind_values = l }
  else match l with Word v :: r -> (match take_values (n - 1Z) r with Some g -> Some { g with values_ = v :: g.values_ } | None -> None) | _ -> None
let[@def] rec take_shots (many : t) (n : t) (l : word list) : got_shots option =
  if n <= 0Z then (if n = 0Z then Some { shots_ = []; behind_shots = l } else None)
  else match l with
    | Word (Some day) :: Word (Some span) :: r ->
      (match take_values many r with
        | Some v -> (match take_shots many (n - 1Z) v.behind_values with Some g -> Some { g with shots_ = { day; span; stored = v.values_ } :: g.shots_ } | None -> None)
        | None -> None)
    | _ -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] spot_in (l : word list) : got_spot option =
  match l with
  | Word (Some k) :: Word (Some x) :: Word (Some y) :: Word (Some z) :: r ->
    if k = 0Z then Some { spot_ = Point (x, y, z); behind_spot = r }
    else if k = 1Z then (match r with Word (Some under) :: Word (Some column) :: Word (Some row) :: r -> Some { spot_ = Grid (x, y, z, under, column, row); behind_spot = r } | _ -> None)
    else None
  | _ -> None
(* The question with the windows and the place of [c], and with the rest from [l]. *)
let[@def] rest_in (c : pet) (l : word list) : pet option =
  match l with
  | Word (Some first_column) :: Word (Some first_row) :: Word (Some width) :: Word (Some height) :: Word (Some lo) :: Word (Some hi) :: e :: d :: m :: Word (Some least) :: Word (Some a) :: Word (Some b) :: Word (Some n) :: r ->
    (match flag_in e, flag_in d, flag_in m with
      | Some leave, Some by_days, Some of_mean ->
        let block = { first_column; first_row; width; height } in
        (match take_shots (cells_of block) n r with
          | Some g -> (match g.behind_shots with [] -> Some { c with block; lo; hi; leave; by_days; of_mean; least; scale = { a; b }; shots = g.shots_ } | _ :: _ -> None)
          | None -> None)
      | _ -> None)
  | _ -> None
(* The question of a line, or none. *)
let[@def] pet_in (l : word list) : pet option =
  match l with
  | Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: r ->
    (match spot_in r with
      | Some s ->
        rest_in { way; w2; w3; w4; w5; how; spot = s.spot_; block = { first_column = 0Z; first_row = 0Z; width = 0Z; height = 0Z }; lo = 0Z; hi = 0Z; leave = false; by_days = false; of_mean = false; least = 0Z;
                  scale = { a = 0Z; b = 0Z }; shots = [] } s.behind_spot
      | None -> None)
  | _ -> None

(* A question from the numbers of its line, why it is refused, and its answer. Definition. README.md has the same as tables. *)
open Bigint
open Land_spec
open Crop_spec

type question =
  | Points of t * shed list * corner list            (* t, the watersheds, the points *)
  | Farms of bool * bool * shape list                (* cut, blank is drop, the records *)
  | Year of t * t * t                                (* start, end, shift *)
  | Crops of t * first * prediction list             (* shift *)
  | Series of t * t                                  (* first, last *)

(* {1 Reading}  Each of these takes [n] things from the front of the numbers, and gives what is left. *)

type corners_read = Corners of corner list * t list | No_corners
let[@def] rec corners_of (n : t) (l : t list) : corners_read =
  if n <= 0Z then (if n = 0Z then Corners ([], l) else No_corners)
  else match l with
    | x :: y :: rest -> (match corners_of (n - 1Z) rest with Corners (r, left) -> Corners ({ x; y } :: r, left) | No_corners -> No_corners)
    | _ -> No_corners
[@@decreases if n < 0Z then 0Z else n]
type rings_read = Rings of part * t list | No_rings
let[@def] rec rings_of (n : t) (l : t list) : rings_read =
  if n <= 0Z then (if n = 0Z then Rings ([], l) else No_rings)
  else match l with
    | [] -> No_rings
    | k :: rest ->
      (match corners_of k rest with
       | No_corners -> No_rings
       | Corners (r, left) -> (match rings_of (n - 1Z) left with Rings (p, left) -> Rings (r :: p, left) | No_rings -> No_rings))
[@@decreases if n < 0Z then 0Z else n]
type parts_read = Parts of shed * t list | No_parts
let[@def] rec parts_of (n : t) (l : t list) : parts_read =
  if n <= 0Z then (if n = 0Z then Parts ([], l) else No_parts)
  else match l with
    | [] -> No_parts
    | k :: rest ->
      (match rings_of k rest with
       | No_rings -> No_parts
       | Rings (p, left) -> (match parts_of (n - 1Z) left with Parts (o, left) -> Parts (p :: o, left) | No_parts -> No_parts))
[@@decreases if n < 0Z then 0Z else n]
type sheds_read = Sheds of shed list * t list | No_sheds
let[@def] rec sheds_of (n : t) (l : t list) : sheds_read =
  if n <= 0Z then (if n = 0Z then Sheds ([], l) else No_sheds)
  else match l with
    | [] -> No_sheds
    | k :: rest ->
      (match parts_of k rest with
       | No_parts -> No_sheds
       | Parts (o, left) -> (match sheds_of (n - 1Z) left with Sheds (w, left) -> Sheds (o :: w, left) | No_sheds -> No_sheds))
[@@decreases if n < 0Z then 0Z else n]

(* To the end of the line. *)
type shapes_read = Shapes of shape list | No_shapes
let[@def] rec shapes_of (n : t) (l : t list) : shapes_read =
  if n <= 0Z then (match l with [] when n = 0Z -> Shapes [] | _ -> No_shapes)
  else match l with
    | farm :: inside :: seen :: sure :: area :: rest -> (match shapes_of (n - 1Z) rest with Shapes r -> Shapes ({ farm; inside; seen; sure; area } :: r) | No_shapes -> No_shapes)
    | _ -> No_shapes
[@@decreases if n < 0Z then 0Z else n]
type predictions_read = Predictions of prediction list | No_predictions
let[@def] rec predictions_of (n : t) (l : t list) : predictions_read =
  if n <= 0Z then (match l with [] when n = 0Z -> Predictions [] | _ -> No_predictions)
  else match l with
    | field :: from :: upto :: c1 :: c2 :: c3 :: s1 :: s2 :: s3 :: rest ->
      (match predictions_of (n - 1Z) rest with Predictions r -> Predictions ({ field; from; upto; c1; c2; c3; s1; s2; s3 } :: r) | No_predictions -> No_predictions)
    | _ -> No_predictions
[@@decreases if n < 0Z then 0Z else n]

(* The first number is the section. Nothing when the numbers are no question. *)
let[@def] read (l : t list) : question option =
  match l with
  | [] -> None
  | section :: l ->
    if section = 2Z then
      (match l with
       | width :: w :: rest ->
         (match sheds_of w rest with Sheds (o, n :: rest) -> (match corners_of n rest with Corners (p, []) -> Some (Points (width, o, p)) | _ -> None) | _ -> None)
       | _ -> None)
    else if section = 3Z then
      (match l with
       | cut :: blank :: n :: rest ->
         if (cut = 0Z || cut = 1Z) && (blank = 0Z || blank = 1Z) then (match shapes_of n rest with Shapes r -> Some (Farms (cut = 1Z, blank = 0Z, r)) | No_shapes -> None) else None
       | _ -> None)
    else if section = 4Z then (match l with [ start; stop; shift ] -> Some (Year (start, stop, shift)) | _ -> None)
    else if section = 5Z then
      (match l with
       | shift :: first :: n :: rest ->
         if first = 0Z || first = 1Z then (match predictions_of n rest with Predictions r -> Some (Crops (shift, (if first = 0Z then Long else Sure), r)) | No_predictions -> None) else None
       | _ -> None)
    else if section = 6Z then (match l with [ first; last ] -> Some (Series (first, last)) | _ -> None)
    else None

(* {1 Refusals}  The first reason that holds, in the order of the rule, and 0 when there is none. *)

let[@def transparent] from_to (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] on_map (c : corner) : bool = from_to (-180_000_000_000_000_000Z) c.x 180_000_000_000_000_000Z && from_to (-90_000_000_000_000_000Z) c.y 90_000_000_000_000_000Z
let[@def] rec corners_right (r : corner list) : bool = match r with [] -> true | c :: rest -> on_map c && corners_right rest
let[@def] rec rings_right (p : part) : bool = match p with [] -> true | r :: rest -> corners_right r && rings_right rest
let[@def] rec parts_right (o : shed) : bool = match o with [] -> true | p :: rest -> rings_right p && parts_right rest
let[@def] rec sheds_right (l : shed list) : bool = match l with [] -> true | o :: rest -> parts_right o && sheds_right rest
let[@def] three_corners (r : ring) : bool = match r with _ :: _ :: _ :: _ -> true | _ -> false
let[@def] rec all_three (p : part) : bool = match p with [] -> true | r :: rest -> three_corners r && all_three rest
let[@def] part_shaped (p : part) : bool = (match p with [] -> false | _ -> true) && all_three p
let[@def] rec all_shaped (o : shed) : bool = match o with [] -> true | p :: rest -> part_shaped p && all_shaped rest
let[@def] shed_shaped (o : shed) : bool = (match o with [] -> false | _ -> true) && all_shaped o
let[@def] rec sheds_shaped (l : shed list) : bool = match l with [] -> true | o :: rest -> shed_shaped o && sheds_shaped rest

let[@def] right_or_missing (low : t) (v : t) (high : t) : bool = v = missing () || from_to low v high
let[@def] rec farms_right (l : shape list) : bool = match l with [] -> true | r :: rest -> from_to 0Z r.farm 1_000_000_000Z && farms_right rest
let[@def] rec insides_right (l : shape list) : bool = match l with [] -> true | r :: rest -> from_to 0Z r.inside 1Z && insides_right rest
let[@def] value_right (r : shape) : bool =
  right_or_missing (-1_000_000_000_000Z) r.seen 1_000_000_000_000Z && right_or_missing 0Z r.sure 1_000_000_000_000_000_000Z && right_or_missing 0Z r.area 1_000_000_000_000_000_000Z
let[@def] rec values_right (l : shape list) : bool = match l with [] -> true | r :: rest -> value_right r && values_right rest

(* From 1 January 1900, 00:00, to 31 December 2099, 23:59:59. *)
let[@def] time_right (v : t) : bool = from_to (-2_208_988_800Z) v 4_102_444_799Z
let[@def] shift_right (v : t) : bool = from_to (-50_400Z) v 50_400Z
let[@def] rec fields_right (l : prediction list) : bool = match l with [] -> true | p :: rest -> from_to 0Z p.field 1_000_000_000Z && fields_right rest
let[@def] rec times_right (l : prediction list) : bool = match l with [] -> true | p :: rest -> time_right p.from && time_right p.upto && times_right rest
let[@def] crop_right (v : t) : bool = from_to 0Z v 1_000_000_000Z
let[@def] rec crops_right (l : prediction list) : bool = match l with [] -> true | p :: rest -> crop_right p.c1 && crop_right p.c2 && crop_right p.c3 && crops_right rest
let[@def] sure_right (v : t) : bool = right_or_missing 0Z v 1_000_000_000_000_000_000Z
let[@def] rec sures_right (l : prediction list) : bool = match l with [] -> true | p :: rest -> sure_right p.s1 && sure_right p.s2 && sure_right p.s3 && sures_right rest
let[@def] day_right (v : t) : bool = from_to (-25_567Z) v 47_481Z

let[@def] refusal (q : question) : t =
  match q with
  | Points (width, l, p) ->
    if not (from_to 0Z width 1_000_000_000_000Z) then 21Z else if (match l with [] -> true | _ -> false) then 22Z
    else if not (sheds_shaped l) then 23Z else if not (sheds_right l) then 24Z else if not (corners_right p) then 25Z else 0Z
  | Farms (_, _, l) -> if not (farms_right l) then 31Z else if not (insides_right l) then 32Z else if not (values_right l) then 33Z else 0Z
  | Year (start, stop, shift) -> if not (time_right start && time_right stop) then 41Z else if not (shift_right shift) then 42Z else 0Z
  | Crops (shift, _, l) ->
    if not (shift_right shift) then 51Z else if not (fields_right l) then 52Z else if not (times_right l) then 53Z else if not (crops_right l) then 54Z else if not (sures_right l) then 55Z else 0Z
  | Series (first, last) -> if not (day_right first && day_right last) then 61Z else 0Z

(* {1 The answer} *)

let[@def] rec kinds (width : t) (l : shed list) (p : corner list) : t list = match p with [] -> [] | c :: rest -> Gap_spec.kind_of width l c :: kinds width l rest
let[@def] rec windows_out (l : window list) (later : t list) : t list = match l with [] -> later | w :: rest -> w.opens :: w.closes :: w.cover :: windows_out rest later
let[@def] answer (q : question) : t list =
  match q with
  | Points (width, l, p) -> kinds width l p
  | Farms (cut, drop, l) -> let i = shape_items cut drop l in before (marks i i 1Z) [ with_more i; without_number cut drop l ]
  | Year (start, stop, shift) -> if start < stop then (let s = season_of shift start stop in [ 1Z; s.year; s.part ]) else [ 0Z ]
  | Crops (shift, first, l) -> lines (prediction_items first shift l) 0Z (no_key ()) []
  | Series (first, last) -> let w = windows first last in amount_of w :: windows_out w (reached first w :: dates w)

(* What is given out for the numbers of a line: 2 when they are no question, a reason of the question, or 0 and the answer. *)
let[@def] reply (l : t list) : t list = match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: answer q

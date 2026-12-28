(* A question from the numbers of its line, why it is refused, and its answer. Definition. README.md has the same as tables. *)
open Bigint
open Figure_spec
open Geometry_spec
open Map_spec

type question =
  | Areas of outline list
  | Pixels of claim * grid * outline list
  | Figures of figure * turn * t * t * member list                      (* times, G, the members *)
  | Stored of half * kind * t * limit * fraction list                   (* scale *)
  | Mask of grid * t * outline                                          (* reach. The grid has 0 rows and columns, as they have no limit here *)
  | Tiles of part_of * t list * tile list                               (* the mask *)

(* {1 Reading}  Each of these takes [n] things from the front of the numbers, and gives what is left. *)

type corners_read = Corners of ring * t list | No_corners
let[@def] rec corners_of (n : t) (l : t list) : corners_read =
  if n <= 0Z then (if n = 0Z then Corners ([], l) else No_corners)
  else match l with
    | x :: y :: rest -> (match corners_of (n - 1Z) rest with Corners (r, left) -> Corners ({ Area_spec.x; y } :: r, left) | No_corners -> No_corners)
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
type parts_read = Parts of outline * t list | No_parts
let[@def] rec parts_of (n : t) (l : t list) : parts_read =
  if n <= 0Z then (if n = 0Z then Parts ([], l) else No_parts)
  else match l with
    | [] -> No_parts
    | k :: rest ->
      (match rings_of k rest with
       | No_rings -> No_parts
       | Rings (p, left) -> (match parts_of (n - 1Z) left with Parts (o, left) -> Parts (p :: o, left) | No_parts -> No_parts))
[@@decreases if n < 0Z then 0Z else n]
type outlines_read = Outlines of outline list * t list | No_outlines
let[@def] rec outlines_of (n : t) (l : t list) : outlines_read =
  if n <= 0Z then (if n = 0Z then Outlines ([], l) else No_outlines)
  else match l with
    | [] -> No_outlines
    | k :: rest ->
      (match parts_of k rest with
       | No_parts -> No_outlines
       | Parts (o, left) -> (match outlines_of (n - 1Z) left with Outlines (w, left) -> Outlines (o :: w, left) | No_outlines -> No_outlines))
[@@decreases if n < 0Z then 0Z else n]

(* A mark and a number: 1 and the value, or 0 and 0 when there is none. *)
type value_read = Value of value | No_value
let[@def] value_of (is_there : t) (v : t) : value_read = if is_there = 1Z then Value (Known v) else if is_there = 0Z && v = 0Z then Value Missing else No_value
(* To the end of the line. With [two] a member has a second value. *)
type members_read = Members of member list | No_members
let[@def] rec members_of (two : bool) (n : t) (l : t list) : members_read =
  if n <= 0Z then (match l with [] when n = 0Z -> Members [] | _ -> No_members)
  else match l with
    | group :: weight :: s :: a :: rest ->
      (match value_of s a with
       | No_value -> No_members
       | Value first ->
         if two then
           (match rest with
            | t :: b :: rest ->
              (match value_of t b with
               | No_value -> No_members
               | Value second -> (match members_of two (n - 1Z) rest with Members m -> Members ({ group; weight; first; second } :: m) | No_members -> No_members))
            | _ -> No_members)
         else (match members_of two (n - 1Z) rest with Members m -> Members ({ group; weight; first; second = Missing } :: m) | No_members -> No_members))
    | _ -> No_members
[@@decreases if n < 0Z then 0Z else n]

(* 1, p and q above 0; or 0, 0 and 1. *)
type fractions_read = Fractions of fraction list | No_fractions
let[@def] rec fractions_of (n : t) (l : t list) : fractions_read =
  if n <= 0Z then (match l with [] when n = 0Z -> Fractions [] | _ -> No_fractions)
  else match l with
    | s :: p :: q :: rest ->
      if (s = 1Z && 0Z < q) || (s = 0Z && p = 0Z && q = 1Z) then
        (match fractions_of (n - 1Z) rest with Fractions f -> Fractions ((if s = 1Z then Over (p, q) else No_number) :: f) | No_fractions -> No_fractions)
      else No_fractions
    | _ -> No_fractions
[@@decreases if n < 0Z then 0Z else n]

type numbers_read = Numbers of t list * t list | No_numbers
let[@def] rec numbers_of (n : t) (l : t list) : numbers_read =
  if n <= 0Z then (if n = 0Z then Numbers ([], l) else No_numbers)
  else match l with [] -> No_numbers | v :: rest -> (match numbers_of (n - 1Z) rest with Numbers (r, left) -> Numbers (v :: r, left) | No_numbers -> No_numbers)
[@@decreases if n < 0Z then 0Z else n]
type tiles_read = Read of tile list | No_tiles
let[@def] rec tiles_of (n : t) (l : t list) : tiles_read =
  if n <= 0Z then (match l with [] when n = 0Z -> Read [] | _ -> No_tiles)
  else match l with
    | h :: v :: made :: high :: wide :: rest ->
      if high < 0Z || wide < 0Z then No_tiles
      else
        (match numbers_of (high * wide) rest with
         | No_numbers -> No_tiles
         | Numbers (values, left) -> (match tiles_of (n - 1Z) left with Read k -> Read ({ h; v; made; high; wide; values } :: k) | No_tiles -> No_tiles))
    | _ -> No_tiles
[@@decreases if n < 0Z then 0Z else n]

(* The first number says which question it is. Nothing when the numbers are no question. *)
let[@def] read (l : t list) : question option =
  match l with
  | [] -> None
  | kind :: l ->
    if kind = 1Z then (match l with w :: rest -> (match outlines_of w rest with Outlines (o, []) -> Some (Areas o) | _ -> None) | _ -> None)
    else if kind = 2Z then
      (match l with
       | claim :: side :: x0 :: y0 :: down :: across :: w :: rest ->
         if claim = 0Z || claim = 1Z then
           (match outlines_of w rest with Outlines (o, []) -> Some (Pixels ((if claim = 0Z then Each else Last), { x0; y0; side; down; across }, o)) | _ -> None)
         else None
       | _ -> None)
    else if kind = 3Z then
      (match l with
       | figure :: turn :: times :: groups :: n :: rest ->
         if 1Z <= figure && figure <= 3Z && 0Z <= turn && turn <= 2Z then
           (match members_of (figure = 2Z) n rest with
            | Members m ->
              Some (Figures ((if figure = 1Z then Mean else if figure = 2Z then Ratio else Median), (if turn = 0Z then Nearest else if turn = 1Z then Down else Figure_spec.Up), times, groups, m))
            | No_members -> None)
         else None
       | _ -> None)
    else if kind = 4Z then
      (match l with
       | half :: kind :: scale :: limit :: a :: b :: n :: rest ->
         if (half = 0Z || half = 1Z) && (kind = 0Z || kind = 1Z) && ((limit = 0Z && a = 0Z && b = 1Z) || ((limit = 1Z || limit = 2Z) && 0Z < b)) then
           (match fractions_of n rest with
            | Fractions f ->
              Some (Stored ((if half = 0Z then Even else Upward), (if kind = 0Z then Int16 else Uint16), scale, (if limit = 0Z then No_limit else if limit = 1Z then Below (a, b) else Upto (a, b)), f))
            | No_fractions -> None)
         else None
       | _ -> None)
    else if kind = 5Z then
      (match l with
       | side :: x0 :: y0 :: reach :: p :: rest -> (match parts_of p rest with Parts (o, []) -> Some (Mask ({ x0; y0; side; down = 0Z; across = 0Z }, reach, o)) | _ -> None)
       | _ -> None)
    else if kind = 6Z then
      (match l with
       | size :: rows_ :: cols_ :: row0 :: col0 :: gap :: m :: rest ->
         (match numbers_of m rest with
          | Numbers (mask, n :: rest) -> (match tiles_of n rest with Read k -> Some (Tiles ({ size; rows_; cols_; row0; col0; gap }, mask, k)) | No_tiles -> None)
          | _ -> None)
       | _ -> None)
    else None

(* {1 Refusals}  The first reason that holds, in the order of the rule, and 0 when there is none. *)

let[@def transparent] from_to (low : t) (v : t) (high : t) : bool = low <= v && v <= high
let[@def] position (v : t) : bool = from_to (-100_000_000_000_000_000_000_000Z) v 100_000_000_000_000_000_000_000Z
let[@def] rec corners_right (r : ring) : bool = match r with [] -> true | c :: rest -> position c.Area_spec.x && position c.Area_spec.y && corners_right rest
let[@def] rec rings_right (p : part) : bool = match p with [] -> true | r :: rest -> corners_right r && rings_right rest
let[@def] rec parts_right (o : outline) : bool = match o with [] -> true | p :: rest -> rings_right p && parts_right rest
let[@def] rec outlines_right (l : outline list) : bool = match l with [] -> true | o :: rest -> parts_right o && outlines_right rest
let[@def] rec how_many (l : outline list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + how_many rest
let[@def] side_right (g : grid) : bool = from_to 2Z g.side 100_000_000_000_000_000_000Z && g.side mod 2Z = 0Z && position g.x0 && position g.y0
let[@def] rec cornerless (p : part) : bool = match p with [] -> true | r :: rest -> (match r with [] -> true | _ -> false) && cornerless rest
let[@def] rec empty (o : outline) : bool = match o with [] -> true | p :: rest -> cornerless p && empty rest

let[@def] rec members (l : member list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + members rest
let[@def] rec groups_right (last : t) (l : member list) : bool = match l with [] -> true | m :: rest -> from_to 1Z m.group last && groups_right last rest
let[@def] rec weights_right (l : member list) : bool = match l with [] -> true | m :: rest -> from_to 1Z m.weight 1_000_000Z && weights_right rest
let[@def] value_right (v : value) : bool = match v with Missing -> true | Known v -> from_to (-1_000_000_000_000Z) v 1_000_000_000_000Z
let[@def] rec values_right (l : member list) : bool = match l with [] -> true | m :: rest -> value_right m.first && value_right m.second && values_right rest

let[@def] rec bits (l : t list) : bool = match l with [] -> true | v :: rest -> (v = 0Z || v = 1Z) && bits rest
let[@def] small (v : t) : bool = from_to (-2_147_483_648Z) v 2_147_483_647Z
let[@def] rec all_small (l : t list) : bool = match l with [] -> true | v :: rest -> small v && all_small rest
let[@def] far (v : t) : bool = from_to (-1_000_000_000_000_000_000Z) v 1_000_000_000_000_000_000Z
let[@def] rec tiles_right (size : t) (l : tile list) : bool =
  match l with [] -> true | k :: rest -> k.high = size && k.wide = size && far k.h && far k.v && far k.made && all_small k.values && tiles_right size rest

let[@def] refusal (q : question) : t =
  match q with
  | Areas l -> if not (outlines_right l) then 10Z else if not (from_to 1Z (how_many l) 1_000_000Z) then 11Z else 0Z
  | Pixels (_, g, l) ->
    if not (side_right g && from_to 1Z g.down 100_000Z && from_to 1Z g.across 100_000Z) then 20Z
    else if not (outlines_right l) then 21Z else if not (from_to 1Z (how_many l) 1_000_000Z) then 22Z else 0Z
  | Figures (_, _, times, groups, l) ->
    if 10_000_000Z < members l || not (from_to 1Z groups 1_000_000Z) then 30Z
    else if not (groups_right groups l) then 31Z else if not (weights_right l) then 32Z else if not (values_right l) then 33Z
    else if not (from_to 1Z times 1_000_000Z) then 34Z else 0Z
  | Stored (_, _, scale, _, _) -> if not (from_to 1Z scale 1_000_000Z) then 40Z else 0Z
  | Mask (g, reach, o) ->
    if not (side_right g) then 50Z else if not (parts_right o) then 51Z else if not (from_to 0Z reach 100_000_000_000_000_000_000Z) then 52Z
    else if empty o then 53Z
    else (let e = extent g.x0 g.y0 g.side reach o in if 100_000Z < e.rows || 100_000Z < e.cols then 54Z else 0Z)
  | Tiles (p, mask, l) ->
    if not (from_to 1Z p.size 10_000Z && from_to 1Z p.rows_ 100_000Z && from_to 1Z p.cols_ 100_000Z && from_to (-1_000_000_000Z) p.row0 1_000_000_000Z && from_to (-1_000_000_000Z) p.col0 1_000_000_000Z) then 60Z
    else if length mask <> p.rows_ * p.cols_ || not (bits mask) then 61Z else if not (small p.gap && tiles_right p.size l) then 62Z else 0Z

(* {1 The answer} *)

let[@def] rec values_out (l : value list) : t list = match l with [] -> [] | v :: rest -> (match v with Missing -> 0Z :: 0Z :: values_out rest | Known k -> 1Z :: k :: values_out rest)
let[@def] word_out (w : word) : t = match w with Was_missing -> 0Z | Low -> 1Z | High -> 2Z | Kept -> 3Z
(* The stored number, the word, whether it is moved, and what is read back, over [scale]. *)
let[@def] rec stored_out (kind : kind) (scale : t) (l : stored list) : t list =
  match l with
  | [] -> []
  | s :: rest -> s.number :: word_out s.word :: one_if s.moved :: (match read_back kind scale s.number with No_number -> 0Z :: 0Z :: stored_out kind scale rest | Over (p, _) -> 1Z :: p :: stored_out kind scale rest)

let[@def] answer (q : question) : t list =
  match q with
  | Areas l -> areas l
  | Pixels (claim, g, l) -> watersheds claim g l
  | Figures (figure, turn, times, groups, l) -> values_out (figures figure turn times l 1Z groups)
  | Stored (half, kind, scale, limit, l) -> stored_out kind scale (store_all half kind scale limit l)
  | Mask (g, reach, o) -> let e = extent g.x0 g.y0 g.side reach o in e.row :: e.col :: e.rows :: e.cols :: mask g e reach o 0Z
  | Tiles (p, mask, l) -> let m = missing p mask l in append (picture p mask l 0Z) (length m / 2Z :: m)

(* What is given out for a line: 1 when it has a word that is no whole number, 2 when its numbers are no question, a reason of the question, or 0 and the
   answer. *)
let[@def] reply (l : t list option) : t list =
  match l with
  | None -> [ 1Z ]
  | Some l -> (match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: answer q)

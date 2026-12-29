(* "The trees as text" in section 3 of rule_8.md: which list of nodes the stored text of a tree says. Definition, and also the code.

   A text is a list of characters, each as its number: 10 is the newline, 32 the blank. A text has a line for each node, and a node stands before all that is
   below it. So the lines are read from the last to the first, and what is below a node has then been read before the node. *)
open Asked_spec

type signs = int list

let[@def] rec same_text (v : signs) (w : signs) : bool = match v, w with [], [] -> true | c :: v, d :: w -> c = d && same_text v w | _ -> false

(* Whether a character is this one, whether it is a digit, and which. *)
let[@def] is (c : int) (d : int) : bool = c = d
let[@def] is_numeral (c : int) : bool = 48 <= c && c <= 57
let[@def] numeral (c : int) : Bigint.t = Bigint.of_int (c - 48)

(* {1 Pieces} *)

(* The pieces of [w] between the characters [c], the last one first. [word] is the piece so far from its last character on, and [front] are the pieces before it. *)
let[@def] rec cut_on (c : int) (word : signs) (front : signs list) (w : signs) : signs list =
  match w with [] -> onto word [] :: front | d :: r -> if d = c then cut_on c [] (onto word [] :: front) r else cut_on c (d :: word) front r

(* {1 Numbers} *)

open Bigint

let[@def] rec tens (p : t) : t = if p <= 0Z then 1Z else 10Z * tens (p - 1Z)
[@@decreases if p <= 0Z then 0Z else p]
(* A number with [v] in front and [p] places left after its point, in units of the last place. A point is 46. *)
let[@def] rec behind_point (p : t) (v : t) (w : signs) : t option =
  match w with [] -> Some (v * tens p) | c :: r -> if is_numeral c && 0Z < p then behind_point (p - 1Z) (10Z * v + numeral c) r else None
let[@def] rec before_point (p : t) (v : t) (w : signs) : t option =
  match w with
  | [] -> Some (v * tens p)
  | c :: r -> if is_numeral c then before_point p (10Z * v + numeral c) r else if is c 46 then (match r with [] -> None | _ :: _ -> behind_point p v r) else None
let[@def] starts_with_digit (w : signs) : bool = match w with [] -> false | c :: _ -> is_numeral c
let[@def] unsigned (p : t) (w : signs) : t option = if starts_with_digit w then before_point p 0Z w else None
(* The number of the word [w] in units of its [p]th place after the point, or none when it is no number or has more places. A minus is 45. *)
let[@def] decimal (p : t) (w : signs) : t option =
  match w with [] -> None | c :: r -> if is c 45 then (match unsigned p r with Some v -> Some (0Z - v) | None -> None) else unsigned p w

(* A number that is not used: digits, one at least, and at most one point among them. [seen] says that there was a digit, and [point] a point. *)
let[@def] rec loose_from (seen : bool) (point : bool) (w : signs) : bool =
  match w with [] -> seen | c :: r -> if is_numeral c then loose_from true point r else is c 46 && not point && loose_from seen true r
let[@def] is_loose (w : signs) : bool = loose_from false false w
let[@def] is_loose_signed (w : signs) : bool = match w with [] -> false | c :: r -> if is c 45 then is_loose r else is_loose w
(* The number in brackets, 40 and 41. The brackets are taken off from both ends, and digits and a point are the same from behind. *)
let[@def] is_bracketed (w : signs) : bool = match w with [] -> false | c :: r -> is c 40 && (match onto r [] with [] -> false | d :: m -> is d 41 && is_loose m)

(* The number of a node, with the bracket behind it: digits, of which the first is not 0. *)
let[@def] rec number_from (v : t) (w : signs) : t option =
  match w with [] -> None | c :: r -> if is_numeral c then number_from (10Z * v + numeral c) r else if is c 41 then (match r with [] -> Some v | _ :: _ -> None) else None
let[@def] number_of (w : signs) : t option = match w with [] -> None | c :: r -> if is_numeral c && not (is c 48) then number_from (numeral c) r else None

(* {1 Names} *)

(* The names of the features 0 to 25 in their order: MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst
   AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst SoilTMP0_10cm_inst Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst. *)
let[@def] names (u : unit) : signs list =
  [ [ 77; 83; 65; 86; 73 ];
    [ 78; 68; 77; 73 ];
    [ 78; 68; 86; 73 ];
    [ 78; 68; 87; 73 ];
    [ 83; 65; 86; 73 ];
    [ 78; 68; 66; 73 ];
    [ 78; 68; 73; 73; 66; 55 ];
    [ 65; 108; 98; 101; 100; 111 ];
    [ 76; 83; 84 ];
    [ 82; 97; 105; 110; 102; 95; 116; 97; 118; 103 ];
    [ 82; 111; 111; 116; 77; 111; 105; 115; 116; 95; 105; 110; 115; 116 ];
    [ 83; 111; 105; 108; 77; 111; 105; 48; 95; 49; 48; 99; 109; 95; 105; 110; 115; 116 ];
    [ 67; 97; 110; 111; 112; 73; 110; 116; 95; 105; 110; 115; 116 ];
    [ 65; 118; 103; 83; 117; 114; 102; 84; 95; 105; 110; 115; 116 ];
    [ 81; 97; 105; 114; 95; 102; 95; 105; 110; 115; 116 ];
    [ 87; 105; 110; 100; 95; 102; 95; 105; 110; 115; 116 ];
    [ 80; 115; 117; 114; 102; 95; 102; 95; 105; 110; 115; 116 ];
    [ 83; 111; 105; 108; 84; 77; 80; 48; 95; 49; 48; 99; 109; 95; 105; 110; 115; 116 ];
    [ 81; 115; 98; 95; 97; 99; 99 ];
    [ 83; 119; 110; 101; 116; 95; 116; 97; 118; 103 ];
    [ 76; 119; 110; 101; 116; 95; 116; 97; 118; 103 ];
    [ 81; 103; 95; 116; 97; 118; 103 ];
    [ 81; 104; 95; 116; 97; 118; 103 ];
    [ 81; 108; 101; 95; 116; 97; 118; 103 ];
    [ 83; 87; 100; 111; 119; 110; 95; 102; 95; 116; 97; 118; 103 ];
    [ 84; 97; 105; 114; 95; 102; 95; 105; 110; 115; 116 ] ]
let[@def] rec place_among (k : t) (l : signs list) (w : signs) : t option = match l with [] -> None | v :: r -> if same_text v w then Some k else place_among (k + 1Z) r w
(* No blank and no newline. *)
let[@def] rec is_word (w : signs) : bool = match w with [] -> true | c :: r -> not (is c 32) && not (is c 10) && is_word r
let[@def] feature_of (w : signs) : t option = if is_word w then place_among 0Z (names ()) w else None

(* {1 Lines} *)

(* The question that leads to a node: the name of the feature, and the limit as it is written. *)
type asked = { name : signs; bound : signs }
(* The root has the number I in brackets in place of a question. *)
type side = Root of signs | Upto of asked | Above of asked
(* A line: the blanks in front, the number of the node, its question, N, E and V as they are written, and whether there is a star. *)
type row = { gap : t; number : t; side : side; count : signs; spread : signs; value : signs; star : bool }

(* The number of the empty pieces [l], and [k]. *)
let[@def] rec empty_from (k : t) (l : signs list) : t option = match l with [] -> Some k | w :: r -> (match w with [] -> empty_from (k + 1Z) r | _ :: _ -> None)
let[@def] is_asked (a : asked) : bool = (match feature_of a.name with Some _ -> true | None -> false) && (match decimal 9Z a.bound with Some _ -> true | None -> false)
let[@def] is_value (star : bool) (w : signs) : bool = if star then (match decimal 6Z w with Some _ -> true | None -> false) else is_loose_signed w
(* The line with these parts. [k] is the piece with the number of the node, and [l] are the pieces in front of it. *)
let[@def] row_with (star : bool) (side : side) (value : signs) (spread : signs) (count : signs) (k : signs) (l : signs list) : row option =
  if is_value star value && is_loose spread && is_loose count then
    (match number_of k, empty_from 0Z l with Some number, Some gap -> Some { gap; number; side; count; spread; value; star } | _ -> None)
  else None
(* The line whose pieces before the star are [l], the last one first. The word root is 114 111 111 116, and <= is 60 61. *)
let[@def] row_before (star : bool) (l : signs list) : row option =
  match l with
  | i :: value :: spread :: count :: r when is_bracketed i -> (match r with [ 114; 111; 111; 116 ] :: k :: l -> row_with star (Root i) value spread count k l | _ -> None)
  | value :: spread :: count :: bound :: sign :: name :: k :: l ->
    if is_asked { name; bound } then
      (match sign with [ 60; 61 ] -> row_with star (Upto { name; bound }) value spread count k l | [ 62 ] -> row_with star (Above { name; bound }) value spread count k l | _ -> None)
    else None
  | _ -> None
(* A star is 42. *)
let[@def] row_in (l : signs list) : row option = match l with [ 42 ] :: r -> row_before true r | _ -> row_before false l

(* {1 The tree} *)

(* A node whose line has been read together with all lines below it, and its place in the list of nodes. *)
type stub = { place : t; row : row }
(* The split of the line [r] with the two nodes [a] and [b] below it: they have the numbers 2k and 2k + 1, two blanks more in front, and one question. *)
let[@def] split_of (r : row) (a : stub) (b : stub) : node option =
  let u = a.row in let v = b.row in
  if u.number = 2Z * r.number && v.number = 2Z * r.number + 1Z && u.gap = r.gap + 2Z && v.gap = r.gap + 2Z then
    (match u.side, v.side with
      | Upto x, Above y ->
        if same_text x.name y.name && same_text x.bound y.bound then
          (match feature_of x.name, decimal 9Z x.bound with Some feature, Some limit -> Some (Split { feature; limit; at_most = a.place; beyond = b.place }) | _ -> None)
        else None
      | _ -> None)
  else None
let[@def] is_top (r : row) : bool = r.number = 1Z && r.gap = 0Z && (match r.side with Root _ -> true | Upto _ | Above _ -> false)
(* [lines] are left, the last one first, and [i] is the place of the next. [open_] are the nodes that no split read so far has below it, and [nodes] the list so far. *)
let[@def] rec nodes_from (i : t) (open_ : stub list) (nodes : node list) (lines : signs list) : node list option =
  match lines with
  | [] -> (match open_ with [ s ] -> if is_top s.row then Some nodes else None | _ -> None)
  | w :: later ->
    (match row_in (cut_on 32 [] [] w) with
      | None -> None
      | Some r ->
        if r.star then (match decimal 6Z r.value with Some v -> nodes_from (i - 1Z) ({ place = i; row = r } :: open_) (Leaf v :: nodes) later | None -> None)
        else
          (match open_ with
            | a :: b :: rest -> (match split_of r a b with Some n -> nodes_from (i - 1Z) ({ place = i; row = r } :: rest) (n :: nodes) later | None -> None)
            | _ -> None))
(* The nodes that a text says, or none. A newline ends each line, so the piece after the last newline is empty. *)
let[@def] nodes_said (w : signs) : node list option = match cut_on 10 [] [] w with [] :: lines -> nodes_from (many lines - 1Z) [] [] lines | _ -> None

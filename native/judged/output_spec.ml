(* What is written: the bytes of OUT and the characters of the page. Definition. *)
open Input_spec
open Rule_spec

(* {1 OUT}  The map of numbers and then the map of both periods, with four bytes for each pixel. *)

let[@def] low (v : int) = Int.Refined.rem v 256
let[@def] rest (v : int) = Int.Refined.div v 256
(* The four bytes of a number, the lowest first. *)
let[@def] four (v : int) : int list =
  let v = if v < 0 then v + 4_294_967_296 else v in
  [low v; low (rest v); low (rest (rest v)); low (rest (rest (rest v)))]
(* Number [i] of OUT. *)
let[@def] item (b : bytes) (i : int) = if i < pixels b then number_at b i else code_at b (i - pixels b)
let[@def] rec items_from (b : bytes) (i : int) : int list = if 0 <= i && i < 2 * pixels b then Words.append (four (item b i)) (items_from b (i + 1)) else []
[@@decreases let i : int = i in let n : int = 2 * pixels b in if 0 <= i && i < n then n - i else 0]
let[@def] out (b : bytes) : int list = match refused b with Some _ -> [] | None -> items_from b 0

(* {1 The page}  A line is a word and then numbers, with a blank before each. *)

type word = Side | Found | Kept | Cell | Residual | Unjudged | Eligible | Observed | Predicted | Difference | Error | Observed_share | Predicted_share
type line = { word : word; numbers : Bigint.t list }

(* As the codes of the characters. *)
let[@def] name (w : word) : int list =
  match w with
  | Side -> [115; 105; 100; 101]  (* side *)
  | Found -> [102; 111; 117; 110; 100]  (* found *)
  | Kept -> [107; 101; 112; 116]  (* kept *)
  | Cell -> [99; 101; 108; 108]  (* cell *)
  | Residual -> [114; 101; 115; 105; 100; 117; 97; 108]  (* residual *)
  | Unjudged -> [117; 110; 106; 117; 100; 103; 101; 100]  (* unjudged *)
  | Eligible -> [101; 108; 105; 103; 105; 98; 108; 101]  (* eligible *)
  | Observed -> [111; 98; 115; 101; 114; 118; 101; 100]  (* observed *)
  | Predicted -> [112; 114; 101; 100; 105; 99; 116; 101; 100]  (* predicted *)
  | Difference -> [100; 105; 102; 102; 101; 114; 101; 110; 99; 101]  (* difference *)
  | Error -> [101; 114; 114; 111; 114]  (* error *)
  | Observed_share -> [111; 98; 115; 101; 114; 118; 101; 100; 95; 115; 104; 97; 114; 101]  (* observed_share *)
  | Predicted_share -> [112; 114; 101; 100; 105; 99; 116; 101; 100; 95; 115; 104; 97; 114; 101]  (* predicted_share *)
(* [after] follows the line. *)
let[@def] rec numbers_text (l : Bigint.t list) (after : int list) : int list = match l with [] -> 10 :: after | v :: later -> 32 :: Digits.written v (numbers_text later after)
let[@def] line_text (l : line) (after : int list) : int list = Words.append (name l.word) (numbers_text l.numbers after)
let[@def] rec text (l : line list) : int list = match l with [] -> [] | x :: later -> line_text x (text later)

let[@def] one (word : word) (v : int) : line = { word; numbers = [Bigint.of_int v] }
(* Section 3: number, a, b and size of a cell. *)
let[@def] cell_line (b : bytes) (c : int) : line =
  { word = Cell; numbers = [Bigint.of_int (number b c); Bigint.of_int (Place.row (across b) c); Bigint.of_int (Place.col (across b) c); Bigint.of_int (size b c)] }
(* Section 4: its number, [counted], [actual], [predicted] and [residual]. *)
let[@def] residual_line (b : bytes) (c : int) : line =
  { word = Residual; numbers = [Bigint.of_int (number b c); Bigint.of_int (sum b (Counted c)); Bigint.of_int (area (sum b (Lost c))); Bigint.of_int (sum b (Expected c));
      Bigint.of_int (sum b (Expected c) - area (sum b (Lost c)))] }

(* The lines that are left, from a place in the page on. *)
type place = Head of int | Cells of int | Residuals of int | District of int | End
let[@def] head_line (b : bytes) (k : int) : line = if k = 0 then one Side (side b) else if k = 1 then one Found (found b (cells b)) else one Kept (kept_in b (cells b))
let[@def] district_line (b : bytes) (k : int) : line =
  if k = 0 then one Unjudged (sum b Rule_spec.Unjudged) else if k = 1 then one Eligible (area (sum b Rule_spec.Eligible)) else if k = 2 then one Observed (area (sum b Seen))
  else if k = 3 then one Predicted (sum b Rule_spec.Predicted) else if k = 4 then one Difference (difference b) else if k = 5 then { word = Error; numbers = [error b] }
  else if k = 6 then { word = Observed_share; numbers = [observed_share b] } else { word = Predicted_share; numbers = [predicted_share b] }
let[@def] rec district_from (b : bytes) (k : int) : line list = if 0 <= k && k < 8 then district_line b k :: district_from b (k + 1) else []
[@@decreases let k : int = k in if 0 <= k && k < 8 then 8 - k else 0]
let[@def] rec residuals_from (b : bytes) (c : int) : line list =
  if 0 <= c && c < cells b then (let later : line list = residuals_from b (c + 1) in if kept b c then residual_line b c :: later else later) else district_from b 0
[@@decreases let c : int = c in let n : int = cells b in if 0 <= c && c < n then n - c else 0]
let[@def] rec cells_from (b : bytes) (c : int) : line list =
  if 0 <= c && c < cells b then (let later : line list = cells_from b (c + 1) in if kept b c then cell_line b c :: later else later) else residuals_from b 0
[@@decreases let c : int = c in let n : int = cells b in if 0 <= c && c < n then n - c else 0]
let[@def] rec head_from (b : bytes) (k : int) : line list = if 0 <= k && k < 3 then head_line b k :: head_from b (k + 1) else cells_from b 0
[@@decreases let k : int = k in if 0 <= k && k < 3 then 3 - k else 0]

(* The names of the maps, and the line of a refusal. *)
let[@def] map_name (m : int) : int list =
  if m = 0 then [105; 110; 115; 105; 100; 101]  (* inside *) else if m = 1 then [102; 105; 114; 115; 116]  (* first *) else if m = 2 then [115; 116; 97; 114; 116]  (* start *)
  else if m = 3 then [101; 97; 114; 108; 121]  (* early *) else if m = 4 then [108; 97; 116; 101]  (* late *) else [100; 101; 110; 115; 105; 116; 121]  (* density *)
let[@def] reason_name (why : reason) : int list =
  match why with
  | Length -> [108; 101; 110; 103; 116; 104]  (* length *)
  | Rows -> [114; 111; 119; 115]  (* rows *)
  | Columns -> [99; 111; 108; 117; 109; 110; 115]  (* columns *)
  | Pixels -> [112; 105; 120; 101; 108; 115]  (* pixels *)
  | Period -> [112; 101; 114; 105; 111; 100]  (* period *)
  | Hectares -> [104; 101; 99; 116; 97; 114; 101; 115]  (* hectares *)
  | Whole -> [119; 104; 111; 108; 101]  (* whole *)
  | Size m -> Words.append [115; 105; 122; 101; 32]  (* size *) (map_name m)
  | Value m -> Words.append [118; 97; 108; 117; 101; 32]  (* value *) (map_name m)
let[@def] refusal (why : reason) : int list = Words.append [114; 101; 102; 117; 115; 101; 100; 32]  (* refused *) (Words.append (reason_name why) [10])

let[@def] page (b : bytes) : int list = match refused b with Some why -> refusal why | None -> text (head_from b 0)

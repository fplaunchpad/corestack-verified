(* The numbers of the input and of the output, and what they stand for. Definition only.

   The input is an array of numbers, its words. Pixels follow one another in it. A row is its length and then
   its numbers. A pixel is 9 numbers, the row of the season, the number of years, and the years. A year is 8
   rows and the class of land. The characters of the numbers are in digits.ml. *)
open Values
open Spelled
open Water_spec

(* {1 Where a pixel ends}  -1 when the words are too few or a length is no length. *)

let[@def] year_end (w : words @ immutable total) (k : int) =
  let e = row_end w (row_end w (row_end w (row_end w (row_end w (row_end w (row_end w (row_end w k))))))) in
  if there w e then e + 1 else -1

let[@def] rec years_end (w : words @ immutable total) (n : int) (k : int) =
  if n <= 0 then k else if year_end w k < 0 then -1 else years_end w (n - 1) (year_end w k)
[@@decreases let n : int = n in if 0 < n then n else 0]

let[@def] input_end (w : words @ immutable total) (k : int) =
  if 0 <= k && k < Iarray.length w && 9 < Iarray.length w - k then
    let s = row_end w (k + 9) in
    if there w s && 0 <= item w s then years_end w (item w s) (s + 1) else -1
  else -1

(* {1 What a pixel says} *)

let[@def] spells_year (w : words @ immutable total) (k : int) (y : year) =
  let k1 = row_end w k in let k2 = row_end w k1 in let k3 = row_end w k2 in let k4 = row_end w k3 in
  let k5 = row_end w k4 in let k6 = row_end w k5 in let k7 = row_end w k6 in let k8 = row_end w k7 in
  row_is w k y.aet && row_is w k1 y.pet && row_is w k2 y.ndvi && row_is w k3 y.sun && row_is w k4 y.warm
  && row_is w k5 y.cold && row_is w k6 y.damp && row_is w k7 y.press && item w k8 = y.kind

let[@def] rec spell_years (w : words @ immutable total) (n : int) (k : int) (l : year list) =
  match l with [] -> n = 0 | y :: later -> 0 < n && spells_year w k y && spell_years w (n - 1) (year_end w k) later

(* The words from [k] up to and without [e]. *)
let[@def] rec are_words (w : words @ immutable total) (k : int) (e : int) (l : int list) =
  match l with [] -> k = e | v :: later -> k < e && item w k = v && are_words w (k + 1) e later

let[@def] is_input (w : words @ immutable total) (k : int) (i : input) =
  let a = i.given in
  let s = row_end w (k + 9) in
  i.first = item w k && a.again = item w (k + 1) && a.plain = item w (k + 2) && a.months = item w (k + 3) && a.least = item w (k + 4)
  && a.limit = item w (k + 5) && a.dry = item w (k + 6) && a.need = item w (k + 7) && a.blank = item w (k + 8)
  && are_words w (k + 10) s a.season && spell_years w (item w s) (s + 1) i.years

(* {1 The lines of the output} *)

type line = { name : string; numbers : int list }

let[@def] rec places (a : row @ immutable total) (n : int) (k : int) = if k < n then item a k :: places a n (k + 1) else []
[@@decreases let k : int = k in let n : int = n in if k < n then Bigint.sub (Bigint.of_int n) (Bigint.of_int k) else 0Z]

let[@def] rec year_lines (year : int) (l : year_result list) : line list =
  match l with
  | [] -> []
  | r :: later ->
    { name = "year"; numbers = [year] } :: { name = "aet"; numbers = [r.aet_total] } :: { name = "pet"; numbers = [r.pet_total] }
    :: { name = "g"; numbers = places r.g14 14 0 }
    :: { name = "gpp"; numbers = places r.gpp12 12 0 } :: { name = "mai"; numbers = places r.mai12 12 0 }
    :: { name = "rwdi"; numbers = places r.rwdi12 12 0 } :: { name = "wue"; numbers = places r.wue12 12 0 }
    :: { name = "gpp_mean"; numbers = [r.gpp_mean] } :: { name = "mai_mean"; numbers = [r.mai_mean] }
    :: { name = "rwdi_mean"; numbers = [r.rwdi_mean] } :: { name = "wue_mean"; numbers = [r.wue_mean] }
    :: year_lines (year + 1) later

(* The lines of pixel [number], whose first year is [first]. *)
let[@def] lines (number : int) (first : int) (r : answer option) : line list =
  { name = "pixel"; numbers = [number] } :: (match r with
    | None -> [{ name = "refused"; numbers = [] }]
    | Some r -> { name = "return_period"; numbers = [r.return_period] } :: { name = "intensity"; numbers = [r.drought_intensity] } :: year_lines first r.all)

(* What goes to standard error when not all pixels of the text have a page. *)
let[@def] notice (whole : bool) (stop : int) (all : int) : line list =
  if whole then [] else [{ name = "the input ends or is no pixel; numbers used, and numbers in the text:"; numbers = [stop; all] }]

(* The characters of a line after its name: a blank before each number, and a line end. *)
let[@def] rec tail (l : int list) : Digits.text = match l with [] -> [10] | v :: later -> 32 :: Digits.written (Bigint.of_int v) (tail later)

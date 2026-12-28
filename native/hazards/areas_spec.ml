(* The areas of a map: watersheds, and pixels with their area. Section 4 of the rule. Definition only.

   The first line has the number of watersheds and the last year. Each other line is a pixel: its watershed or 0, its area
   in square centimetres, and then 1 with the arguments and lists of the pixel, or 0 with its results: how many years, and the
   state and both classes of each. *)
open Spec
open Questions

(* {1 The pixels} *)

type cell = { shed : int; area : int; found : score list }

type one = Wrong of int | Cell of cell

(* A state and classes that steps 5 and 6 can give together. *)
let[@def] fits (state : int) (hold : int) (again : int) =
  if state = 4 then (hold = 1 && 1 <= again && again <= 5) || (2 <= hold && hold <= 4 && again = 0)
  else 0 <= state && state <= 3 && hold = gone && again = gone

type results = Too_few | Unfit | Years of score list

(* Three numbers for each year. *)
let[@def] rec results (w : int list) : results =
  match w with
  | [] -> Years []
  | state :: hold :: again :: later ->
    (match results later with
     | Too_few -> Too_few
     | Unfit -> Unfit
     | Years l -> if fits state hold again then Years ({ state; resistance = gone; resilience = gone; hold; again } :: l) else Unfit)
  | _ -> Too_few

(* What a line says of the years of its pixel: how many they are, and their scores. *)
type found = No_pixel | Fault of int | Found of int * score list

let[@def] found_in (w : int list) : found =
  match w with
  | 1 :: rest -> (match read_pixel rest with None -> No_pixel | Some p -> if fault p <> 0 then Fault (fault p) else Found (p.last, scores_of p))
  | 0 :: n :: rest ->
    if n < 0 || n > 1000 || not (has_length rest (3 * n)) then No_pixel
    else (match results rest with Too_few -> No_pixel | Unfit -> Fault 25 | Years l -> Found (n, l))
  | _ -> No_pixel

let[@def] cell_of (sheds : int) (last : int) (w : int list option) : one =
  match w with
  | None -> Wrong 1
  | Some (shed :: area :: rest) ->
    (match found_in rest with
     | No_pixel -> Wrong 2
     | Fault why -> if shed < 0 || sheds < shed then Wrong 21 else if area < 1 || 100_000_000_000 < area then Wrong 22 else Wrong why
     | Found (n, l) ->
       if shed < 0 || sheds < shed then Wrong 21
       else if area < 1 || 100_000_000_000 < area then Wrong 22
       else if n <> last then Wrong 23
       else Cell { shed; area; found = l })
  | _ -> Wrong 2

(* The pixels of all lines, or the number of the first line that is refused, and why. [line] is the number of the first of these,
   and [before] the area of the pixels above it. *)
type cells = Bad of int * int | Cells of cell list

let[@def] rec cells (sheds : int) (last : int) (lines : int list option list) (line : int) (before : Bigint.t) : cells =
  match lines with
  | [] -> Cells []
  | w :: later ->
    match cell_of sheds last w with
    | Wrong why -> Bad (line, why)
    | Cell c ->
      let all = Bigint.add before (Bigint.of_int c.area) in
      if Bigint.( < ) 1_000_000_000_000_000_000Z all then Bad (line, 24)
      else match cells sheds last later (line + 1) all with Bad (at, why) -> Bad (at, why) | Cells l -> Cells (c :: l)

type map = No_map of int * int | Map of int * int * cell list    (* the watersheds, the last year, and the pixels *)

let[@def] map_of (lines : int list option list) : map =
  match lines with
  | Some [sheds; last] :: later ->
    if sheds < 1 || 1_000_000 < sheds || last < 1 || 60 < last then No_map (1, 20)
    else (match cells sheds last later 2 0Z with Bad (at, why) -> No_map (at, why) | Cells l -> Map (sheds, last, l))
  | None :: _ -> No_map (1, 1)
  | _ -> No_map (1, 20)

(* {1 Step 8} *)

let[@def] rec score_at (l : score list) (t : int) : score option = match l with [] -> None | s :: later -> if t = 1 then Some s else score_at later (t - 1)

(* Fourteen columns: the resistance classes 1 to 4, the resilience classes 1 to 5, and the states 0 to 4. *)
let[@def] counts (j : int) (s : score option) =
  match s with
  | None -> false
  | Some s -> if j <= 4 then s.state = 4 && s.hold = j else if j <= 9 then s.state = 4 && s.again = j - 4 else s.state = j - 10

(* The area of the pixels of watershed [k] that count in column [j] in year [t]. *)
let[@def] rec area_of (l : cell list) (k : int) (t : int) (j : int) : Bigint.t =
  match l with [] -> 0Z | c :: later -> Bigint.add (if c.shed = k && counts j (score_at c.found t) then Bigint.of_int c.area else 0Z) (area_of later k t j)

let[@def] rec has_pixel (l : cell list) (k : int) = match l with [] -> false | c :: later -> c.shed = k || has_pixel later k

let[@def] metres (area : Bigint.t) = match Bigint.to_int_opt area with Some a -> near a 10_000 | None -> gone

let[@def] figure (l : cell list) (k : int) (t : int) (j : int) = if has_pixel l k then metres (area_of l k t j) else gone

(* The columns from [j] on. *)
let[@def] rec figures (l : cell list) (k : int) (t : int) (j : int) : int list = if 1 <= j && j <= 14 then figure l k t j :: figures l k t (j + 1) else []
[@@decreases let j : int = j in if 1 <= j && j <= 14 then 15 - j else 0]

(* {1 What is written}  A line for each watershed and year: their numbers, and the fourteen figures. *)

let[@def] row (l : cell list) (k : int) (t : int) : int list = k :: t :: figures l k t 1

(* The lines from year [t] of watershed [k] on. *)
let[@def] rec rows (l : cell list) (sheds : int) (last : int) (k : int) (t : int) : Digits.text =
  if 1 <= k && k <= sheds && sheds <= 1_000_000 then
    (if 1 <= t && t <= last && last <= 60 then append (joined (row l k t)) (rows l sheds last k (t + 1)) else rows l sheds last (k + 1) 1)
  else []
[@@decreases
  (let k : int = k in let n : int = sheds in if 1 <= k && k <= n && n <= 1_000_000 then n - k + 1 else 0),
  (let t : int = t in let n : int = last in if 1 <= t && t <= n && n <= 60 then n - t + 1 else 0)]

let[@def] map_text (m : map) : Digits.text = match m with No_map (at, why) -> refusal [at; why] | Map (sheds, last, l) -> rows l sheds last 1 1

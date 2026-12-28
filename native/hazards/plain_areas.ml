(* The areas of a map a second time. The types are those of areas_spec.ml, and nothing else of it is used but in the last part,
   where a refused line is said to have no pixel. *)
open Spec
open Questions
open Areas_spec
open Plain
open Plain_years
open Told_small
open Told_pixel
open Told_numbers

(* {1 The figures} *)

(* Column [j]: 1 to 4 a class of resistance, 5 to 9 a class of resilience, both only for an event with a score (state 4), 10 to 14 a state. *)
let[@def] in_column (j : int) (state : int) (hold : int) (again : int) =
  match j with
  | 1 -> state = 4 && hold = 1 | 2 -> state = 4 && hold = 2 | 3 -> state = 4 && hold = 3 | 4 -> state = 4 && hold = 4
  | 5 -> state = 4 && again = 1 | 6 -> state = 4 && again = 2 | 7 -> state = 4 && again = 3 | 8 -> state = 4 && again = 4 | 9 -> state = 4 && again = 5
  | 10 -> state = 0 | 11 -> state = 1 | 12 -> state = 2 | 13 -> state = 3 | 14 -> state = 4
  | _ -> false

(* The area of the pixels of watershed [k] that are in column [j] in year [t], and of all its pixels, added to [sum]. *)
let[@def] rec add_up (l : cell list) (k : int) (t : int) (j : int) (sum : Bigint.t) : Bigint.t =
  match l with
  | [] -> sum
  | c :: later ->
    let there = k = c.shed && (match nth_score c.found t with Some s -> in_column j s.state s.hold s.again | None -> false) in
    add_up later k t j (if there then Bigint.add sum (Bigint.of_int c.area) else sum)

let[@def] rec land_of (l : cell list) (k : int) (sum : Bigint.t) : Bigint.t =
  match l with [] -> sum | c :: later -> land_of later k (if k = c.shed then Bigint.add sum (Bigint.of_int c.area) else sum)

(* Square metres, a half up, and the missing value for a watershed without land. *)
let[@def] figure_says (l : cell list) (k : int) (t : int) (j : int) (v : int) =
  if land_of l k 0Z = 0Z then missing v else Exact.nearest (add_up l k t j 0Z) 10_000Z (Bigint.of_int v)

(* Before the rounding the classes of resistance are state 4, those of resilience are class 1, and the states are all the land. *)
module Parts = struct
  open Bigint
  let[@def] add_to_whole (l : cell list) (k : int) (year : int) =
    let a (j : int) : t = add_up l k year j 0Z in
    a 1 + a 2 + a 3 + a 4 = a 14 && a 5 + a 6 + a 7 + a 8 + a 9 = a 1 && a 10 + a 11 + a 12 + a 13 + a 14 = land_of l k 0Z
end

(* {1 The lines} *)

(* State and classes that go together. *)
let[@def] together (s : score) =
  match s.state with
  | 0 | 1 | 2 | 3 -> missing s.hold && missing s.again
  | 4 -> (match s.hold with 1 -> (match s.again with 1 | 2 | 3 | 4 | 5 -> true | _ -> false) | 2 | 3 | 4 -> s.again = 0 | _ -> false)
  | _ -> false

(* The numbers [rest] of an accepted line behind its watershed and area: 1 and a pixel without a fault, whose answer has these scores, *)
let[@def] is_pixel_line (rest : int list) (last : int) (p : pixel) (found : score list) : bool @ ghost = ghost_ (
  rest === 1 :: pixel_words p && pixel_sizes p && fault p = 0 && p.last = last && found === (answer p).scores)

(* or 0, the number of years, and three numbers for each. *)
let[@def] is_result_line (rest : int list) (last : int) (found : score list) (t : int) =
  value rest 1 = 0 && value rest 2 = last && has_length rest (2 + 3 * last)
  && (t < 1 || last < t || (match nth_score found t with Some s -> value rest (3 * t) = s.state && value rest (3 * t + 1) = s.hold && value rest (3 * t + 2) = s.again | None -> false))

let[@def] accepted (sheds : int) (last : int) (w : int list option) (c : cell) (t : int) : bool @ ghost = ghost_ (
  match w with
  | Some (shed :: area :: rest) ->
    c.shed = shed && c.area = area && 0 <= shed && shed <= sheds && 1 <= area && area <= 100_000_000_000
    && (match rest with
        | 1 :: words -> (match read_pixel words with Some p -> is_pixel_line rest last p c.found | None -> false)
        | _ -> is_result_line rest last c.found t)
    && (t < 1 || last < t || (match nth_score c.found t with Some s -> together s | None -> false))
  | _ -> false)

(* The place of a reason in the order in which a line is judged: 1, 2, the watershed (21), the area (22), those of a pixel (3 to 18), 25, 23 and 24. *)
let[@def] turn (why : int) =
  match why with 1 -> 1 | 2 -> 2 | 21 -> 3 | 22 -> 4 | 25 -> 50 | 23 -> 51 | 24 -> 52 | _ -> if 3 <= why && why <= 18 then 10 + why else 100

(* What is wrong with a refused line. [t] is the year for the reasons that have one, and [p] any pixel. *)
let[@def] line_wrong (sheds : int) (last : int) (w : int list option) (why : int) (t : int) (p : pixel) : bool @ ghost = ghost_ (
  match w with
  | None -> why = 1
  | Some (shed :: area :: rest) ->
    if why = 21 then shed <= -1 || sheds < shed
    else if why = 22 then area <= 0 || 100_000_000_001 <= area
    else (match rest with
      | 1 :: words ->
        (match read_pixel words with
         | None -> why = 2 && (not (pixel_sizes p) || not (pixel_words p === words))
         | Some q -> pixel_words q === words && (if why = 23 then fault q = 0 && q.last <> last else Told_small.pixel_wrong q why t))
      | 0 :: n :: more ->
        if why = 2 then n <= -1 || 1_001 <= n || not (has_length more (3 * n))
        else if why = 23 then n <> last
        else why = 25 && 1 <= t && t <= n && not (together { state = value more (3 * t - 2); resistance = 0; resilience = 0; hold = value more (3 * t - 1); again = value more (3 * t) })
      | _ -> why = 2)
  | _ -> why = 2)

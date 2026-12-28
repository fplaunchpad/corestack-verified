(* Sections 3 and 4 of the rule: the figures of a group, and what is stored of a number in 16 bits. Definition. All numbers are whole and without a
   bound. *)
open Bigint

(* {1 Section 3, figures of a group} *)

type value = Missing | Known of t
(* [second] is looked at for the ratio only. *)
type member = { group : t; weight : t; first : value; second : value }
type figure = Mean | Ratio | Median
type turn = Nearest | Down | Up

(* What a member of the group [g] adds to a sum. All members of other groups add 0. *)
type sum =
  | Values              (* 1 for each member with a value *)
  | Weights             (* the weights of the members with a value *)
  | Products            (* weight times value *)
  | Weights_upto of t   (* the weights of the members with a value of at most this *)
  | Pairs               (* 1 for each member with both values *)
  | Firsts              (* the first values of the members with both *)
  | Seconds             (* the second values of the members with both *)
let[@def] adds (s : sum) (g : t) (m : member) : t =
  if m.group <> g then 0Z
  else match m.first with
    | Missing -> 0Z
    | Known a ->
      (match s with
       | Values -> 1Z | Weights -> m.weight | Products -> m.weight * a | Weights_upto v -> if a <= v then m.weight else 0Z
       | Pairs -> (match m.second with Missing -> 0Z | Known _ -> 1Z)
       | Firsts -> (match m.second with Missing -> 0Z | Known _ -> a)
       | Seconds -> (match m.second with Missing -> 0Z | Known b -> b))
let[@def] rec total (s : sum) (g : t) (l : member list) : t = match l with [] -> 0Z | m :: rest -> adds s g m + total s g rest

(* a / b as a whole number, for b above 0. *)
let[@def] rounded (turn : turn) (a : t) (b : t) : t =
  match turn with Nearest -> (2Z * a + b) / (2Z * b) | Down -> a / b | Up -> 0Z - (0Z - a) / b

(* The lowest value v in the group among those in [l] for which the members of [all] with at most v have half of the weight or more. *)
let[@def] is_half (g : t) (all : member list) (v : t) : bool = total Weights g all <= 2Z * total (Weights_upto v) g all
let[@def] rec lowest (g : t) (all : member list) (l : member list) : value =
  match l with
  | [] -> Missing
  | m :: rest ->
    let later = lowest g all rest in
    if m.group <> g then later
    else match m.first with
      | Missing -> later
      | Known v -> if not (is_half g all v) then later else (match later with Missing -> Known v | Known w -> if w < v then later else Known v)

let[@def] figure_of (figure : figure) (turn : turn) (times : t) (g : t) (l : member list) : value =
  match figure with
  | Mean -> if total Values g l = 0Z then Missing else Known (rounded turn (times * total Products g l) (total Weights g l))
  | Ratio -> if total Pairs g l = 0Z || total Seconds g l <= 0Z then Missing else Known (rounded turn (times * total Firsts g l) (total Seconds g l))
  | Median -> lowest g l l

(* The groups from [g] to [last]. *)
let[@def] rec figures (figure : figure) (turn : turn) (times : t) (l : member list) (g : t) (last : t) : value list =
  if g <= last then figure_of figure turn times g l :: figures figure turn times l (g + 1Z) last else []
[@@decreases if g <= last then last + 1Z - g else 0Z]

(* {1 Section 4, what is stored in 16 bits} *)

(* p / q, for q above 0. *)
type fraction = No_number | Over of t * t
type half = Even | Upward
type kind = Int16 | Uint16
type limit = No_limit | Below of t * t | Upto of t * t
type word = Was_missing | Low | High | Kept

let[@def] lowest_of (k : kind) : t = match k with Int16 -> -32_767Z | Uint16 -> 0Z
let[@def] highest_of (k : kind) : t = match k with Int16 -> 32_767Z | Uint16 -> 65_534Z
let[@def] code_of (k : kind) : t = match k with Int16 -> -32_768Z | Uint16 -> 65_535Z

(* The nearest whole number to a / b. Of two that are as near the higher one is right for [Upward], and the even one for [Even]. *)
let[@def] whole (half : half) (a : t) (b : t) : t =
  let k = (2Z * a + b) / (2Z * b) in
  match half with Upward -> k | Even -> if (2Z * a + b) mod (2Z * b) = 0Z && k mod 2Z = 1Z then k - 1Z else k

let[@def transparent] unlike (a : bool) (b : bool) = if a then not b else b
type stored = { number : t; word : word; moved : bool }
let[@def] store (half : half) (kind : kind) (scale : t) (limit : limit) (v : fraction) : stored =
  match v with
  | No_number -> { number = code_of kind; word = Was_missing; moved = false }
  | Over (p, q) ->
    let k = whole half (p * scale) q in
    let word = if k < lowest_of kind then Low else if highest_of kind < k then High else Kept in
    let number = match word with Low -> lowest_of kind | High -> highest_of kind | _ -> k in
    let moved = match limit with
      | No_limit -> false
      | Below (a, b) -> unlike (p * b < a * q) (number * b < a * scale)
      | Upto (a, b) -> unlike (p * b <= a * q) (number * b <= a * scale) in
    { number; word; moved }

(* What a stored number stands for, over [scale]. *)
let[@def] read_back (kind : kind) (scale : t) (k : t) : fraction = if k = code_of kind then No_number else Over (k, scale)

let[@def] rec store_all (half : half) (kind : kind) (scale : t) (limit : limit) (l : fraction list) : stored list =
  match l with [] -> [] | v :: rest -> store half kind scale limit v :: store_all half kind scale limit rest

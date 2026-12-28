(* Numbers in texts. Definition and code are one: every function here is total and runs as it stands.

   A text is a list of characters, each as its code. *)
open Bigint

type text = int list

let[@def] is_digit (c : int) = Stdlib.( <= ) 48 c && Stdlib.( <= ) c 57
let[@def] figure (c : int) = of_int c - 48Z

(* 10 to the power [k], and 1 for a [k] below 0. *)
let[@def] rec ten (k : t) = if k <= 0Z then 1Z else 10Z * ten (k - 1Z)
[@@decreases if k < 0Z then 0Z else k]

(* {1 The decimal of a text}  A sign or none, digits with at most one point, and at least one digit; then nothing, or an "e" or
   "E", a sign or none, and at least one digit. Its value is [size] times 10 to the power [power]. *)

type decimal = { size : t; power : t }

(* The digits at the front of [l] put after those of [v], how many they are, and what comes after them. *)
type digits = { value : t; count : t; after : text }
let[@def] rec digits (v : t) (n : t) (l : text) : digits =
  match l with c :: rest when is_digit c -> digits (10Z * v + figure c) (n + 1Z) rest | _ -> { value = v; count = n; after = l }

(* A sign at the front: whether it is a minus, and what comes after it. *)
type signed = { minus : bool; body : text }
let[@def] signed (l : text) = match l with 45 :: rest -> { minus = true; body = rest } | 43 :: rest -> { minus = false; body = rest } | _ -> { minus = false; body = l }
let[@def] with_sign (minus : bool) (v : t) = if minus then ~-v else v

(* What stands after the digits: the exponent. *)
let[@def] exponent (l : text) : t option =
  match l with
  | [] -> Some 0Z
  | c :: rest ->
    if Stdlib.( = ) c 101 || Stdlib.( = ) c 69 then
      (let s = signed rest in let d = digits 0Z 0Z s.body in match d.after with [] when 0Z < d.count -> Some (with_sign s.minus d.value) | _ -> None)
    else None

let[@def] decimal (l : text) : decimal option =
  let s = signed l in
  let front = digits 0Z 0Z s.body in
  let all = (match front.after with 46 :: rest -> digits front.value 0Z rest | _ -> { value = front.value; count = 0Z; after = front.after }) in
  if front.count + all.count <= 0Z then None
  else match exponent all.after with None -> None | Some e -> Some { size = with_sign s.minus all.value; power = e - all.count }

(* {1 A stored area, in square centimetres}  The hectares of the text times 10^8, to the nearest whole number. *)

let[@def] rec without_spaces (l : text) : text = match l with 32 :: rest -> without_spaces rest | _ -> l
let[@def] rec only_spaces (l : text) = match l with [] -> true | c :: rest -> Stdlib.( = ) c 32 && only_spaces rest
let[@def] rec before_spaces (l : text) : text = match l with [] -> [] | c :: rest -> if only_spaces l then [] else c :: before_spaces rest
let[@def] trimmed (l : text) = before_spaces (without_spaces l)
let[@def] rec letters (l : text) : t = match l with [] -> 0Z | _ :: rest -> 1Z + letters rest

(* 10 to a power beyond 60 on either side is not worked out: with at most 40 digits the area is then above every range, or
   nearest to 0. [far_above] and [far_below] in decimal_laws.ml say so. *)
let[@def] scaled (size : t) (power : t) =
  if 0Z <= power then size * ten (if 60Z < power then 60Z else power)
  else Real_spec.nearest size (ten (if power < -60Z then 60Z else ~-power))
let[@def] stored_area (l : text) : t option =
  if 40Z < letters l then None else match decimal (trimmed l) with None -> None | Some d -> Some (scaled d.size (d.power + 8Z))

(* {1 Whole numbers and positions} *)

let[@def] whole (l : text) : t option =
  let s = signed l in let d = digits 0Z 0Z s.body in match d.after with [] when 0Z < d.count -> Some (with_sign s.minus d.value) | _ -> None

(* The number of the text as a whole number over 10^[places]. A power beyond 400 on either side is taken for a mistake. *)
let[@def] position (l : text) : decimal option = match decimal l with Some d when -400Z <= d.power && d.power <= 400Z -> Some d | _ -> None
let[@def] places (d : decimal) = if d.power < 0Z then ~-(d.power) else 0Z
let[@def] over (places : t) (d : decimal) = d.size * ten (d.power + places)

(* {1 Writing} *)

let[@def] letter (v : t) : int = match to_int_opt (modulo v 10Z) with Some d -> Stdlib.( + ) 48 d | None -> 48
let[@def] rec written_after (v : t) (rest : text) : text = if v < 10Z then letter v :: rest else written_after (v / 10Z) (letter v :: rest)
[@@decreases if v < 0Z then 0Z else v]
let[@def] written (v : t) (rest : text) : text = if v < 0Z then 45 :: written_after (~-v) rest else written_after v rest

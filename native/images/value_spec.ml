(* Section 6 of rule_1.md: the value of one image. Definition. The questions are [6 both p q], [7 u v] and [8 lo hi v]. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec

(* {1 The difference of a near and a red value}  In millionths. [both] says what it is when both are 0: 0 for none, 1 for zero. *)

let[@def] is_present (v : t option) : bool = match v with Some v -> 0Z <= v | None -> false
let[@def] difference (both : t) (p : t option) (q : t option) : t option =
  match p, q with
  | Some p, Some q -> if p < 0Z || q < 0Z then None else if p + q = 0Z then (if both = 1Z then Some 0Z else None) else Some (nearest (1_000_000Z * (p - q)) (p + q))
  | _ -> None

(* {1 The speed of the wind} *)

(* The smallest whole number r with r^2 at least [s]: [low] is one that is too small, or -1, and [high] is one that is not. *)
let[@def] rec root_between (s : t) (low : t) (high : t) : t =
  if high - low <= 1Z then high else let middle = (low + high) / 2Z in if s <= middle * middle then root_between s low middle else root_between s middle high
[@@decreases if high - low <= 1Z then 0Z else high - low]
(* For [u] and [v] up to 500,000,000 the sum of the squares is at most 5 10^17, and so below 10^18. *)
let[@def] speed (u : t option) (v : t option) : t option = match u, v with Some u, Some v -> Some (root_between (u * u + v * v) (-1Z) 1_000_000_000Z) | _ -> None

let[@def] valid (low : t) (high : t) (v : t option) : t option = match v with Some v -> if low <= v && v <= high then Some v else None | None -> None

(* {1 The questions}  Reason 15 is Value. *)

let[@def] is_up_to (most : t) (v : t option) : bool = match v with Some v -> from_to (0Z - most) v most | None -> true
let[@def] difference_reply (l : word list) : t option list =
  match l with
  | [ _; Word (Some both); Word p; Word q ] ->
    if not (is_choice both) then refuse 2Z else if not (is_up_to 1_000_000_000Z p && is_up_to 1_000_000_000Z q) then refuse 15Z else [ Some 0Z; difference both p q ]
  | _ -> refuse 2Z
let[@def] speed_reply (l : word list) : t option list =
  match l with [ _; Word u; Word v ] -> if not (is_up_to 500_000_000Z u && is_up_to 500_000_000Z v) then refuse 15Z else [ Some 0Z; speed u v ] | _ -> refuse 2Z
let[@def] valid_reply (l : word list) : t option list =
  match l with
  | [ _; Word (Some low); Word (Some high); Word v ] ->
    if not (from_to (-1_000_000_000Z) low 1_000_000_000Z && from_to (-1_000_000_000Z) high 1_000_000_000Z && low <= high && is_up_to 1_000_000_000Z v) then refuse 15Z else [ Some 0Z; valid low high v ]
  | _ -> refuse 2Z

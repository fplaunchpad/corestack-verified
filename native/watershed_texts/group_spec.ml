(* Section 3 of the rule: how many of a group satisfy a condition. Definition.

   A question is [3 op limit c d edge gaps there n] and n cells. [there] is 0 for an absent list, and then n is 0, or 1. *)
open Bigint
open Word_spec
open Cell_spec

(* How many known members satisfy the condition. *)
let[@def] rec hits (op : t) (limit : t) (l : cell list) : t =
  match l with [] -> 0Z | c :: rest -> one_if (match c.v with Some v -> holds op v limit | None -> false) + hits op limit rest
(* [edge] is 0 for at least and 1 for above: h / k against c / d. *)
let[@def] is_enough (edge : t) (h : t) (k : t) (c : t) (d : t) : bool = if edge = 0Z then c * k <= h * d else c * k < h * d

let[@def] group_figures (op : t) (limit : t) (c : t) (d : t) (edge : t) (gaps : t) (l : cell list) : t option list =
  let k = knowns l in let h = hits op limit l in let why = gap_reason gaps l in
  put (known (count l)) (put (known k) (put (known h) (put (over why (nearest (1_000_000Z * h) k)) (put (over why (one_if (is_enough edge h k c d))) []))))
let[@def] no_group (u : unit) : t option list = let f = missing 1Z in put f (put f (put f (put f (put f []))))

let[@def] group_reply (l : word list) : t option list =
  match l with
  | _ :: op :: limit :: c :: d :: edge :: gaps :: Word (Some there) :: Word (Some n) :: rest ->
    if not (((there = 1Z && 0Z <= n) || (there = 0Z && n = 0Z)) && words rest = 2Z * n) then refuse 2Z
    else if not (is_from_to 1Z op 6Z && is_from_to (-100_000_000_000_000Z) limit 100_000_000_000_000Z && is_from_to 1Z d 1_000Z && is_from_to 0Z c (number d) && is_from_to 0Z edge 1Z && is_from_to 0Z gaps 1Z) then refuse 11Z
    else if 10_000_000Z < n then refuse 12Z
    else
      let members = cells_of rest in
      if not (are_cells (-100_000_000_000_000Z) 100_000_000_000_000Z members) then refuse 13Z
      else Some 0Z :: (if there = 0Z then no_group () else group_figures (number op) (number limit) (number c) (number d) (number edge) (number gaps) members)
  | _ -> refuse 2Z

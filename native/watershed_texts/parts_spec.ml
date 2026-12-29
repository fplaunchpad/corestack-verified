(* Section 8 of the rule: parts of an area, their sum and the rest. Definition.

   A question is [8 op limit n], the cell of the whole, and the cells of the n parts. *)
open Bigint
open Word_spec
open Cell_spec

let[@def] share (whole : cell) (c : cell) : cell = figure [ c; whole ] (num whole <> 0Z) (nearest (1_000_000Z * num c) (num whole))
let[@def] rec shares (whole : cell) (l : cell list) (rest : t option list) : t option list = match l with [] -> rest | c :: more -> put (share whole c) (shares whole more rest)
let[@def] rec with_last (l : cell list) (c : cell) : cell list = match l with [] -> [ c ] | d :: rest -> d :: with_last rest c

let[@def] part_figures (op : t) (limit : t) (whole : cell) (parts : cell list) : t option list =
  let s = sum parts in let t = num whole in let all = with_last parts whole in let left = if t < s then 0Z else t - s in
  put (figure parts true s) (put (figure parts true (one_if (holds op s limit))) (put (figure all true left) (put (figure all true (one_if (t < s)))
    (shares whole parts (put (figure all (t <> 0Z) (nearest (1_000_000Z * s) t)) (put (figure all (t <> 0Z) (nearest (1_000_000Z * left) t)) []))))))

let[@def] parts_reply (l : word list) : t option list =
  match l with
  | _ :: op :: limit :: Word (Some n) :: v :: r :: rest ->
    if not (0Z <= n && words rest = 2Z * n) then refuse 2Z
    else if not (is_from_to 1Z op 6Z && is_from_to 0Z limit 10_000_000_000_000_000Z) then refuse 11Z
    else if n < 1Z || 100Z < n then refuse 12Z
    else
      let whole = cell_of v r in let parts = cells_of rest in
      if not (is_cell 0Z 100_000_000_000_000Z whole && are_cells 0Z 100_000_000_000_000Z parts) then refuse 13Z
      else Some 0Z :: part_figures (number op) (number limit) whole parts
  | _ -> refuse 2Z

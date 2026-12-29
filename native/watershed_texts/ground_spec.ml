(* Section 17, entry 307: the state of the groundwater of each watershed from its changes year by year. Definition.

   A question is [17 307 W Y turn gaps crit zero flat] and for each watershed the change of each year. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec

(* The steps for one watershed: the total of the changes, their trend, and the state from both. *)
type ground = { state : cell; total : exact; mean : exact; trend : exact; many : t }
let[@def] ground_of (turn : t) (gaps : t) (crit : t) (zero : t) (flat : t) (changes : pair list) : ground =
  let total = total_of gaps changes in let trend = trend_of turn gaps crit changes in
  { state = figure [ as_cell total; as_cell trend ] true (Water_spec.state zero flat total.top trend.top); total; mean = mean_of gaps changes; trend; many = used_pairs changes }
let[@def] rec grounds (turn : t) (gaps : t) (crit : t) (zero : t) (flat : t) (years : t) (n : t) (l : cell list) : ground list =
  if n <= 0Z then [] else ground_of turn gaps crit zero flat (single (pick 0Z 1Z years l)) :: grounds turn gaps crit zero flat years (n - 1Z) (cells_behind years l)
[@@decreases if n <= 0Z then 0Z else n]

let[@def] rec put_states (l : ground list) (rest : t option list) : t option list = match l with [] -> rest | g :: more -> put g.state (put_states more rest)
let[@def] rec put_steps (l : ground list) : t option list =
  match l with [] -> [] | g :: more -> put (rounded 1Z g.total) (put (rounded 1Z g.mean) (put (rounded 1Z g.trend) (Some g.many :: put_steps more)))

let[@def] ground_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: turn :: gaps :: crit :: zero :: flat :: rest ->
    if not (is_grid 0Z 1Z w y rest) then refuse 2Z
    else if not (is_from_to 1Z turn 2Z && is_from_to 0Z gaps 1Z && is_from_to 0Z crit 1_000_000_000Z && is_from_to 0Z zero 1Z && is_from_to 0Z flat 1Z) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else
      let cells = cells_of rest in
      if not (is_amount 0Z 1Z y y w cells) then refuse 13Z
      else let l = grounds (number turn) (number gaps) (number crit) (number zero) (number flat) y w cells in Some 0Z :: put_states l (put_steps l)
  | _ -> refuse 2Z

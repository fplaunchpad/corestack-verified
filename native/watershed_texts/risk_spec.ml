(* Section 17, entry 316: the area where the crops of rabi are at risk. Definition.

   A question is [17 316 W Y gaps crit unknown c d] and for each watershed its area and then for each year the water surface in rabi and that of the whole year. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec

type risk = { at_risk : cell; ratio : exact; surface : exact }
let[@def] risk_of (gaps : t) (crit : t) (unknown : t) (c : t) (d : t) (rabi : cell list) (whole : cell list) : risk =
  let ratio = ratios_of gaps (beside rabi whole) in let surface = trend_of 1Z gaps crit (single whole) in
  { at_risk = both (judged unknown 4Z c d ratio) (judged unknown 1Z (-1Z) 1Z surface); ratio; surface }
let[@def] rec risks (gaps : t) (crit : t) (unknown : t) (c : t) (d : t) (years : t) (n : t) (l : cell list) : risk list =
  if n <= 0Z then [] else risk_of gaps crit unknown c d (pick 1Z 2Z years l) (pick 2Z 2Z years l) :: risks gaps crit unknown c d years (n - 1Z) (cells_behind (1Z + 2Z * years) l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec risk_states (l : risk list) : cell list = match l with [] -> [] | x :: rest -> x.at_risk :: risk_states rest
let[@def] rec put_risks (l : risk list) : t option list = match l with [] -> [] | x :: rest -> put x.at_risk (put (rounded 1_000_000Z x.ratio) (put (rounded 1Z x.surface) (put_risks rest)))

let[@def] risk_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: gaps :: crit :: unknown :: c :: d :: rest ->
    if not (is_grid 1Z 2Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z gaps 1Z && is_from_to 0Z crit 1_000_000_000Z && is_from_to 0Z unknown 1Z && is_from_to 1Z d 1_000Z && is_from_to 0Z c (number d)) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else
      let cells = cells_of rest in let size = 1Z + 2Z * y in
      if not (is_area 0Z 1Z 1Z size w cells && is_area 1Z 2Z y size w cells && is_area 2Z 2Z y size w cells) then refuse 13Z
      else
        let all = risks (number gaps) (number crit) (number unknown) (number c) (number d) y w cells in
        Some 0Z :: put_marked (number gaps) (risk_states all) (pick 0Z size w cells) (put_risks all)
  | _ -> refuse 2Z

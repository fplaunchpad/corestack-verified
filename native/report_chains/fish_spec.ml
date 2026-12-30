(* Section 4 of the rule, entry 320 and the second place of 317: the share of the land in watersheds that are good for fish. Definition.

   A question is [4 320 W Y gaps unknown crit c d dry] and for each watershed its cropped area and then for each year its water surface in rabi, in zaid and in the
   whole year. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec

(* {1 A watershed}  [dry] is 1 when a year whose surface is known and 0 counts as a share of 0. *)

let[@def] rec with_dry (dry : t) (l : pair list) : pair list =
  match l with [] -> [] | e :: rest -> (if dry = 1Z && gap_of e = 0Z && num e.y = 0Z then { x = known 0Z; y = known 1Z } else e) :: with_dry dry rest
type pond = { score : cell; good : cell; rabi : exact; zaid : exact; trend : exact }
(* Three tests, worth 34, 33 and 33. *)
let[@def] score_of (a : cell) (b : cell) (c : cell) : cell = over (first_missing [ a; b; c ]) (34Z * num a + 33Z * num b + 33Z * num c)
let[@def] pond_of (gaps : t) (unknown : t) (crit : t) (c : t) (d : t) (dry : t) (rabi : cell list) (zaid : cell list) (whole : cell list) : pond =
  let rabi = ratios_of gaps (with_dry dry (beside rabi whole)) in let zaid = ratios_of gaps (with_dry dry (beside zaid whole)) in let trend = trend_of 1Z gaps crit (single whole) in
  let score = score_of (judged unknown 3Z c d rabi) (judged unknown 3Z c d zaid) (judged unknown 2Z (-1Z) 1Z trend) in { score; good = over score.why (one_if (num score = 100Z)); rabi; zaid; trend }
let[@def] rec ponds (gaps : t) (unknown : t) (crit : t) (c : t) (d : t) (dry : t) (years : t) (n : t) (l : cell list) : pond list =
  if n <= 0Z then []
  else pond_of gaps unknown crit c d dry (pick 1Z 3Z years l) (pick 2Z 3Z years l) (pick 3Z 3Z years l) :: ponds gaps unknown crit c d dry years (n - 1Z) (cells_behind (1Z + 3Z * years) l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec flags (l : pond list) : cell list = match l with [] -> [] | x :: rest -> x.good :: flags rest

(* {1 The answer} *)

let[@def] rec put_scores (l : pond list) (rest : t option list) : t option list = match l with [] -> rest | x :: more -> put x.score (put x.good (put_scores more rest))
let[@def] rec put_ponds (l : pond list) : t option list =
  match l with [] -> [] | x :: rest -> put (rounded 1_000_000Z x.rabi) (put (rounded 1_000_000Z x.zaid) (put (rounded 1Z x.trend) (put_ponds rest)))
let[@def] put_fish (gaps : t) (l : pond list) (areas : cell list) : t option list =
  let good = beside (flags l) areas in put (rounded 1_000_000Z (mean_of gaps good)) (put (rounded 1Z (total_of gaps good)) (put_scores l (Some (used_pairs good) :: put_ponds l)))

let[@def] fish_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: gaps :: unknown :: crit :: c :: d :: dry :: rest ->
    if not (is_grid 1Z 3Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z gaps 1Z && is_from_to 0Z unknown 1Z && is_from_to 0Z crit 1_000_000_000Z && is_from_to 1Z d 1_000Z && is_from_to 0Z c (number d) && is_from_to 0Z dry 1Z) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else
      let cells = cells_of rest in let size = 1Z + 3Z * y in
      if not (is_area 0Z 1Z 1Z size w cells && is_area 1Z 3Z y size w cells && is_area 2Z 3Z y size w cells && is_area 3Z 3Z y size w cells) then refuse 13Z
      else Some 0Z :: put_fish (number gaps) (ponds (number gaps) (number unknown) (number crit) (number c) (number d) (number dry) y w cells) (pick 0Z size w cells)
  | _ -> refuse 2Z

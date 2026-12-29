(* Section 17, entry 311: the area where the groundwater is under stress. Definition.

   A question is [17 311 W Y turn gaps crit unknown unrated], then for each watershed the names of its aquifer and of its stage of extraction, written as in
   section 16, and then for each watershed its area and the change of the groundwater of each year. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec

(* What the pattern takes for the stage. [unrated] is 1 when a stage that was not assessed, 4, is a blank cell. *)
let[@def] rated (unrated : t) (code : cell) : cell = if unrated = 1Z && code.why = 0Z && num code = 4Z then missing 4Z else code

type stress = { stressed : cell; extracted : cell; class_ : cell; change : exact }
let[@def] stress_of (turn : t) (gaps : t) (crit : t) (unknown : t) (unrated : t) (aquifer : cell) (class_ : cell) (changes : pair list) : stress =
  let change = trend_of turn gaps crit changes in
  { stressed = both (judged unknown 2Z 0Z 1Z (exactly (rated unrated class_))) (judged unknown 1Z (-1Z) 1Z change); extracted = Water_spec.extraction aquifer class_; class_; change }
(* [names] are the two of each watershed. *)
let[@def] rec stresses (turn : t) (gaps : t) (crit : t) (unknown : t) (unrated : t) (years : t) (names : Names_spec.name list) (l : cell list) : stress list =
  match names with
  | aquifer :: class_ :: more ->
    stress_of turn gaps crit unknown unrated (Names_spec.code_of 0Z aquifer) (Names_spec.code_of 1Z class_) (single (pick 1Z 1Z years l)) :: stresses turn gaps crit unknown unrated years more (cells_behind (1Z + years) l)
  | _ -> []
let[@def] rec stress_states (l : stress list) : cell list = match l with [] -> [] | x :: rest -> x.stressed :: stress_states rest
let[@def] rec put_stresses (l : stress list) : t option list = match l with [] -> [] | x :: rest -> put x.stressed (put x.extracted (put x.class_ (put (rounded 1Z x.change) (put_stresses rest))))

let[@def] stress_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: turn :: gaps :: crit :: unknown :: unrated :: behind ->
    if w < 0Z then refuse 2Z
    else
      (match Names_spec.names_of (2Z * w) behind with
       | Names_spec.No_names -> refuse 2Z
       | Names_spec.Names (names, rest) ->
         if not (is_grid 1Z 1Z w y rest) then refuse 2Z
         else if not (is_from_to 1Z turn 2Z && is_from_to 0Z gaps 1Z && is_from_to 0Z crit 1_000_000_000Z && is_from_to 0Z unknown 1Z && is_from_to 0Z unrated 1Z) then refuse 11Z
         else if not (has_years w y && Names_spec.short_names names) then refuse 12Z
         else
           let cells = cells_of rest in let size = 1Z + y in
           if not (Names_spec.are_names names && is_area 0Z 1Z 1Z size w cells && is_amount 1Z 1Z y size w cells) then refuse 13Z
           else
             let all = stresses (number turn) (number gaps) (number crit) (number unknown) (number unrated) y names cells in
             Some 0Z :: put_marked (number gaps) (stress_states all) (pick 0Z size w cells) (put_stresses all))
  | _ -> refuse 2Z

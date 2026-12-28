(* A question from the numbers of its line, why it is refused, and its answer. Definition. README.md has the same as tables. *)
open Bigint
open Rule_spec

type question =
  | Correct of gaps * t * t * t list                                           (* the crop year, the intensity, the AET of the months *)
  | Adequacy of water * decide * annual * t * t * fraction * t list            (* AET and PET of the year, the corrected year, the months *)
  | Droughts of t * t * t * t list                                             (* need, dry, how many years, the years *)
  | Types of t * kind * t * t list                                             (* need, how many years, the years *)

(* {1 Reading} *)

let[@def] rec length (l : t list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + length rest
let[@def] two (v : t) : bool = v = 0Z || v = 1Z
let[@def] three (v : t) : bool = two v || v = 2Z
let[@def] gaps_of (v : t) : gaps = if v = 0Z then Skip else if v = 1Z then Empty else Scale
let[@def] water_named (v : t) : water = if v = 0Z then Raw else if v = 1Z then Only else Mixed
let[@def] decide_of (v : t) : decide = if v = 0Z then Exact else Rounded
let[@def] annual_of (v : t) : annual = if v = 0Z then Band else Corrected
let[@def] kind_of (v : t) : kind = if v = 0Z then Mode else Worst

(* The first number is the section of the rule. Nothing when the numbers are no question. *)
let[@def] read (l : t list) : question option =
  match l with
  | [] -> None
  | section :: l ->
    if section = 3Z then (match l with gaps :: y :: x :: aets -> if three gaps then Some (Correct (gaps_of gaps, y, x, aets)) else None | _ -> None)
    else if section = 4Z then
      (match l with
       | water :: decide :: annual :: aet_year :: pet_year :: over :: under :: months ->
         if three water && two decide && two annual && 1Z <= under then
           Some (Adequacy (water_named water, decide_of decide, annual_of annual, aet_year, pet_year, { over; under }, months))
         else None
       | _ -> None)
    else if section = 5Z then (match l with need :: dry :: n :: years -> Some (Droughts (need, dry, n, years)) | _ -> None)
    else if section = 6Z then (match l with need :: kind :: n :: years -> if two kind then Some (Types (need, kind_of kind, n, years)) else None | _ -> None)
    else None

(* {1 Refusals}  The first reason that holds, in the order of the rule, and 0 when there is none. *)

let[@def] in_range (low : t) (high : t) (v : t) : bool = low <= v && v <= high
let[@def] there_in_range (low : t) (high : t) (v : t) : bool = is_missing v || in_range low high v
let[@def] rec all_in_range (low : t) (high : t) (l : t list) : bool = match l with [] -> true | v :: rest -> there_in_range low high v && all_in_range low high rest

(* AET and PET of each month; its corrected AET. *)
let[@def] rec rates_right (l : t list) : bool =
  match l with aet :: pet :: _ :: rest -> there_in_range 0Z 1_000_000Z aet && there_in_range 0Z 1_000_000Z pet && rates_right rest | _ -> true
let[@def] rec corrected_right (l : t list) : bool =
  match l with _ :: _ :: w :: rest -> there_in_range 0Z 50_000_000_000_000_000Z w && corrected_right rest | _ -> true
let[@def] years_right (aet_year : t) (pet_year : t) (w : fraction) : bool =
  there_in_range 0Z 1_000_000_000Z aet_year && there_in_range 0Z 1_000_000_000Z pet_year
  && (is_missing_fraction w || (0Z <= w.over && w.over <= 20_000_000_000_000_000_000Z * w.under))

(* Index and class of each month. *)
let[@def] rec values_right (l : t list) : bool =
  match l with mai :: cls :: rest -> there_in_range 0Z 10_000Z mai && there_in_range 0Z 2Z cls && values_right rest | _ -> true
let[@def] rec pairs_right (l : t list) : bool = match l with mai :: cls :: rest -> (if is_missing mai then is_missing cls else not (is_missing cls)) && pairs_right rest | _ -> true

let[@def] refusal (q : question) : t =
  match q with
  | Correct (_, y, x, aets) ->
    if not (in_range 1_900Z 2_098Z y) then 31Z
    else if length aets <> 12Z then 32Z
    else if not (all_in_range 0Z 1_000_000Z aets) then 33Z
    else if not (there_in_range 0Z 30_000Z x) then 34Z
    else 0Z
  | Adequacy (_, _, _, aet_year, pet_year, w, months) ->
    if length months <> 36Z then 41Z
    else if not (rates_right months) then 42Z
    else if not (corrected_right months) then 43Z
    else if not (years_right aet_year pet_year w) then 44Z
    else 0Z
  | Droughts (need, dry, n, years) ->
    if not (in_range 1Z 4Z need) then 51Z
    else if not (in_range 1Z 4Z dry) then 52Z
    else if 1_000Z < n then 53Z
    else if length years <> 8Z * n then 54Z
    else if not (values_right years) then 55Z
    else if not (pairs_right years) then 56Z
    else 0Z
  | Types (need, _, n, years) ->
    if not (in_range 1Z 4Z need) then 61Z
    else if 1_000Z < n then 62Z
    else if length years <> 8Z * n then 63Z
    else if not (values_right years) then 64Z
    else if not (pairs_right years) then 65Z
    else 0Z

(* {1 The answer} *)

let[@def] answer (q : question) : t list =
  match q with
  | Correct (gaps, y, x, aets) -> corrected_figures gaps y x aets
  | Adequacy (water, decide, annual, aet_year, pet_year, w, months) -> index_figures water decide annual aet_year pet_year w months
  | Droughts (need, dry, _, years) -> drought_figures need (Dry_months dry) years []
  | Types (need, kind, _, years) -> drought_figures need (Typed (kind, 1Z)) years (drought_figures need (Typed (kind, 2Z)) years [])

(* 1 when the line has a word that is no whole number, 2 when its numbers are no question, then the reasons of the question, and 0 before
   an answer. *)
let[@def] reply (l : t list option) : t list =
  match l with
  | None -> [ 1Z ]
  | Some l -> (match read l with None -> [ 2Z ] | Some q -> let why = refusal q in if why <> 0Z then [ why ] else 0Z :: answer q)

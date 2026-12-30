(* Section 3 of the rule, entry 317: the area with the pattern of drought, and the share of the land in drought in each year. Definition.

   A question is [3 317 W Y gaps unknown weeks edge later often spell among] and for each watershed its cropped area and then for each year the weeks of moderate
   drought, those of severe drought and the length of the dry spells. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Grid_spec
open Marked_spec
open Steps_spec

(* The arguments. [edge] and [later] are 1 for above and 0 for at least, and [among] is 1 for the watersheds with one of the two signs and 0 for all. *)
type wanted = { gaps : t; unknown : t; weeks : t; edge : t; later : t; often : t; spell : t; among : t }

(* The weeks of drought, moderate and severe together. *)
let[@def] rec weeks_in (moderate : cell list) (severe : cell list) : cell list = match moderate, severe with a :: moderate, b :: severe -> whole_of [ a; b ] :: weeks_in moderate severe | _ -> []

(* {1 A watershed}  Whether it has both signs, and whether it has one: droughts are frequent, and dry spells are long. *)

type signs = { both_ : cell; one_ : cell; count_ : exact; seen_ : t; spells_ : exact }
let[@def] either (a : cell) (b : cell) : cell = Pattern_spec.of_any 5Z { Pattern_spec.up = 1Z; down = 1Z } [ as_value (exactly a); as_value (exactly b) ]
let[@def] signs_of (q : wanted) (moderate : cell list) (severe : cell list) (dry : cell list) : signs =
  let tests = single (all_tested q.edge q.weeks (weeks_in moderate severe)) in let count_ = total_of q.gaps tests in let spells_ = mean_of q.gaps (single dry) in
  let frequent = judged q.unknown 5Z q.often 1Z count_ in let long = judged q.unknown 5Z q.spell 1Z spells_ in
  { both_ = both frequent long; one_ = either frequent long; count_; seen_ = used_pairs tests; spells_ }
let[@def] rec all_signs (q : wanted) (years : t) (n : t) (l : cell list) : signs list =
  if n <= 0Z then [] else signs_of q (pick 1Z 3Z years l) (pick 2Z 3Z years l) (pick 3Z 3Z years l) :: all_signs q years (n - 1Z) (cells_behind (1Z + 3Z * years) l)
[@@decreases if n <= 0Z then 0Z else n]
let[@def] rec boths (l : signs list) : cell list = match l with [] -> [] | x :: rest -> x.both_ :: boths rest

(* {1 A year}  The tests of the watersheds that are looked at, with their areas. *)

let[@def] rec looked_at (among : t) (l : signs list) (tests : cell list) (areas : cell list) : pair list =
  match l, tests, areas with
  | s :: l, x :: tests, y :: areas ->
    let rest = looked_at among l tests areas in
    if among <> 1Z then { x; y } :: rest else if s.one_.why <> 0Z then { x = missing s.one_.why; y } :: rest else if num s.one_ = 0Z then rest else { x; y } :: rest
  | _ -> []
let[@def] in_year (q : wanted) (size : t) (n : t) (y : t) (signs : signs list) (l : cell list) : pair list =
  let weeks = weeks_in (pick (3Z * y - 2Z) size n l) (pick (3Z * y - 1Z) size n l) in looked_at q.among signs (all_tested q.later q.weeks weeks) (pick 0Z size n l)
let[@def] rec all_years (q : wanted) (size : t) (n : t) (y : t) (years : t) (signs : signs list) (l : cell list) : pair list list =
  if years < y then [] else in_year q size n y signs l :: all_years q size n (y + 1Z) years signs l
[@@decreases if years < y then 0Z else years - y + 1Z]

(* {1 The answer} *)

let[@def] rec put_shares (gaps : t) (l : pair list list) (rest : t option list) : t option list = match l with [] -> rest | x :: more -> put (rounded 1_000_000Z (mean_of gaps x)) (put_shares gaps more rest)
let[@def] rec put_counts (l : pair list list) (rest : t option list) : t option list = match l with [] -> rest | x :: more -> Some (used_pairs x) :: put_counts more rest
let[@def] rec put_signs (l : signs list) : t option list =
  match l with
  | [] -> []
  | s :: rest -> put s.both_ (put s.one_ (put (rounded 1Z s.count_) (Some s.seen_ :: put (over s.spells_.lack s.spells_.top) (put (over s.spells_.lack s.spells_.under) (put_signs rest)))))
let[@def] put_spells (q : wanted) (years : t) (n : t) (l : cell list) : t option list =
  let size = 1Z + 3Z * years in let signs = all_signs q years n l in let each = all_years q size n 1Z years signs l in
  put_marked q.gaps (boths signs) (pick 0Z size n l) (put_shares q.gaps each (put_counts each (put_signs signs)))

let[@def] spells_reply (l : word list) : t option list =
  match l with
  | _ :: _ :: Word (Some w) :: Word (Some y) :: gaps :: unknown :: weeks :: edge :: later :: often :: spell :: among :: rest ->
    if not (is_grid 1Z 3Z w y rest) then refuse 2Z
    else if not (is_from_to 0Z gaps 1Z && is_from_to 0Z unknown 1Z && is_from_to 0Z weeks 100Z && is_from_to 0Z edge 1Z && is_from_to 0Z later 1Z && is_from_to 0Z often 100Z
                 && is_from_to 0Z spell 100_000_000_000_000Z && is_from_to 0Z among 1Z) then refuse 11Z
    else if not (has_years w y) then refuse 12Z
    else
      let cells = cells_of rest in let size = 1Z + 3Z * y in
      if not (is_area 0Z 1Z 1Z size w cells && column_fits 0Z 100Z 1Z 3Z y size w cells && column_fits 0Z 100Z 2Z 3Z y size w cells && is_area 3Z 3Z y size w cells) then refuse 13Z
      else
        Some 0Z :: put_spells { gaps = number gaps; unknown = number unknown; weeks = number weeks; edge = number edge; later = number later; often = number often; spell = number spell; among = number among } y w cells
  | _ -> refuse 2Z

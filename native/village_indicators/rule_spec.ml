(* Sections 3 to 6 of the rule: the figures from the cells. Definition. *)
open Bigint
open Cell_spec

let[@def] put (f : figure) (rest : t list) : t list = f.v :: f.reason :: rest
let[@def] larger (a : t) (b : t) : t = if a <= b then b else a
let[@def] smaller (a : t) (b : t) : t = if a <= b then a else b

(* {1 Section 3, the villages of a watershed} *)

(* A list without [v]. *)
let[@def] rec without (v : t) (l : t list) : t list = match l with [] -> [] | w :: rest -> if w = v then without v rest else w :: without v rest
(* The entries that are villages, each once, where it stands first. *)
let[@def] rec villages (l : t list) : t list = match l with [] -> [] | v :: rest -> if v < 1Z then villages rest else v :: without v (villages rest)

(* A figure of village [v]. [what]: 1 bank and 2 cooperative from the distances a b c o, 3 animals from l s, 4 groups from g. [of_] is 0 for all, 1 for any. *)
let[@def] of_village (what : t) (of_ : t) (layer : layer) (v : t) : figure =
  if what = 1Z then
    (let a = cell layer v 0Z in let b = cell layer v 1Z in let c = cell layer v 2Z in
     figure [ a; b; c ] (if of_ = 1Z then smaller (smaller (num a) (num b)) (num c) else larger (larger (num a) (num b)) (num c)))
  else if what = 2Z then (let o = cell layer v 3Z in figure [ o ] (num o))
  else if what = 3Z then (let l = cell layer v 0Z in let s = cell layer v 1Z in figure [ l; s ] (3Z * num l + num s))
  else (let g = cell layer v 0Z in figure [ g ] (num g))

let[@def] rec reasons (l : figure list) : t list = match l with [] -> [] | f :: rest -> f.reason :: reasons rest
(* The largest of the known ones. *)
let[@def] rec largest_known (l : figure list) : t option =
  match l with [] -> None | f :: rest -> let later = largest_known rest in if f.reason <> 0Z then later else Some (match later with None -> f.v | Some v -> larger f.v v)

(* A figure with k and n. *)
let[@def] counted (f : figure) (k : t) (n : t) (rest : t list) : t list = f.v :: f.reason :: k :: n :: rest
(* [list] is the cell of the list, and [l] are the figures of its villages. [over] is 0 for first, 1 for largest. *)
let[@def] over_villages (over : t) (gaps : t) (list : cell) (l : figure list) (rest : t list) : t list =
  let r = reasons l in
  if list.why <> 0Z then counted (none list.why) 0Z 0Z rest
  else if over = 1Z then counted (unless (gap_reason gaps r) (match largest_known l with Some v -> v | None -> 0Z)) (knowns r) (length r) rest
  else match l with [] -> counted (none 5Z) 0Z 0Z rest | f :: _ -> counted f (one_if (f.reason = 0Z)) (length r) rest

(* {1 Section 4, features}  A line has the fields full and sector. *)

let[@def] is_full (x : line) : bool = same_value (field x.fields 0Z) (Num 1Z)
let[@def] rec some_full (l : line list) : bool = match l with [] -> false | x :: rest -> is_full x || some_full rest
(* The full lines. *)
let[@def] rec full (l : line list) : line list = match l with [] -> [] | x :: rest -> if is_full x then x :: full rest else full rest
(* Those with a key from 1 to [w]. *)
let[@def] rec inside (w : t) (l : line list) : line list = match l with [] -> [] | x :: rest -> if 1Z <= x.key && x.key <= w then x :: inside w rest else inside w rest
let[@def] rec with_key (l : line list) (key : t) : t = match l with [] -> 0Z | x :: rest -> one_if (x.key = key) + with_key rest key
let[@def] rec with_sector (l : line list) (sector : value) : t = match l with [] -> 0Z | x :: rest -> one_if (same_value (field x.fields 1Z) sector) + with_sector rest sector

(* The layer counts as there: it is given, and it is empty or has a full line. *)
let[@def] is_there (layer : layer) : bool = match layer with Absent -> false | Lines l -> (match l with [] -> true | _ -> some_full l)
let[@def] feature (there : bool) (v : t) : figure = unless (if there then 0Z else 1Z) v
(* The flag and the number of the watersheds from [v] to [w]. [l] are the full lines. *)
let[@def] rec flags (there : bool) (l : line list) (v : t) (w : t) (rest : t list) : t list =
  if w < v then rest else let n = with_key l v in put (feature there (one_if (1Z <= n))) (put (feature there n) (flags there l (v + 1Z) w rest))
[@@decreases if w < v then 0Z else w - v + 1Z]
(* The number of the sectors from [i] to [s], and then that of the lines without one. [l] are the full lines of the tehsil. *)
let[@def] rec sectors (there : bool) (l : line list) (i : t) (s : t) : t list =
  if s < i then put (feature there (with_sector l Blank)) [] else put (feature there (with_sector l (Num i))) (sectors there l (i + 1Z) s)
[@@decreases if s < i then 0Z else s - i + 1Z]
let[@def] features (w : t) (s : t) (layer : layer) : t list =
  let l = (match layer with Absent -> [] | Lines l -> full l) in let there = is_there layer in flags there l 1Z w (sectors there (inside w l) 1Z s)

(* {1 Section 5, relief and height}  The heights have the fields lo hi m, the areas have one. *)

(* The cells of a watershed. *)
type spot = { lo : cell; hi : cell; mean : cell; area : cell }
let[@def] spot (heights : layer) (areas : layer) (v : t) : spot = { lo = cell heights v 0Z; hi = cell heights v 1Z; mean = cell heights v 2Z; area = cell areas v 0Z }
let[@def] rec spots (heights : layer) (areas : layer) (v : t) (w : t) : spot list = if w < v then [] else spot heights areas v :: spots heights areas (v + 1Z) w
[@@decreases if w < v then 0Z else w - v + 1Z]

(* [weigh] is 0 for equal, 1 for area. *)
let[@def] why_spot (weigh : t) (x : spot) : t = first_missing (if weigh = 1Z then [ x.mean; x.area ] else [ x.mean ])
let[@def] weight (weigh : t) (x : spot) : t = if weigh = 1Z then num x.area else 1Z
let[@def] rec whys (weigh : t) (l : spot list) : t list = match l with [] -> [] | x :: rest -> why_spot weigh x :: whys weigh rest
(* B and D over the places that count. *)
let[@def] rec weighed (weigh : t) (l : spot list) : t = match l with [] -> 0Z | x :: rest -> (if why_spot weigh x = 0Z then num x.mean * weight weigh x else 0Z) + weighed weigh rest
let[@def] rec weights (weigh : t) (l : spot list) : t = match l with [] -> 0Z | x :: rest -> (if why_spot weigh x = 0Z then weight weigh x else 0Z) + weights weigh rest
(* Why there is no mean of the tehsil. *)
let[@def] why_mean (gaps : t) (weigh : t) (l : spot list) : t = let why = gap_reason gaps (whys weigh l) in if why <> 0Z then why else if weights weigh l = 0Z then 5Z else 0Z

let[@def] relief (x : spot) : figure = figure_if [ x.hi; x.lo ] (num x.lo <= num x.hi) (num x.hi - num x.lo)
let[@def] relative (why : t) (b : t) (d : t) (x : spot) : figure = unless (if x.mean.why <> 0Z then x.mean.why else why) (nearest (num x.mean * d - b) d)
let[@def] rec heights_of (why : t) (b : t) (d : t) (l : spot list) : t list = match l with [] -> [] | x :: rest -> put (relief x) (put (relative why b d x) (heights_of why b d rest))
let[@def] relief_and_height (gaps : t) (weigh : t) (l : spot list) : t list =
  let r = whys weigh l in let b = weighed weigh l in let d = weights weigh l in let why = why_mean gaps weigh l in
  counted (unless why (nearest b d)) (knowns r) (length r) (heights_of why b d l)

(* {1 Section 6, the gram panchayat of a village} *)

(* A village and a gram panchayat, both 1 or more. *)
type pair = { village : t; gp : t }
type row = { kind : t; at : pair }

(* The pairs of the source in which both are known. A line has the village as its key, and the gram panchayat as its field. *)
let[@def] rec pairs (l : line list) : pair list =
  match l with [] -> [] | x :: rest -> (match field x.fields 0Z with Num g when 1Z <= x.key && 1Z <= g -> { village = x.key; gp = g } :: pairs rest | _ -> pairs rest)
(* Our villages that are known. *)
let[@def] rec numbered (l : t list) : t list = match l with [] -> [] | v :: rest -> if 1Z <= v then v :: numbered rest else numbered rest
let[@def] rec unnumbered (l : t list) : t = match l with [] -> 0Z | v :: rest -> one_if (v < 1Z) + unnumbered rest

(* The pairs of step 1. *)
let[@def] rec ours_of (ours : t list) (l : pair list) : pair list = match l with [] -> [] | p :: rest -> if is_in p.village ours then p :: ours_of ours rest else ours_of ours rest
let[@def] rec villages_in (l : pair list) : t list = match l with [] -> [] | p :: rest -> p.village :: villages_in rest
let[@def] rec gps_in (l : pair list) : t list = match l with [] -> [] | p :: rest -> p.gp :: gps_in rest
(* Those of step 2. *)
let[@def] rec added (ours : t list) (gps : t list) (l : pair list) : pair list =
  match l with [] -> [] | p :: rest -> if not (is_in p.village ours) && is_in p.gp gps then p :: added ours gps rest else added ours gps rest
(* The villages of step 3. *)
let[@def] rec left_out (covered : t list) (ours : t list) : pair list =
  match ours with [] -> [] | v :: rest -> if is_in v covered then left_out covered rest else { village = v; gp = m () } :: left_out covered rest

(* By the gram panchayat, M last, and then by the village. A pair has one kind, so the kind at the end never decides. *)
let[@def] before (r : row) (s : row) : bool =
  if r.at.gp = s.at.gp then (if r.at.village = s.at.village then r.kind < s.kind else r.at.village < s.at.village)
  else if s.at.gp = m () then true else if r.at.gp = m () then false else r.at.gp < s.at.gp
let[@def] same_row (r : row) (s : row) : bool = r.kind = s.kind && r.at.village = s.at.village && r.at.gp = s.at.gp
(* Into a sorted list, unless it is there. *)
let[@def] rec insert (r : row) (l : row list) : row list =
  match l with [] -> [ r ] | x :: rest -> if same_row r x then l else if before r x then r :: l else x :: insert r rest
let[@def] rec sorted (l : row list) : row list = match l with [] -> [] | r :: rest -> insert r (sorted rest)
let[@def] rec rows (kind : t) (l : pair list) (rest : row list) : row list = match l with [] -> rest | p :: more -> { kind; at = p } :: rows kind more rest

(* The gram panchayats of a village. *)
let[@def] rec gps_of (v : t) (l : pair list) : t list = match l with [] -> [] | p :: rest -> if p.village = v then p.gp :: gps_of v rest else gps_of v rest
let[@def] rec some_unlike (g : t) (l : t list) : bool = match l with [] -> false | h :: rest -> h <> g || some_unlike g rest
let[@def] has_two (l : t list) : bool = match l with [] -> false | g :: rest -> some_unlike g rest
(* How many different villages of [ours] have two or more in the pairs [l]. *)
let[@def] rec with_two (l : pair list) (ours : t list) : t =
  match ours with [] -> 0Z | v :: rest -> one_if (not (is_in v rest) && has_two (gps_of v l)) + with_two l rest

let[@def] rec told (l : row list) : t list = match l with [] -> [] | r :: rest -> r.kind :: r.at.village :: r.at.gp :: told rest
let[@def] all_rows (ours : t list) (source : pair list) : row list =
  let one = ours_of ours source in rows 1Z one (rows 2Z (added ours (gps_in one) source) (rows 3Z (left_out (villages_in one) ours) []))
let[@def] panchayats (list : t list) (source : line list) : t list =
  let ours = numbered list in let l = pairs source in unnumbered list :: with_two (ours_of ours l) ours :: told (sorted (all_rows ours l))

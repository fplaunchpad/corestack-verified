(* Sections 3, 4 and 6 to 12 of the rule: the figures of one watershed from its cells. Definition. [one] and [two] are the cells of the watershed in the
   first and the second layer of the section, in the order of README.md. *)
open Bigint
open Cell_spec

let[@def] put (f : figure) (rest : t list) : t list = f.v :: f.reason :: rest

(* {1 Section 3, area where cropping got worse}  one: fb fs, two: ds td ts all *)

let[@def] worse_area (one : cell list) (two : cell list) : figure =
  let l = [ at one 0Z; at one 1Z; at two 0Z; at two 1Z; at two 2Z ] in figure l (sum l)
(* [second] is 0 for all, 1 for less. *)
let[@def] low_yield (second : t) (limit : t) (one : cell list) (two : cell list) : figure =
  let fb = at one 0Z in let fs = at one 1Z in
  let other = if second = 1Z then [ at two 0Z; at two 1Z; at two 2Z ] else [ at two 3Z ] in
  figure (fb :: fs :: other) (one_if (num fb + num fs > limit && sum other > limit))
let[@def] worse (second : t) (limit : t) (one : cell list) (two : cell list) : t list = put (worse_area one two) (put (low_yield second limit one two) [])

(* {1 Section 4, change of tree cover}  one: up, two: down farm *)

let[@def] alone (c : cell) : figure = figure [ c ] (num c)
let[@def] trees (part : t) (one : cell list) (two : cell list) : t list =
  let down = at two 0Z in
  put (alone (at one 0Z)) (put (alone down) (put (alone (at two 1Z)) (put (figure [ down ] (nearest (part * num down) 100Z)) [])))

(* {1 Section 6, mean share of a land cover}  one: A x1 ... xn, two: C *)

let[@def] years_of (one : cell list) : cell list = match one with [] -> [] | _ :: years -> years
let[@def] mean_share (gaps : t) (area : cell) (years : cell list) : figure =
  let gap = gap_reason gaps years in
  if area.why <> 0Z then none area.why
  else if num area = 0Z then none 5Z
  else if gap <> 0Z then none gap
  else known (nearest (10_000Z * known_sum years) (knowns years * num area))
let[@def] cropped_share (area : cell) (c : cell) : figure = figure_if [ area; c ] (num area <> 0Z) (nearest (10_000Z * num c) (num area))
let[@def] shares (gaps : t) (one : cell list) (two : cell list) : t list =
  let area = at one 0Z in let years = years_of one in
  put (mean_share gaps area years) (knowns years :: places years :: put (cropped_share area (at two 0Z)) [])

(* {1 Section 7, watersheds upstream, and fires}  one: the list, two: fires *)

(* How many different numbers are in the list, without [w]. *)
let[@def] rec different (w : t) (l : t list) : t =
  match l with [] -> 0Z | v :: rest -> one_if (v <> w && not (is_in v rest)) + different w rest
let[@def] upstream (w : t) (c : cell) : figure =
  if c.why <> 0Z then none c.why else if is_in (m ()) (entries c) then none 4Z else known (different w (entries c))
let[@def] fires (quiet : t) (c : cell) : figure = if quiet = 1Z && c.why = 4Z then known 0Z else alone c
let[@def] water_and_fire (quiet : t) (w : t) (one : cell list) (two : cell list) : t list =
  put (upstream w (at one 0Z)) (put (fires quiet (at two 0Z)) [])

(* {1 Section 8, area low in a nutrient}  one: v1 ... v11, two: C *)

let[@def] rec falls (l : cell list) : bool =
  match l with [] -> false | v :: rest -> (match rest with [] -> false | w :: _ -> num w < num v || falls rest)
(* [edge] is 0 for with, 1 for below. *)
let[@def] is_low (edge : t) (t : t) (c : cell) : bool = if edge = 1Z then num c < t else num c <= t
let[@def] rec lows (edge : t) (t : t) (l : cell list) : t = match l with [] -> 0Z | c :: rest -> one_if (is_low edge t c) + lows edge t rest
(* The percents P1 to P11, with 0 before the first and 100 after the last. *)
let[@def] percent_of (j : t) : t =
  if j <= 0Z then 0Z else if j = 1Z then 5Z else if j = 2Z then 10Z else if j = 3Z then 20Z else if j = 4Z then 30Z else if j = 5Z then 40Z else if j = 6Z then 50Z
  else if j = 7Z then 60Z else if j = 8Z then 70Z else if j = 9Z then 80Z else if j = 10Z then 90Z else if j = 11Z then 95Z else 100Z
(* The percent as a fraction, whose divisor is above 0 when the values do not fall. *)
type fraction = { up : t; down : t }
let[@def] share_low (edge : t) (t : t) (l : cell list) : fraction =
  let j = lows edge t l in
  if j = 0Z then { up = 0Z; down = 1Z }
  else if j = 11Z then { up = 100Z; down = 1Z }
  else
    let v = num (at l (j - 1Z)) in let next = num (at l j) in let p = percent_of j in
    { up = p * (next - v) + (percent_of (j + 1Z) - p) * (t - v); down = next - v }
let[@def] rec with_last (l : cell list) (c : cell) : cell list = match l with [] -> [ c ] | d :: rest -> d :: with_last rest c
let[@def] nutrient (edge : t) (t : t) (one : cell list) (two : cell list) : t list =
  let x = share_low edge t one in let j = lows edge t one in let c = at two 0Z in let rises = not (falls one) in
  put (figure_if one rises (nearest (100Z * x.up) x.down))
    (put (figure_if one rises (percent_of j))
      (put (figure_if one rises (percent_of (j + 1Z)))
        (put (figure_if (with_last one c) rises (nearest (x.up * num c) (100Z * x.down))) [])))

(* {1 Section 9, mean area of trees, and loss and gain against it}  one: the areas of 2017, 2018 and 2019, two: d g *)

let[@def] mean_trees (gaps : t) (years : cell list) : figure =
  let gap = gap_reason gaps years in if gap <> 0Z then none gap else known (nearest (known_sum years) (knowns years))
(* A share of the mean: its reasons are that of the mean, that of its own cell, and 5 when the sum is 0. *)
let[@def] against_mean (gaps : t) (years : cell list) (c : cell) : figure =
  let gap = gap_reason gaps years in let x = known_sum years in
  if gap <> 0Z then none gap else figure_if [ c ] (x <> 0Z) (nearest (10_000Z * knowns years * num c) x)
let[@def] tree_shares (gaps : t) (one : cell list) (two : cell list) : t list =
  put (mean_trees gaps one) (knowns one :: places one :: put (against_mean gaps one (at two 0Z)) (put (against_mean gaps one (at two 1Z)) []))

(* {1 Section 10, length of the streams}  one: the list *)

let[@def] rec total (l : t list) : t = match l with [] -> 0Z | v :: rest -> v + total rest
let[@def] streams (one : cell list) : t list =
  let c = at one 0Z in
  put (if c.why <> 0Z then none c.why else if is_in (m ()) (entries c) then none 4Z else known (total (entries c))) []

(* {1 Section 11, area that was ever cropped}  one: s, and then the area for each of the years [ys] *)

(* The largest of the years up to [e], or [e] alone for [latest] = 0, whose area is known, with this area. *)
type taken = No_year | Year of t * t
let[@def] rec taken (latest : t) (e : t) (ys : t list) (areas : cell list) : taken =
  match ys, areas with
  | y :: ys, c :: areas ->
    let later = taken latest e ys areas in
    if c.why = 0Z && (if latest = 1Z then y <= e else y = e) then
      (match later with No_year -> Year (y, num c) | Year (z, _) -> if z < y then Year (y, num c) else later)
    else later
  | _ -> No_year
let[@def] ever_cropped (latest : t) (e : t) (ys : t list) (one : cell list) : t list =
  let s = at one 0Z in
  match taken latest e ys (years_of one) with
  | Year (y, area) -> put (known area) [ y ]
  | No_year -> put (figure [ s ] (10_000Z * num s)) [ (if s.why = 0Z then 0Z else m ()) ]

(* {1 Section 12, weeks of each class of drought}  one: the labels *)

let[@def] rec labels (k : t) (l : t list) : t = match l with [] -> 0Z | v :: rest -> one_if (v = k) + labels k rest
let[@def] rec other_labels (l : t list) : t = match l with [] -> 0Z | v :: rest -> one_if (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z) + other_labels rest
let[@def] weeks (one : cell list) : t list =
  let c = at one 0Z in let l = entries c in let is_season = match l with [] -> false | _ -> true in
  put (figure_if [ c ] is_season (labels 0Z l)) (put (figure_if [ c ] is_season (labels 1Z l)) (put (figure_if [ c ] is_season (labels 2Z l))
    (put (figure_if [ c ] is_season (labels 3Z l)) (put (figure_if [ c ] is_season (other_labels l)) []))))

(* {1 All sections}  [a] and [b] are the arguments of section [kind], [w] is the watershed, [ys] are the years of section 11. *)

let[@def] figures (kind : t) (a : t) (b : t) (ys : t list) (w : t) (one : cell list) (two : cell list) : t list =
  if kind = 2Z then (let c = at one 0Z in put (alone c) [])
  else if kind = 3Z then worse a b one two
  else if kind = 4Z then trees a one two
  else if kind = 6Z then shares a one two
  else if kind = 7Z then water_and_fire a w one two
  else if kind = 8Z then nutrient a b one two
  else if kind = 9Z then tree_shares a one two
  else if kind = 10Z then streams one
  else if kind = 11Z then ever_cropped a b ys one
  else weeks one

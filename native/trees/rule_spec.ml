(* What the rule says of one pixel, on numbers. Sections 3, 4 and 6. Definition.

   -1,000,000 is missing, and -9,999 is known to be no forest. *)

let[@def] missing (v : int) = v = -1_000_000

(* {1 Which pixels have trees} *)

let[@def] has_trees (c : int) = c = 6 || c = 13
let[@def] tree_of (c : int) = if missing c then -1_000_000 else if has_trees c then 1 else 0
(* The value 0 of a land cover is no data. *)
let[@def] known (c : int) = if c = 0 then -1_000_000 else c

let[@def] votes (v : int) (a : int) (b : int) (c : int) = (if a = v then 1 else 0) + (if b = v then 1 else 0) + (if c = v then 1 else 0)
let[@def] most_trees (a : int) (b : int) (c : int) = if 2 <= votes 1 a b c then 1 else if 2 <= votes 0 a b c then 0 else -1_000_000
let[@def] most_class (a : int) (b : int) (c : int) = if a = b || a = c then a else b

(* Entries 206 and 215. [vote]: 0 is tree and 1 is class. [keep] = 1: the class is not yet asked for trees. *)
let[@def] years (vote : int) (keep : int) (a : int) (b : int) (c : int) =
  if vote = 0 then most_trees (tree_of (known a)) (tree_of (known b)) (tree_of (known c))
  else let m = most_class (known a) (known b) (known c) in if keep = 1 then m else tree_of m

(* Entry 182. *)
let[@def] glc_forest (c : int) = c = 51 || c = 52 || c = 61 || c = 62 || c = 71 || c = 72 || c = 81 || c = 82 || c = 91 || c = 92 || c = 185
let[@def] glc_other (c : int) =
  c = 10 || c = 11 || c = 12 || c = 20 || c = 120 || c = 121 || c = 122 || c = 130 || c = 140 || c = 150 || c = 152 || c = 153
  || (181 <= c && c <= 187 && c <> 185) || c = 190 || c = 200 || c = 201 || c = 202 || c = 210 || c = 220
let[@def] glc (c : int) = if glc_forest c then 1 else if glc_other c then 0 else -1_000_000

(* {1 From 10 m to 25 m, entry 216}  A pixel of the old grid with its weight in quarters. *)

type part = { v : int; quarters : int }
(* How much is known, and how much has the value [k]. *)
let[@def] rec weight_known (l : part list) : int = match l with [] -> 0 | p :: rest -> (if missing p.v then 0 else p.quarters) + weight_known rest
let[@def] rec weight_of (k : int) (l : part list) : int = match l with [] -> 0 | p :: rest -> (if p.v = k then p.quarters else 0) + weight_of k rest
(* The class of 1 to [n] with the largest weight, and of several the smallest. *)
let[@def] rec heaviest (l : part list) (n : int) : int =
  if 1 < n then let k = heaviest l (n - 1) in if weight_of k l < weight_of n l then n else k else 1
[@@decreases let n : int = n in if 1 < n then n else 0]
let[@def] rec asked (l : part list) : part list = match l with [] -> [] | p :: rest -> { v = tree_of p.v; quarters = p.quarters } :: asked rest
(* [trees] = 1: the values are those of a map of trees, else classes. *)
let[@def] coarser (vote : int) (trees : int) (l : part list) =
  if weight_known l = 0 then -1_000_000
  else if vote = 1 then tree_of (heaviest l 13)
  else let l = if trees = 1 then l else asked l in if weight_known l < 2 * weight_of 1 l then 1 else 0

(* {1 Change of patches, entry 218}  0 small, 1 large, 2 no trees. *)

let[@def] change (a : int) (b : int) =
  if missing a || missing b then -1_000_000
  else if a = 0 then (if b = 0 then 0 else if b = 1 then 2 else 6)
  else if a = 1 then (if b = 0 then 3 else if b = 1 then 1 else 7)
  else (if b = 0 then 4 else if b = 1 then 5 else 8)

(* {1 Contexts of three years, entry 210}  [tie]: 0 is smallest and 1 is middle. *)

let[@def] contexts (tie : int) (a : int) (b : int) (c : int) =
  if not (missing a) && (a = b || a = c) then a
  else if not (missing b) && b = c then b
  else if missing a || missing b || missing c then -1_000_000
  else if tie = 1 then b else 0

(* {1 Density and height, entry 212}  [height]: 0 is density and 1 is height. [name]: 0 is drop and 1 is name. *)

(* [gaps]: 0 is none, where a missing value counts as 0, and 1 is open. *)
let[@def] filled (gaps : int) (v : int) = if gaps = 0 && missing v then 0 else v
let[@def] canopy (height : int) (gaps : int) (name : int) (v : int) (t : int) =
  let t = filled gaps t in
  if missing t then -1_000_000 else if t = 0 then -9_999 else if not (missing v) then v
  else if name = 0 then -9_999 else if height = 1 then 3 else 2

(* {1 Overall change, entry 213}  The lines of section 6 one after another. [clash]: 0 is order and 1 is open. *)

let[@def] one_side (c : int) = 2 <= c && c <= 5
let[@def] says (health : int) = health = -1 || health = 1 || health = 3 || health = 4 || health = 5
let[@def] contradict (loss : int) (gain : int) = (loss = 1 && gain <> 1) || (loss <> 1 && gain = 1) || (one_side loss && one_side gain)
let[@def] overall (clash : int) (gaps : int) (name : int) (loss : int) (gain : int) (health : int) =
  let loss = filled gaps loss in let gain = filled gaps gain in
  let r = -9_999 in
  let r = if gain = 1 then 0 else r in
  let r = if one_side loss then -2 else r in
  let r = if one_side gain then 2 else r in
  let r = if gain = 1 && says health then health else r in
  let r = if gain = 1 && missing health && name = 1 && r = 0 then 5 else r in
  let r = if clash = 1 && contradict loss gain then -1_000_000 else r in
  if missing loss || missing gain then -1_000_000 else r

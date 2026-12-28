(* Sections 3, 4 and 6 to 8 of the rule: the numbers that are given out. Definition. *)
open Bigint
open Cell_spec

(* {1 Section 3, which record belongs to which village} *)

let[@def] coverage (there : bool) (part : t) (whole : t) : figure = if not there then missing 1Z else if whole = 0Z then missing 5Z else known (nearest (1_000_000Z * part) whole)
let[@def] rec rows (l : look list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + rows rest
let[@def] rec unnumbered (l : look list) : t = match l with [] -> 0Z | x :: rest -> one_if (x.key_ < 1Z) + unnumbered rest
let[@def] rec matched (l : look list) : t = match l with [] -> 0Z | x :: rest -> one_if (x.state_ = 0Z) + matched rest
let[@def] rec comes (v : t) (l : look list) : bool = match l with [] -> false | x :: rest -> v = x.key_ || comes v rest
(* Each different number once; with [only] those that are matched. *)
let[@def] rec villages (only : bool) (l : look list) : t =
  match l with [] -> 0Z | x :: rest -> one_if (1Z <= x.key_ && (not only || x.state_ = 0Z) && not (comes x.key_ rest)) + villages only rest
(* The different keys of the lines that are in no row. *)
let[@def] rec unused (rows : look list) (l : line list) : t =
  match l with [] -> 0Z | x :: rest -> one_if (not (has_line x.key rest) && not (comes x.key rows)) + unused rows rest

let[@def] rec values (l : figure list) (rest : t list) : t list = match l with [] -> rest | c :: l -> put c (values l rest)
let[@def] rec row_values (l : look list) : t list = match l with [] -> [] | x :: rest -> x.state_ :: values x.cells (row_values rest)
let[@def] matching (records : layer) (l : look list) : t list =
  let there = (match records with Absent -> false | Lines _ -> true) in
  rows l :: unnumbered l :: matched l :: put (coverage there (matched l) (rows l))
    (villages false l :: villages true l :: put (coverage there (villages true l) (villages false l)) ((match records with Absent -> 0Z | Lines r -> unused l r) :: row_values l))

(* {1 Section 4, animals of a village} *)

(* With [quiet] = 1 a blank is 0 and known. *)
let[@def] hush (quiet : t) (c : figure) : figure = if quiet = 1Z && c.why = 4Z then known 0Z else c
let[@def] rec hushed (quiet : t) (l : figure list) : figure list = match l with [] -> [] | c :: rest -> hush quiet c :: hushed quiet rest
(* The cells from [j] up to and without [n]. *)
let[@def] rec part (l : figure list) (j : t) (n : t) : figure list = if j < n then at l j :: part l (j + 1Z) n else []
[@@decreases if j < n then n - j else 0Z]
let[@def] herd (quiet : t) (x : look) (rest : t list) : t list =
  let l = hushed quiet x.cells in let sum (j : t) (n : t) = total (part l j n) in
  put (sum 0Z 2Z) (put (sum 2Z 4Z) (put (sum 4Z 6Z) (put (sum 6Z 8Z) (put (sum 8Z 10Z)       (* cattle, buffalo, sheep, goats, pigs *)
    (put (sum 0Z 4Z) (put (sum 4Z 10Z) (put (sum 0Z 10Z) (knowns x.cells :: rest))))))))     (* large, small, all *)
let[@def] rec herds (quiet : t) (l : look list) : t list = match l with [] -> [] | x :: rest -> herd quiet x (herds quiet rest)

(* {1 Section 6, a summary for each group} *)

let[@def] group_of (x : line) : t = field x.fields 0Z
(* The smallest number first and M last. *)
let[@def] before (g : t) (h : t) : bool = if g = m () then false else h = m () || g < h
let[@def] rec insert (g : t) (l : t list) : t list = match l with [] -> [ g ] | h :: rest -> if g = h then l else if before g h then g :: l else h :: insert g rest
let[@def] rec sorted (l : t list) : t list = match l with [] -> [] | g :: rest -> insert g (sorted rest)
let[@def] rec groups_in (l : line list) : t list = match l with [] -> [] | x :: rest -> group_of x :: groups_in rest
(* The villages of the rows of group [g]. *)
let[@def] rec villages_of (g : t) (l : line list) : t list = match l with [] -> [] | x :: rest -> if group_of x = g then x.key :: villages_of g rest else villages_of g rest
(* The places: [each] is 0 for once and 1 for each. [seen] are the numbers of the places in front. *)
let[@def] rec places_of (each : t) (seen : t list) (l : t list) : t list =
  match l with [] -> [] | v :: rest -> if each <> 1Z && 1Z <= v && is_in v seen then places_of each seen rest else v :: places_of each (v :: seen) rest

let[@def] rec column (j : t) (l : look list) : figure list = match l with [] -> [] | x :: rest -> at x.cells j :: column j rest
(* The figure that names x and then p. *)
let[@def] product (x : figure) (p : figure) : figure = if x.why <> 0Z then missing x.why else if p.why <> 0Z then missing p.why else known (x.v * p.v)
let[@def] rec products (l : look list) : figure list = match l with [] -> [] | x :: rest -> product (at x.cells 1Z) (at x.cells 2Z) :: products rest
(* The people of the places whose x and p are known. *)
let[@def] rec weights (l : look list) : t =
  match l with [] -> 0Z | x :: rest -> (if (at x.cells 1Z).why = 0Z && (at x.cells 2Z).why = 0Z then (at x.cells 2Z).v else 0Z) + weights rest
let[@def] mean (gaps : t) (weigh : t) (l : look list) : figure =
  if weigh = 1Z then
    (let c = products l in let why = gap_reason gaps c in let p = weights l in
      if why <> 0Z then missing why else if p = 0Z then missing 5Z else known (nearest (known_sum c) p))
  else (let c = column 1Z l in let why = gap_reason gaps c in if why <> 0Z then missing why else known (nearest (known_sum c) (knowns c)))
let[@def] rec in_class (k : t) (l : figure list) : t = match l with [] -> 0Z | c :: rest -> one_if (c.why = 0Z && c.v = k) + in_class k rest

let[@def] group_numbers (gaps : t) (weigh : t) (g : t) (n : t) (l : look list) (rest : t list) : t list =
  let a = column 0Z l in let x = if weigh = 1Z then products l else column 1Z l in let c = column 3Z l in
  g :: n :: rows l :: matched l :: put (over (gap_reason gaps a) (known_sum a)) (knowns a :: put (mean gaps weigh l)
    (knowns x :: in_class 1Z c :: in_class 2Z c :: in_class 3Z c :: count c - knowns c :: rest))
let[@def] group (each : t) (gaps : t) (weigh : t) (lines : line list) (records : layer) (g : t) (rest : t list) : t list =
  let v = villages_of g lines in group_numbers gaps weigh g (length v) (looks records 4Z (places_of each [] v)) rest
let[@def] rec groups (each : t) (gaps : t) (weigh : t) (lines : line list) (records : layer) (l : t list) : t list =
  match l with [] -> [] | g :: rest -> group each gaps weigh lines records g (groups each gaps weigh lines records rest)

(* {1 Section 7, watersheds that are large enough} *)

type shed = { own : figure; shape : figure; label : figure }
let[@def] rec sheds (areas : layer) (terrain : layer) (w : t) (last : t) : shed list =
  if w <= last then { own = cell areas w 0Z; shape = cell areas w 1Z; label = cell terrain w 0Z } :: sheds areas terrain (w + 1Z) last else []
[@@decreases if w <= last then last - w + 1Z else 0Z]
let[@def] rec some_own (l : shed list) : bool = match l with [] -> false | s :: rest -> s.own.why = 0Z || some_own rest
(* [from] is 0 own, 1 shape, 2 each, 3 column. [column]: some watershed has an own area. *)
let[@def] area (from : t) (column : bool) (s : shed) : figure =
  if from = 0Z then s.own else if from = 1Z then s.shape else if from = 2Z then (if s.own.why = 0Z then s.own else s.shape) else if column then s.own else s.shape
let[@def] flag (least : t) (area : figure) (label : figure) (yes : bool) : figure =
  if area.why <> 0Z then missing area.why else if area.v <= least then known 0Z else if label.why <> 0Z then missing label.why else known (one_if yes)
let[@def] rec labelled (from : t) (least : t) (column : bool) (l : shed list) : t list =
  match l with
  | [] -> []
  | s :: rest ->
    let a = area from column s in let k = s.label.v in
    put a (put (flag least a s.label (k = 0Z || k = 1Z || k = 3Z)) (put (flag least a s.label (k = 0Z || k = 3Z)) (labelled from least column rest)))

(* {1 Section 8, lowest, highest and mean height} *)

let[@def] pixel (h : t) : figure = if h = m () then missing 4Z else known h
let[@def] rec pixels (l : line list) : figure list = match l with [] -> [] | x :: rest -> pixel x.key :: pixels rest
(* Of the known ones, M when there is none. *)
let[@def] rec lowest (l : figure list) : t =
  match l with [] -> m () | c :: rest -> let other = lowest rest in if c.why <> 0Z then other else if other = m () || c.v < other then c.v else other
let[@def] rec highest (l : figure list) : t =
  match l with [] -> m () | c :: rest -> let other = highest rest in if c.why <> 0Z then other else if other = m () || other < c.v then c.v else other
let[@def] relief (gaps : t) (map : layer) : t list =
  match map with
  | Absent -> put (missing 1Z) (put (missing 1Z) (put (missing 1Z) [ 0Z; 0Z ]))
  | Lines l ->
    let l = pixels l in let why = gap_reason gaps l in
    put (over why (10Z * lowest l)) (put (over why (10Z * highest l)) (put (if why <> 0Z then missing why else known (nearest (10Z * known_sum l) (knowns l))) [ knowns l; count l ]))

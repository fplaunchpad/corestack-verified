(* The watershed of a feature, section 4 of the rule. Definition. *)
open Form_spec
open Shape_spec
open Region_spec

let[@def] rec ring_corner (l : corner list list) : bool = match l with [] -> false | r :: later -> (match r with [] -> false | _ -> true) || ring_corner later
let[@def] rec has_corner (o : outline) : bool = match o with [] -> false | p :: later -> ring_corner p || has_corner later
let[@def] is_somewhere (f : place) : bool = match f with Nowhere -> false | At _ -> true | Shape o -> has_corner o

let[@def] whole (u : unit) : Area_spec.fraction = { Area_spec.n = 1Z; d = 1Z }
(* What lies in the region: an area, or 1 for a position that is in it. *)
let[@def] amount (f : place) (o : outline) : Area_spec.fraction =
  match f with Nowhere -> nothing () | At p -> if inside p o then whole () else nothing () | Shape r -> shared r o
let[@def] own (f : place) : Area_spec.fraction = match f with Nowhere -> nothing () | At _ -> whole () | Shape r -> area r
let[@def] touches (f : place) (o : outline) : bool = match f with Nowhere -> false | At p -> point_touches p o | Shape r -> touch r o

(* A region, what lies in it, and whether it can be given. *)
type met = { of_ : region; much : Area_spec.fraction; can : bool }
let[@def] met (pick : int) (f : place) (g : region) : met = let much = amount f g.shape in { of_ = g; much; can = (if pick = 1 then touches f g.shape else positive much) }
let[@def] rec all_met (pick : int) (f : place) (l : region list) : met list = match l with [] -> [] | g :: later -> met pick f g :: all_met pick f later
(* [g] is given and not [h]. *)
let[@def] beats (pick : int) (g : met) (h : met) : bool =
  if pick = 1 then g.of_.first < h.of_.first else larger g.much h.much || (not (larger h.much g.much) && g.of_.number < h.of_.number)
let[@def] rec best (pick : int) (l : met list) : met option =
  match l with [] -> None | g :: later -> (match best pick later with None -> if g.can then Some g else None | Some h -> if g.can && beats pick g h then Some g else Some h)
let[@def] rec others (number : int) (l : met list) : Bigint.t =
  match l with [] -> 0Z | h :: later -> Bigint.add (if h.of_.number <> number && positive h.much then 1Z else 0Z) (others number later)

let[@def] feature (pick : int) (r : region list) (f : place) : cell list =
  if not (is_somewhere f) then [ N 3Z; N 0Z; M; N 0Z ]
  else let l = all_met pick f r in
    match best pick l with None -> [ N 2Z; N 0Z; M; N 0Z ] | Some g -> [ N 1Z; N (big g.of_.number); share g.much (own f); N (others g.of_.number l) ]
let[@def] rec features (pick : int) (r : region list) (l : line list) : cell list list = match l with [] -> [] | h :: later -> feature pick r h.place :: features pick r later
let[@def] answer (q : question) : cell list list = features q.a (regions q.one) q.two

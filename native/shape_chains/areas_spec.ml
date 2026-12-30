(* Section 2 of rule_2.md: watersheds that are large enough. Definition, and also the code. The area of an outline is that of native/overlaps, and it is handed on
   as a fraction. The steps are those of section 3 of shapes/rule_1.md, which native/shapes has for whole areas: areas_laws.ml says that this is the same where
   the areas are whole. *)
open Bigint
open Land_spec

(* {1 The drawn area}  In cm2. A hundredth of a degree has 10^13 units. native/overlaps proves in Lean that the number below the line is above 0 and the area not
   below 0. The proofs here do not see that, so an area that was otherwise would be 0. *)

let[@def] units (u : unit) : t = 10_000_000_000_000Z
let[@def] fit (f : Area_spec.fraction) : Area_spec.fraction = if 0Z < f.Area_spec.d && 0Z <= f.Area_spec.n then f else { Area_spec.n = 0Z; d = 1Z }
let[@def] drawn_area (o : outline option) : Area_spec.fraction option = match o with None -> None | Some o -> Some (fit (Area_spec.area Area_spec.Steps (units ()) o))
let[@def] rec drawn_areas (l : outline option list) : Area_spec.fraction option list = match l with [] -> [] | o :: r -> drawn_area o :: drawn_areas r

(* {1 The steps} *)

(* Some watershed with a drawn area above 0 has a stored one. *)
let[@def] rec has_column (l : Area_spec.fraction option list) (s : t option list) : bool =
  match l, s with d :: l, v :: s -> (match d, v with Some d, Some _ -> 0Z < d.Area_spec.n || has_column l s | _ -> has_column l s) | _ -> false
type verdict = { reason : t; size_ : Area_spec.fraction option }
let[@def] whole (v : t option) : Area_spec.fraction option = match v with None -> None | Some v -> Some { Area_spec.n = v; d = 1Z }
let[@def] judged (source : t) (column : bool) (limit : t) (drawn : Area_spec.fraction option) (stored : t option) : verdict =
  match drawn with
  | None -> { reason = 1Z; size_ = None }
  | Some d ->
    if d.Area_spec.n = 0Z then { reason = 2Z; size_ = None }
    else
      let known = (match stored with None -> false | Some _ -> true) in
      let a = if source = 2Z then drawn else if source = 1Z then (if known then whole stored else drawn) else if column then whole stored else drawn in
      match a with None -> { reason = 3Z; size_ = None } | Some f -> { reason = (if f.Area_spec.n <= limit * f.Area_spec.d then 4Z else 0Z); size_ = a }
let[@def] rec judged_all (source : t) (column : bool) (limit : t) (l : Area_spec.fraction option list) (s : t option list) : verdict list =
  match l, s with d :: l, v :: s -> judged source column limit d v :: judged_all source column limit l s | _ -> []

(* {1 The answer} *)

(* The largest whole number that is at most f + 1/2. *)
let[@def] nearest (f : Area_spec.fraction) : t = (2Z * f.Area_spec.n + f.Area_spec.d) / (2Z * f.Area_spec.d)
let[@def] shown (f : Area_spec.fraction option) : t option = match f with None -> None | Some f -> Some (nearest f)
let[@def] rec verdicts_out (l : verdict list) : t option list = match l with [] -> [] | v :: r -> Some v.reason :: shown v.size_ :: verdicts_out r
(* The numbers of those that remain, from [i] on, and [rest] behind them. *)
let[@def] rec remaining (i : t) (l : verdict list) (rest : t option list) : t option list = match l with [] -> rest | v :: r -> if v.reason = 0Z then Some i :: remaining (i + 1Z) r rest else remaining (i + 1Z) r rest
let[@def] rec how_many_remain (l : verdict list) : t = match l with [] -> 0Z | v :: r -> (if v.reason = 0Z then 1Z else 0Z) + how_many_remain r
let[@def] areas_answer (q : sheds) : t option list =
  let d = drawn_areas q.lands in let v = judged_all q.source (has_column d q.stored) q.least d q.stored in Some (how_many_remain v) :: remaining 1Z v (verdicts_out v)

(* {1 What is refused}  11 Argument, 12 Size and 13 Range, the first that holds, and 0 for none. *)

let[@def] rec lands_size (l : outline option list) : t = match l with [] -> 0Z | o :: r -> (match o with None -> 0Z | Some o -> land_size o) + lands_size r
let[@def] rec lands_in (l : outline option list) : bool = match l with [] -> true | o :: r -> (match o with None -> true | Some o -> land_fits o) && lands_in r
let[@def] rec areas_in (l : t option list) : bool = match l with [] -> true | v :: r -> is_area v && areas_in r
let[@def] areas_refusal (q : sheds) : t =
  if not (in_ 0Z q.source 2Z && in_ 0Z q.least 100_000_000_000_000_000Z) then 11Z
  else if not (many q.lands <= 1_000_000Z && many q.stored = many q.lands && lands_size q.lands <= 100_000_000Z) then 12Z
  else if not (lands_in q.lands && areas_in q.stored) then 13Z else 0Z

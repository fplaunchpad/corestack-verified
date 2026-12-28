(* The two short rules, sections 7 and 8 of the rule. Definition only. *)
open Spec

(* {1 Rain minus evapotranspiration}  [n_years] years have 12 [n_years] + 6 months, from January on. *)

type water = { n_years : int; n_rain : int; rain : int list; n_pet : int; pet : int list }

let[@def] water_fault (w : water) =
  if w.n_years < 1 || 60 < w.n_years then 30
  else if w.n_rain <> 12 * w.n_years + 6 then 31
  else if w.n_pet <> 12 * w.n_years + 6 then 32
  else if not (within 0 10_000_000 w.rain) then 33
  else if not (within 0 10_000_000 w.pet) then 34
  else 0

let[@def] rec balance (rain : int list) (pet : int list) : int list =
  match rain, pet with r :: rain, e :: pet -> (if r = gone || e = gone then gone else r - e) :: balance rain pet | _ -> []

(* {1 The fire figures of a pixel} *)

type fires = { blank : int; n_power : int; power : int list; n_days : int; days : int list }

let[@def] fires_fault (f : fires) =
  if f.n_power < 1 || 60 < f.n_power then 40
  else if f.n_days <> f.n_power then 41
  else if not (flag f.blank) then 42
  else if not (within 0 10_000_000 f.power) then 43
  else if not (within 0 366 f.days) then 44
  else 0

let[@def] rec present (l : int list) = match l with [] -> 0 | v :: later -> (if v = gone then 0 else 1) + present later
let[@def] rec total (l : int list) = match l with [] -> 0 | v :: later -> (if v = gone then 0 else v) + total later
let[@def] rec largest (l : int list) = match l with [] -> gone | v :: later -> let m = largest later in if v = gone then m else if m = gone || m < v then v else m

(* The mean of a list times [by], over all [n] years or over those that are present. *)
let[@def] mean (blank : int) (n : int) (by : int) (l : int list) = if present l = 0 then gone else near (by * total l) (if blank = 1 then n else present l)

(* The mean and the largest power, and the mean of the days. *)
let[@def] fire_figures (f : fires) : int list = [mean f.blank f.n_power 100 f.power; largest f.power; mean f.blank f.n_power 1000 f.days]

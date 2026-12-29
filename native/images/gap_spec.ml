(* rule_2.md: the gaps in a series of dates. Definition.

   A question is [9 method x y marked least a b n] and [n] dates, each its day, its value and its mark. [method] is 0 for mean, where x is before and y after, and 1 for
   line, where x is reach and y is single, 0 for copy and 1 for none. Without marks [marked], [least] and every mark are 0. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Figure_spec

type dated = { day : t; worth : t option; mark : t }
let[@def] rec are_dates (l : word list) : bool = match l with [] -> true | Word (Some _) :: Word _ :: Word (Some _) :: rest -> are_dates rest | _ -> false
let[@def] rec dates_of (l : word list) : dated list = match l with Word (Some day) :: Word worth :: Word (Some mark) :: rest -> { day; worth; mark } :: dates_of rest | _ -> []

type series = { method_ : t; x : t; y : t; marked : t; least_ : t; by_ : t; over_by : t }

(* {1 Known values}  A value with a mark below [least] is dropped before anything is filled. *)

type point = { on : t; v_ : t }
let[@def] kept_value (q : series) (d : dated) : t option = if q.marked = 1Z && d.mark < q.least_ then None else d.worth
let[@def] rec points_of (q : series) (l : dated list) : point list =
  match l with [] -> [] | d :: rest -> (match kept_value q d with Some v_ -> { on = d.day; v_ } :: points_of q rest | None -> points_of q rest)

(* {1 Filling one date}  The value before the scale, the way or the reason, and a number. *)

type filled = { result : exact option; way : t; number_of_days : t }
let[@def] nothing (way : t) : filled = { result = None; way; number_of_days = 0Z }

(* [low] <= u < [high], added up, and how many there are. *)
let[@def] rec points_total (low : t) (high : t) (l : point list) : t = match l with [] -> 0Z | p :: rest -> if low <= p.on && p.on < high then p.v_ + points_total low high rest else points_total low high rest
let[@def] rec points_count (low : t) (high : t) (l : point list) : t = match l with [] -> 0Z | p :: rest -> if low <= p.on && p.on < high then 1Z + points_count low high rest else points_count low high rest
let[@def] by_mean (q : series) (l : point list) (day : t) : filled =
  let low = day - q.x in let high = day + q.y in let k = points_count low high l in
  if k = 0Z then nothing 4Z else { result = Some { over_ = points_total low high l; under = k }; way = 1Z; number_of_days = k }

(* The latest of the points with [low] <= u < [day], and the earliest with [day] < u <= [high]. *)
let[@def] rec latest_before (low : t) (day : t) (l : point list) : point option =
  match l with
  | [] -> None
  | p :: rest -> let more = latest_before low day rest in if low <= p.on && p.on < day then (match more with None -> Some p | Some r -> if p.on < r.on then more else Some p) else more
let[@def] rec earliest_after (day : t) (high : t) (l : point list) : point option =
  match l with
  | [] -> None
  | p :: rest -> let more = earliest_after day high rest in if day < p.on && p.on <= high then (match more with None -> Some p | Some r -> if r.on < p.on then more else Some p) else more
let[@def] by_line (q : series) (l : point list) (day : t) : filled =
  match latest_before (day - q.x) day l, earliest_after day (day + q.x) l with
  | Some p, Some r -> { result = Some { over_ = p.v_ * (r.on - p.on) + (r.v_ - p.v_) * (day - p.on); under = r.on - p.on }; way = 1Z; number_of_days = r.on - p.on }
  | Some p, None -> if q.y = 1Z then nothing 5Z else { result = Some { over_ = p.v_; under = 1Z }; way = 2Z; number_of_days = day - p.on }
  | None, Some r -> if q.y = 1Z then nothing 5Z else { result = Some { over_ = r.v_; under = 1Z }; way = 3Z; number_of_days = r.on - day }
  | None, None -> nothing 4Z
let[@def] fill (q : series) (l : point list) (d : dated) : filled =
  match kept_value q d with Some v -> { result = Some { over_ = v; under = 1Z }; way = 0Z; number_of_days = 0Z } | None -> if q.method_ = 0Z then by_mean q l d.day else by_line q l d.day

(* {1 The answer}  Three values for each date. *)

let[@def] result_of (q : series) (f : filled) : t option = match f.result with Some e -> Some (scaled q.by_ q.over_by e) | None -> None
let[@def] rec fill_all (q : series) (all : point list) (l : dated list) : t option list =
  match l with [] -> [] | d :: rest -> let f = fill q all d in result_of q f :: Some f.way :: Some f.number_of_days :: fill_all q all rest

let[@def] rec dates_many (l : dated list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + dates_many rest
let[@def] rec days_rise (l : dated list) : bool = match l with [] -> true | d :: rest -> is_day d.day && (match rest with [] -> true | e :: _ -> d.day < e.day) && days_rise rest
let[@def] rec worths_within (l : dated list) : bool = match l with [] -> true | d :: rest -> (match d.worth with Some v -> from_to (-1_000_000_000Z) v 1_000_000_000Z | None -> true) && worths_within rest
let[@def] rec marks_within (low : t) (high : t) (l : dated list) : bool = match l with [] -> true | d :: rest -> from_to low d.mark high && marks_within low high rest
let[@def] is_reach (v : t) : bool = from_to 0Z v 400Z
(* Reasons: 13 Size, 21 Date, 15 Value, 22 Mark, 23 Reach, 17 Scale. *)
let[@def] gap_refusal (q : series) (l : dated list) : t =
  if not (from_to 1Z (dates_many l) 1_000Z) then 13Z
  else if not (days_rise l) then 21Z
  else if not (worths_within l) then 15Z
  else if not (marks_within 0Z 10Z l && from_to 0Z q.least_ 10Z) then 22Z
  else if not (is_reach q.x && (q.method_ = 1Z || is_reach q.y)) then 23Z
  else if not (is_factor q.by_ && is_factor q.over_by) then 17Z
  else 0Z
let[@def] is_series (q : series) (l : dated list) : bool =
  is_choice q.method_ && is_choice q.marked && (q.method_ = 0Z || is_choice q.y) && (q.marked = 1Z || (q.least_ = 0Z && marks_within 0Z 0Z l))
let[@def] gap_reply (l : word list) : t option list =
  match l with
  | _ :: Word (Some method_) :: Word (Some x) :: Word (Some y) :: Word (Some marked) :: Word (Some least_) :: Word (Some by_) :: Word (Some over_by) :: Word (Some n) :: rest ->
    let q = { method_; x; y; marked; least_; by_; over_by } in let dates = dates_of rest in
    if not (are_dates rest && dates_many dates = n && is_series q dates) then refuse 2Z
    else let why = gap_refusal q dates in if why <> 0Z then refuse why else Some 0Z :: fill_all q (points_of q dates) dates
  | _ -> refuse 2Z

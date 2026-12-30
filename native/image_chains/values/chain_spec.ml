(* The question of sections 2, 4 and 5 of rule_9.md and how a line says it. Definition, and shared by both statements: [chain_words] is the format, and the laws say
   that [chain_in] finds the question of a line exactly when the line is [chain_words] for it. Lines, limits and the scale are those of native/image_values. *)
open Bigint
open Word_spec
open Asked_spec

(* [n] / 2^[e], or missing. *)
type stored = { n : t option; e : t }
type sensor = { masks : t list; for_p : line list; for_q : line list; range : limits option }
(* [made_by] is the number of the sensor, counted from 1. *)
type shot = { time : t; made_by : t; qualities : t option list; stored_p : stored; stored_q : stored }
(* The index of the two means, and the median and the mean of the indices. *)
type what = Of_means | Middle | Average | Squared
(* [way] to [zone] are the seven numbers that native/images has for a list of windows. [strict] is [below] = none, and [zeroed] is [zero] = zero. *)
type chain = { what : what; way : t; w2 : t; w3 : t; w4 : t; w5 : t; how : t; zone : t; strict : bool; zeroed : bool; scale : scale; sensors : sensor list; shots : shot list }

(* {1 Writing}  The words of a part, and behind them [l]. *)

let[@def] what_word (w : what) : word = Word (Some (match w with Of_means -> 1Z | Middle -> 2Z | Average -> 3Z | Squared -> 4Z))
let[@def] rec many_values (l : t option list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_values r
let[@def] rec many_sensors (l : sensor list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_sensors r
let[@def] rec many_shots (l : shot list) : t = match l with [] -> 0Z | _ :: r -> 1Z + many_shots r
let[@def] rec put_values (n : t option list) (l : word list) : word list = match n with [] -> l | v :: r -> Word v :: put_values r l
let[@def] put_stored (s : stored) (l : word list) : word list = Word s.n :: Word (Some s.e) :: l
let[@def] put_all_lines (n : line list) (l : word list) : word list = Word (Some (many_lines n)) :: put_lines n l
let[@def] put_sensor (s : sensor) (l : word list) : word list =
  Word (Some (many_numbers s.masks)) :: put_numbers s.masks (put_all_lines s.for_p (put_all_lines s.for_q (put_limits s.range l)))
let[@def] rec put_sensors (n : sensor list) (l : word list) : word list = match n with [] -> l | s :: r -> put_sensor s (put_sensors r l)
let[@def] put_shot (s : shot) (l : word list) : word list =
  Word (Some s.time) :: Word (Some s.made_by) :: Word (Some (many_values s.qualities)) :: put_values s.qualities (put_stored s.stored_p (put_stored s.stored_q l))
let[@def] rec put_shots (n : shot list) (l : word list) : word list = match n with [] -> l | s :: r -> put_shot s (put_shots r l)
let[@def] put_lists (c : chain) : word list = Word (Some (many_sensors c.sensors)) :: put_sensors c.sensors (Word (Some (many_shots c.shots)) :: put_shots c.shots [])
(* The words of a question. *)
let[@def] chain_words (c : chain) : word list =
  what_word c.what :: Word (Some c.way) :: Word (Some c.w2) :: Word (Some c.w3) :: Word (Some c.w4) :: Word (Some c.w5) :: Word (Some c.how) :: Word (Some c.zone)
  :: flag_word (not c.strict) :: flag_word c.zeroed :: Word (Some c.scale.a) :: Word (Some c.scale.b) :: put_lists c

(* {1 Reading}  A part, and the words behind it. *)

type got_values = { values_ : t option list; behind_values : word list }
type got_sensor = { sensor_ : sensor; behind_sensor : word list }
type got_sensors = { sensors_ : sensor list; behind_sensors : word list }
type got_shot = { shot_ : shot; behind_shot : word list }
type got_shots = { shots_ : shot list; behind_shots : word list }

let[@def] what_in (w : word) : what option =
  match w with Word (Some v) -> if v = 1Z then Some Of_means else if v = 2Z then Some Middle else if v = 3Z then Some Average else if v = 4Z then Some Squared else None | _ -> None
let[@def] rec take_values (n : t) (l : word list) : got_values option =
  if n = 0Z then Some { values_ = []; behind_values = l }
  else match l with Word v :: r -> (match take_values (n - 1Z) r with Some g -> Some { values_ = v :: g.values_; behind_values = g.behind_values } | None -> None) | _ -> None
let[@def] take_all_lines (l : word list) : got_lines option = match l with Word (Some n) :: r -> take_lines n r | _ -> None
let[@def] take_sensor (l : word list) : got_sensor option =
  match l with
  | Word (Some n) :: r ->
    (match take_numbers n r with
      | Some m ->
        (match take_all_lines m.behind_numbers with
          | Some p ->
            (match take_all_lines p.behind_lines with
              | Some q ->
                (match take_limits q.behind_lines with Some g -> Some { sensor_ = { masks = m.numbers_; for_p = p.lines_; for_q = q.lines_; range = g.limits_ }; behind_sensor = g.behind_limits } | None -> None)
              | None -> None)
          | None -> None)
      | None -> None)
  | _ -> None
let[@def] rec take_sensors (n : t) (l : word list) : got_sensors option =
  if n <= 0Z then (if n = 0Z then Some { sensors_ = []; behind_sensors = l } else None)
  else match take_sensor l with
    | Some g -> (match take_sensors (n - 1Z) g.behind_sensor with Some h -> Some { sensors_ = g.sensor_ :: h.sensors_; behind_sensors = h.behind_sensors } | None -> None)
    | None -> None
[@@decreases if n <= 0Z then 0Z else n]
let[@def] take_shot (l : word list) : got_shot option =
  match l with
  | Word (Some time) :: Word (Some made_by) :: Word (Some k) :: r ->
    (match take_values k r with
      | Some g ->
        (match g.behind_values with
          | Word n :: Word (Some e) :: Word m :: Word (Some f) :: r -> Some { shot_ = { time; made_by; qualities = g.values_; stored_p = { n; e }; stored_q = { n = m; e = f } }; behind_shot = r }
          | _ -> None)
      | None -> None)
  | _ -> None
let[@def] rec take_shots (n : t) (l : word list) : got_shots option =
  if n <= 0Z then (if n = 0Z then Some { shots_ = []; behind_shots = l } else None)
  else match take_shot l with
    | Some g -> (match take_shots (n - 1Z) g.behind_shot with Some h -> Some { shots_ = g.shot_ :: h.shots_; behind_shots = h.behind_shots } | None -> None)
    | None -> None
[@@decreases if n <= 0Z then 0Z else n]
(* The question with the arguments of [c] and the lists of [l]. *)
let[@def] lists_in (c : chain) (l : word list) : chain option =
  match l with
  | Word (Some n) :: r ->
    (match take_sensors n r with
      | Some g ->
        (match g.behind_sensors with
          | Word (Some m) :: r -> (match take_shots m r with Some h -> (match h.behind_shots with [] -> Some { c with sensors = g.sensors_; shots = h.shots_ } | _ :: _ -> None) | None -> None)
          | _ -> None)
      | None -> None)
  | _ -> None
(* The question of a line, or none. *)
let[@def] chain_in (l : word list) : chain option =
  match l with
  | k :: Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: Word (Some zone) :: u :: z :: Word (Some a) :: Word (Some b) :: r ->
    (match what_in k, flag_in u, flag_in z with
      | Some what, Some use, Some zeroed -> lists_in { what; way; w2; w3; w4; w5; how; zone; strict = not use; zeroed; scale = { a; b }; sensors = []; shots = [] } r
      | _ -> None)
  | _ -> None

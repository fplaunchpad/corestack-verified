(* A line says a question exactly when it is written for it. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec
open Reading_laws

let (what_is @ total) (w : what) : {u : unit | what_in (what_word w) === Some w} = what_word_def w; what_in_def (what_word w); match w with Of_means | Middle | Average | Squared -> ()
let (what_back @ total) (k : word) : {u : unit | match what_in k with Some w -> k === what_word w | None -> true} = what_in_def k; match what_in k with Some w -> what_word_def w | None -> ()
let rec (values_up @ total) (l : t option list) : {u : unit | 0Z <= many_values l} = many_values_def l; match l with [] -> () | _ :: r -> values_up r
let rec (sensors_up @ total) (l : sensor list) : {u : unit | 0Z <= many_sensors l} = many_sensors_def l; match l with [] -> () | _ :: r -> sensors_up r
let rec (shots_up @ total) (l : shot list) : {u : unit | 0Z <= many_shots l} = many_shots_def l; match l with [] -> () | _ :: r -> shots_up r

let rec (values_there @ total) (n : t option list) (l : word list) : {u : unit | take_values (many_values n) (put_values n l) === Some { values_ = n; behind_values = l }} =
  many_values_def n; put_values_def n l; take_values_def (many_values n) (put_values n l); match n with [] -> () | _ :: r -> values_up r; values_there r l
let rec (values_back @ total) (n : t) (l : word list) : {u : unit | match take_values n l with Some g -> l === put_values g.values_ g.behind_values && n = many_values g.values_ | None -> true} =
  take_values_def n l;
  match take_values n l with None -> () | Some g -> many_values_def g.values_; put_values_def g.values_ g.behind_values; if n = 0Z then () else (match l with Word _ :: r -> values_back (n - 1Z) r | _ -> ())
let (all_lines_there @ total) (n : line list) (l : word list) : {u : unit | take_all_lines (put_all_lines n l) === Some { lines_ = n; behind_lines = l }} = put_all_lines_def n l; take_all_lines_def (put_all_lines n l); lines_there n l
let (all_lines_back @ total) (l : word list) : {u : unit | match take_all_lines l with Some g -> l === put_all_lines g.lines_ g.behind_lines | None -> true} =
  take_all_lines_def l; match take_all_lines l with None -> () | Some g -> put_all_lines_def g.lines_ g.behind_lines; (match l with Word (Some n) :: r -> lines_back n r | _ -> ())
let (sensor_there @ total) (s : sensor) (l : word list) : {u : unit | take_sensor (put_sensor s l) === Some { sensor_ = s; behind_sensor = l }} =
  put_sensor_def s l; take_sensor_def (put_sensor s l); let g = put_limits s.range l in let q = put_all_lines s.for_q g in
  numbers_there s.masks (put_all_lines s.for_p q); all_lines_there s.for_p q; all_lines_there s.for_q g; limits_there s.range l
let (sensor_back @ total) (l : word list) : {u : unit | match take_sensor l with Some g -> l === put_sensor g.sensor_ g.behind_sensor | None -> true} =
  take_sensor_def l;
  match take_sensor l with
  | None -> ()
  | Some g ->
    put_sensor_def g.sensor_ g.behind_sensor;
    (match l with
      | Word (Some n) :: r -> numbers_back n r;
        (match take_numbers n r with
          | Some m -> all_lines_back m.behind_numbers; (match take_all_lines m.behind_numbers with Some p -> all_lines_back p.behind_lines; (match take_all_lines p.behind_lines with Some q -> limits_back q.behind_lines | None -> ()) | None -> ())
          | None -> ())
      | _ -> ())
let rec (sensors_there @ total) (n : sensor list) (l : word list) : {u : unit | take_sensors (many_sensors n) (put_sensors n l) === Some { sensors_ = n; behind_sensors = l }} =
  many_sensors_def n; put_sensors_def n l; take_sensors_def (many_sensors n) (put_sensors n l); match n with [] -> () | s :: r -> sensors_up r; sensor_there s (put_sensors r l); sensors_there r l
let rec (sensors_back @ total) (n : t) (l : word list) : {u : unit | match take_sensors n l with Some g -> l === put_sensors g.sensors_ g.behind_sensors && n = many_sensors g.sensors_ | None -> true} =
  take_sensors_def n l;
  match take_sensors n l with
  | None -> ()
  | Some g -> many_sensors_def g.sensors_; put_sensors_def g.sensors_ g.behind_sensors; if n <= 0Z then () else begin sensor_back l; match take_sensor l with Some h -> sensors_back (n - 1Z) h.behind_sensor | None -> () end
[@@decreases if n <= 0Z then 0Z else n]
let (shot_there @ total) (s : shot) (l : word list) : {u : unit | take_shot (put_shot s l) === Some { shot_ = s; behind_shot = l }} =
  put_shot_def s l; take_shot_def (put_shot s l); let q = put_stored s.stored_q l in values_there s.qualities (put_stored s.stored_p q); put_stored_def s.stored_p q; put_stored_def s.stored_q l
let (shot_back @ total) (l : word list) : {u : unit | match take_shot l with Some g -> l === put_shot g.shot_ g.behind_shot | None -> true} =
  take_shot_def l;
  match take_shot l with
  | None -> ()
  | Some g ->
    put_shot_def g.shot_ g.behind_shot; let s = g.shot_ in put_stored_def s.stored_p (put_stored s.stored_q g.behind_shot); put_stored_def s.stored_q g.behind_shot;
    (match l with Word (Some _) :: Word (Some _) :: Word (Some k) :: r -> values_back k r | _ -> ())
let rec (shots_there @ total) (n : shot list) (l : word list) : {u : unit | take_shots (many_shots n) (put_shots n l) === Some { shots_ = n; behind_shots = l }} =
  many_shots_def n; put_shots_def n l; take_shots_def (many_shots n) (put_shots n l); match n with [] -> () | s :: r -> shots_up r; shot_there s (put_shots r l); shots_there r l
let rec (shots_back @ total) (n : t) (l : word list) : {u : unit | match take_shots n l with Some g -> l === put_shots g.shots_ g.behind_shots && n = many_shots g.shots_ | None -> true} =
  take_shots_def n l;
  match take_shots n l with
  | None -> ()
  | Some g -> many_shots_def g.shots_; put_shots_def g.shots_ g.behind_shots; if n <= 0Z then () else begin shot_back l; match take_shot l with Some h -> shots_back (n - 1Z) h.behind_shot | None -> () end
[@@decreases if n <= 0Z then 0Z else n]

let (lists_there @ total) (b : chain) (c : {c : chain | c === { b with sensors = c.sensors; shots = c.shots }}) : {u : unit | lists_in b (put_lists c) === Some c} =
  put_lists_def c; lists_in_def b (put_lists c); sensors_there c.sensors (Word (Some (many_shots c.shots)) :: put_shots c.shots []); shots_there c.shots []
let (chain_is_read @ total) (c : chain) : {u : unit | chain_in (chain_words c) === Some c} =
  let l = chain_words c in chain_words_def c; chain_in_def l; what_is c.what; flag_is (not c.strict); flag_is c.zeroed; lists_there { c with sensors = []; shots = [] } c
let (lists_back @ total) (b : chain) (l : word list) : {u : unit | match lists_in b l with Some c -> l === put_lists c && c === { b with sensors = c.sensors; shots = c.shots } | None -> true} =
  lists_in_def b l;
  match lists_in b l with
  | None -> ()
  | Some c -> put_lists_def c; (match l with
    | Word (Some n) :: r -> sensors_back n r; (match take_sensors n r with Some g -> (match g.behind_sensors with Word (Some m) :: r -> shots_back m r | _ -> ()) | None -> ())
    | _ -> ())
let (line_is_written @ total) (l : word list) : {u : unit | match chain_in l with Some c -> l === chain_words c | None -> true} =
  chain_in_def l;
  match chain_in l with
  | None -> ()
  | Some c -> chain_words_def c; (match l with
    | k :: Word (Some way) :: Word (Some w2) :: Word (Some w3) :: Word (Some w4) :: Word (Some w5) :: Word (Some how) :: Word (Some zone) :: u :: z :: Word (Some a) :: Word (Some b) :: r ->
      what_back k; flag_back u; flag_back z;
      (match what_in k, flag_in u, flag_in z with Some what, Some use, Some zeroed -> lists_back { what; way; w2; w3; w4; w5; how; zone; strict = not use; zeroed; scale = { a; b }; sensors = []; shots = [] } r | _ -> ())
    | _ -> ())

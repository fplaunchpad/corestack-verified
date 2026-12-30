(* Section 2 of rule_10.md, step 4 and the refusals: from the values of the scenes to one figure for each window. Definition, and also the code. *)
open Bigint
open Word_spec
open Asked_spec
open Chain_spec

(* {1 The figures} *)

type valued = { moment : t; value : t option }
let[@def] rec all_valued (c : chain) (trees : tree list) (l : scene list) : valued list =
  match l with [] -> [] | s :: r -> let value = Scene_spec.value_of c trees s in { moment = s.at; value } :: all_valued c trees r
(* The scenes of a window, those of them with a value, and the sum of the values. *)
type found = { number : t; with_value : t; adds : t }
let[@def] rec found_in (w : Window_spec.window) (l : valued list) : found =
  match l with
  | [] -> { number = 0Z; with_value = 0Z; adds = 0Z }
  | s :: r ->
    let f = found_in w r in
    if not (Window_spec.is_in 0Z w s.moment) then f
    else (match s.value with None -> { f with number = f.number + 1Z } | Some v -> { number = f.number + 1Z; with_value = f.with_value + 1Z; adds = f.adds + v })
let[@def] why_of (f : found) : t = if f.number = 0Z then 1Z else if f.with_value = 0Z then 2Z else 0Z
(* The windows are pairs of numbers: the first day, and the day behind the last. Each has a figure, its reason and the two numbers of scenes. [n] is the number of trees. *)
let[@def] rec figures (c : chain) (n : t) (l : valued list) (days : t option list) : t option list =
  match days with
  | Some from :: Some behind :: r ->
    let f = found_in { Window_spec.from; behind } l in let why = why_of f in
    (if why = 0Z then Some (Cell_spec.nearest (f.adds * c.scale.a) (f.with_value * n * c.scale.b)) else None) :: Some why :: Some f.number :: Some f.with_value :: figures c n l r
  | _ -> []

(* {1 Which questions are refused} *)

let[@def] moment_in (v : t) : bool = 0Z <= v && v <= 10_000_000_000_000Z
let[@def] rec scenes_timed (l : scene list) : bool = match l with [] -> true | s :: r -> moment_in s.at && scenes_timed r
(* Each time is later than the one before it, which is [last]. *)
let[@def] rec weathers_timed (last : t) (l : weather list) : bool = match l with [] -> true | w :: r -> last < w.given_at && moment_in w.given_at && weathers_timed w.given_at r
let[@def] rec layers_in (l : four list list) : bool = match l with [] -> true | v :: r -> Range_spec.fours_in v && layers_in r
let[@def] rec weathers_in (l : weather list) : bool = match l with [] -> true | w :: r -> layers_in w.layers && weathers_in r
let[@def] rec pixels_of (c : chain) (l : scene list) : pixel list = match l with [] -> [] | s :: r -> Scene_spec.pixel_of c s :: pixels_of c r
let[@def] forest_of (trees : tree list) : forest list = [ { zone = 1Z; trees } ]
(* 13 Size, 14 Scene, 15 Time, 16 Weather, 17 Place, 18 Tree and 19 Scale, the first that holds, and 0 for none. *)
let[@def] refusal (c : chain) (trees : tree list) : t =
  if not (many c.scenes <= 100Z && many c.weathers <= 1_000Z && Range_spec.in_ 1Z c.side 4Z) then 13Z else if not (Range_spec.scenes_in (pixels_of c c.scenes)) then 14Z
  else if not (scenes_timed c.scenes && weathers_timed (-1Z) c.weathers) then 15Z else if not (weathers_in c.weathers) then 16Z
  else if not (Range_spec.in_ 0Z c.to_right 1_000_000_000Z && Range_spec.in_ 0Z c.upward 1_000_000_000Z) then 17Z else if not (Range_spec.forests_in (forest_of trees)) then 18Z
  else if not (Range_spec.scale_in c.scale) then 19Z else 0Z

(* Sections 6 to 8 of rule_4.md: the figures and the votes that come from the images of a year, by rule_1.md. Definition. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Vote_spec

(* {1 Windows}  Months are counted as in native/images. The year from July of [y] and a month are without their last day. The year of trees has it. *)

let[@def] short_window (k : t) (l : t) : window = { from = month_start k; behind = month_start l - 1Z }
let[@def] label_year (y : t) : window = short_window (count_of y 7Z) (count_of (y + 1Z) 7Z)

(* {1 Images of Sentinel-2}  A time, and the bands 3 (green), 4 (red) and 8 (near infrared). *)

type scene = { at_ : t; b3 : t option; b4 : t option; b8 : t option }
let[@def] rec are_scenes (l : word list) : bool = match l with [] -> true | Word (Some _) :: Word _ :: Word _ :: Word _ :: rest -> are_scenes rest | _ -> false
let[@def] rec scenes_of (l : word list) : scene list = match l with Word (Some at_) :: Word b3 :: Word b4 :: Word b8 :: rest -> { at_; b3; b4; b8 } :: scenes_of rest | _ -> []
(* The wet index is the difference of the bands 3 and 8, and green that of 8 and 4. It is 0 when both are 0. *)
let[@def] index_of (wet : bool) (x : scene) : t option = if wet then Value_spec.difference 1Z x.b3 x.b8 else Value_spec.difference 1Z x.b8 x.b4
let[@def] rec indices (wet : bool) (zone : t) (w : window) (l : scene list) : t option list =
  match l with [] -> [] | x :: rest -> if is_in zone w x.at_ then index_of wet x :: indices wet zone w rest else indices wet zone w rest
let[@def] top_of (l : t option list) : t option = match Figure_spec.known_values l with [] -> None | v :: rest -> Some (Figure_spec.largest (v :: rest))
let[@def] top_index (wet : bool) (zone : t) (w : window) (l : scene list) : t option = top_of (indices wet zone w l)

(* {1 The most frequent class}  With [tie] = low. *)

type usual = { class_is : t option; why_not : t }
let[@def] usual_in (zone : t) (w : window) (l : image list) : usual =
  match Class_spec.class_answer 0Z (inside zone w l) with class_is :: Some why_not :: _ -> { class_is; why_not } | _ -> { class_is = None; why_not = 1Z }

(* {1 The votes of a month} *)

(* A value of the radar, in millionths of a dB, is a vote for water when it is below -16 dB. *)
let[@def] rec voted (l : image list) : image list =
  match l with [] -> [] | x :: rest -> { time = x.time; value = vote_of x.value [ { low = -1_000_000_000_000Z; high = -16_000_001Z } ] } :: voted rest
let[@def] radar_vote (zone : t) (w : window) (l : image list) : t option = (usual_in zone w (voted l)).class_is
let[@def] wet_vote (zone : t) (w : window) (l : image list) : t option =
  let u = usual_in zone w l in if u.why_not = 1Z then Some 0Z else vote_of u.class_is [ { low = 0Z; high = 0Z } ]
(* The votes of the months [k], [k] + 1, [k] + 2 and [k] + 3. *)
let[@def] four_months (radar : bool) (zone : t) (k : t) (l : image list) : t option list =
  let v (i : t) = let w = short_window (k + i) (k + i + 1Z) in if radar then radar_vote zone w l else wet_vote zone w l in [ v 0Z; v 1Z; v 2Z; v 3Z ]

(* {1 What the images may be} *)

(* The first [n] words. *)
let[@def] rec up_to (n : t) (l : word list) : word list = if n <= 0Z then [] else match l with [] -> [] | w :: rest -> w :: up_to (n - 1Z) rest
let[@def] rec scene_times (l : scene list) : bool = match l with [] -> true | x :: rest -> is_time x.at_ && scene_times rest
let[@def] is_band (v : t option) : bool = is_between (-1_000_000_000Z) 1_000_000_000Z v
let[@def] rec scene_bands (l : scene list) : bool = match l with [] -> true | x :: rest -> is_band x.b3 && is_band x.b4 && is_band x.b8 && scene_bands rest
let[@def] rec radar_values (l : image list) : bool = match l with [] -> true | x :: rest -> is_allowed x.value && radar_values rest
(* The images of a question: those of the radar, of Sentinel-2 and of Dynamic World. *)
type images = { radar : image list; scenes : scene list; world : image list }
(* Reasons: 30 Year, 12 Zone, 13 Size, 14 Time, 15 Value, 18 Class. [r], [s] and [i] are the lengths of the three lists. *)
let[@def] images_refusal (y : t) (zone : t) (r : t) (s : t) (i : t) (x : images) : t =
  if not (from_to 1_970Z y 2_199Z) then 30Z
  else if not (is_zone zone) then 12Z
  else if not (r <= 100_000Z && s <= 10_000Z && i <= 100_000Z) then 13Z
  else if not (are_times x.radar && scene_times x.scenes && are_times x.world) then 14Z
  else if not (radar_values x.radar && scene_bands x.scenes) then 15Z
  else if not (Class_spec.are_classes x.world) then 18Z
  else 0Z
(* The words are [r] images of the radar, [s] of Sentinel-2 and [i] of Dynamic World, and nothing else. *)
let[@def] images_read (r : t) (s : t) (i : t) (l : word list) : images option =
  let one = up_to (2Z * r) l in let more = past (2Z * r) l in let two = up_to (4Z * s) more in let three = past (4Z * s) more in
  if 0Z <= r && 0Z <= s && 0Z <= i && words l = 2Z * r + 4Z * s + 2Z * i && are_images one && are_scenes two && are_images three
  then Some { radar = images_of one; scenes = scenes_of two; world = images_of three } else None

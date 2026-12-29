(* Labels from the images themselves, a second time. What the images give stands in the answer in front of what follows from it. *)
open Bigint
open Word_spec
open Plain
open Common_plain
open Row_plain
open Image_plain

(* {1 A label by steps}  Places: 1 y, 2 zone, 3 how many figures are given, 4 how many steps, 5 how many images of Sentinel-2, 6 how many of Dynamic World, 7 start,
   and from place 8 on the figures, the steps, and the two lists of images. *)

let[@def] label_images (l : word list) : t = Step_plain.place_behind l (8Z + number_at l 3Z) (number_at l 4Z)
let[@def] label_question (l : word list) : bool =
  let n = number_at l 3Z in let m = number_at l 4Z in
  all_numbers l 1Z 6Z && is_word l 7Z && 0Z <= n && 0Z <= m && all_words l 8Z n && Step_plain.steps_there l (8Z + n) m && images_there l (label_images l) 0Z (number_at l 5Z) (number_at l 6Z)
let[@def] label_checks (l : word list) : check list =
  let n = number_at l 3Z in let m = number_at l 4Z in let why = first_reason (images_checks l (number_at l 1Z) (number_at l 2Z) (label_images l) 0Z (number_at l 5Z) (number_at l 6Z)) in
  [ { code = 13Z; holds_ = 98Z <= n || 101Z <= m }; { code = 27Z; holds_ = wrong_at l 7Z 0Z 255Z }; { code = 28Z; holds_ = some_wrong l 8Z n (-1_000_000_000_000Z) 1_000_000_000_000Z };
    { code = 29Z; holds_ = Step_plain.odd_step l (8Z + n) m (n + 3Z) }; { code = why; holds_ = why <> 0Z } ]
let[@def] label_say (l : word list) (a : t option list) : bool =
  let n = number_at l 3Z in let k = july (number_at l 1Z) in let s = all_but_last (number_at l 2Z) k (k + 12Z) in let p = label_images l in let many = number_at l 5Z in
  match a with
  | _ :: usual :: wet :: green :: r ->
    usual_say s (words_from l (p + 4Z * many)) usual && top_say l true s p many wet && top_say l false s p many green
    && Step_plain.course_say l (8Z + n) (number_at l 4Z) (usual :: wet :: green :: values_at l 8Z n) (value_at l 7Z) r
  | _ -> false
let[@def] label_right (l : word list) (a : t option list) : bool = ends_right (label_question l) (label_checks l) (label_say l a) a

(* {1 Water}  Places: 1 gap, 2 dry, 3 y, 4 zone, 5 how many images of Sentinel-1, 6 of Sentinel-2, 7 of Dynamic World, and from place 8 on the three lists. *)

let[@def] water_images_question (l : word list) : bool =
  all_numbers l 1Z 7Z && not (outside 0Z (number_at l 1Z) 3Z) && not (outside 0Z (number_at l 2Z) 1Z) && images_there l 8Z (number_at l 5Z) (number_at l 6Z) (number_at l 7Z)
(* [votes] are those of month [k] and of the months behind it. *)
let[@def] rec radar_months (l : word list) (zone : t) (k : t) (votes : t option list) : bool =
  match votes with [] -> true | v :: rest -> radar_say l (all_but_last zone k (k + 1Z)) 8Z (number_at l 5Z) v && radar_months l zone (k + 1Z) rest
let[@def] rec wet_months (w : word list) (zone : t) (k : t) (votes : t option list) : bool =
  match votes with [] -> true | v :: rest -> wet_say (all_but_last zone k (k + 1Z)) w v && wet_months w zone (k + 1Z) rest
let[@def] water_images_say (l : word list) (a : t option list) : bool =
  let zone = number_at l 4Z in let k = july (number_at l 3Z) in let p = 8Z + 2Z * number_at l 5Z in let w = words_from l (p + 4Z * number_at l 6Z) in
  match a with
  | _ :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: index :: r ->
    radar_months l zone k [ v1; v2; v3; v4 ] && wet_months w zone (k + 4Z) [ v5; v6; v7; v8 ] && wet_months w zone (k + 8Z) [ v9; v10; v11; v12 ]
    && top_say l true (all_but_last zone k (k + 12Z)) p (number_at l 6Z) index
    && Water_plain.water_say (number_at l 1Z) (number_at l 2Z) index [ v1; v2; v3; v4 ] [ v5; v6; v7; v8 ] [ v9; v10; v11; v12 ] r
  | _ -> false
let[@def] water_images_right (l : word list) (a : t option list) : bool =
  ends_right (water_images_question l) (images_checks l (number_at l 3Z) (number_at l 4Z) 8Z (number_at l 5Z) (number_at l 6Z) (number_at l 7Z)) (water_images_say l a) a

(* {1 Trees}  Places 1 to 12 are those of tree_plain.ml, then 13 zone and 14 how many images of Dynamic World, which begin at place 15. *)

let[@def] trees_images_question (l : word list) : bool = Tree_plain.trees_words l && is_number l 13Z && is_number l 14Z && images_there l 15Z 0Z 0Z (number_at l 14Z)
let[@def] trees_images_checks (l : word list) : check list =
  let why = first_reason (images_checks l (number_at l 1Z) (number_at l 13Z) 15Z 0Z 0Z (number_at l 14Z)) in
  [ { code = 30Z; holds_ = Tree_plain.some_year l }; { code = 18Z; holds_ = some_wrong l 2Z 3Z 0Z 255Z }; { code = 25Z; holds_ = some_wrong l 8Z 3Z 1Z 3Z }; { code = why; holds_ = why <> 0Z } ]
(* This year has its last day, 30 June. *)
let[@def] trees_images_say (l : word list) (a : t option list) : bool =
  let k = july (number_at l 1Z) in
  match a with
  | _ :: world :: r -> usual_say { Class_plain.from_ = month_first k; behind_ = month_first (k + 12Z); zone_ = number_at l 13Z } (words_from l 15Z) world && Tree_plain.trees_say l world r
  | _ -> false
let[@def] trees_images_right (l : word list) (a : t option list) : bool = ends_right (trees_images_question l) (trees_images_checks l) (trees_images_say l a) a

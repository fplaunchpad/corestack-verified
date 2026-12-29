(* Labels from the images themselves: the answers of year_spec.ml are right by year_plain.ml, and no others are. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Row_spec
open Image_spec
open Year_spec
open Plain
open Common_plain
open Row_plain
open Image_plain
open Year_plain
open Common_laws
open Row_laws
open Image_laws

(* {1 What the first reason says} *)

let (images_good @ total) (l : word list) (y : t) (zone : t) (cloud : t) (p : t) (r : t) (n : t) (i : {i : t | first_reason (images_checks l y zone cloud p r n i) = 0Z}) :
    {u : unit | 1_970Z <= y && y <= 2_199Z && not (Image_plain.odd_values l p r 1Z 1_000_000_000_000Z) && not (Class_plain.odd_class (words_from l (p + 2Z * r + 6Z * n)))} =
  let w = words_from l (p + 2Z * r + 6Z * n) in images_checks_def l y zone cloud p r n i; outside_def 1_970Z y 2_199Z;
  let c1 = { code = 30Z; holds_ = outside 1_970Z y 2_199Z } in let c2 = { code = 12Z; holds_ = no_zone zone } in let c3 = { code = 13Z; holds_ = 100_001Z <= r || 10_001Z <= n || 100_001Z <= i } in
  let c4 = { code = 14Z; holds_ = odd_timed l p r 1Z || odd_timed l (p + 2Z * r) n 5Z || Window_plain.odd_time w } in
  let c5 = { code = 15Z; holds_ = outside 0Z cloud 100_000_000Z || Image_plain.odd_values l p r 1Z 1_000_000_000_000Z || odd_scenes l (p + 2Z * r) n } in let c6 = { code = 18Z; holds_ = Class_plain.odd_class w } in
  first_reason_def [ c1; c2; c3; c4; c5; c6 ]; first_reason_def [ c2; c3; c4; c5; c6 ]; Step_laws.four_checks c3 c4 c5 c6

(* {1 A label by steps} *)

let (label_checks_told @ total) (l : word list) :
    {u : unit | let n = number_at l 4Z in let m = number_at l 5Z in let why = first_reason (images_checks l (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (label_images l) 0Z (number_at l 6Z) (number_at l 7Z)) in
      first_reason (label_checks l) =
        (if 98Z <= n || 101Z <= m then 13Z else if wrong_at l 8Z 0Z 255Z then 27Z else if some_wrong l 9Z n (-1_000_000_000_000Z) 1_000_000_000_000Z then 28Z else if Step_plain.odd_step l (9Z + n) m (n + 3Z) then 29Z else why)} =
  let n = number_at l 4Z in let m = number_at l 5Z in let why = first_reason (images_checks l (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (label_images l) 0Z (number_at l 6Z) (number_at l 7Z)) in label_checks_def l;
  let c1 = { code = 13Z; holds_ = 98Z <= n || 101Z <= m } in let c2 = { code = 27Z; holds_ = wrong_at l 8Z 0Z 255Z } in let c3 = { code = 28Z; holds_ = some_wrong l 9Z n (-1_000_000_000_000Z) 1_000_000_000_000Z } in
  let c4 = { code = 29Z; holds_ = Step_plain.odd_step l (9Z + n) m (n + 3Z) } in let c5 = { code = why; holds_ = why <> 0Z } in first_reason_def [ c1; c2; c3; c4; c5 ]; Step_laws.four_checks c2 c3 c4 c5
(* The figures of the images and what follows from them, when nothing is refused. *)
let[@def] label_found (l : word list) (x : images) : t option list =
  let y = number_at l 1Z in let zone = number_at l 2Z in let cloud = number_at l 3Z in let n = number_at l 4Z in let w = label_year y in
  let usual = (usual_in zone w x.world).class_is in let wet = top_index true cloud zone w x.scenes in let green = top_index false cloud zone w x.scenes in
  Some 0Z :: usual :: wet :: green :: Step_spec.steps_answer (value_at l 8Z) (usual :: wet :: green :: values_at l 9Z n) (Step_spec.steps_of (number_at l 5Z) (words_from l (9Z + n)))
let (label_found_told @ total) (l : {l : word list | label_question l && first_reason (label_checks l) = 0Z}) : {u : unit | label_say l (label_found l (images_at l (label_images l) 0Z (number_at l 6Z)))} =
  let p = label_images l in let n = number_at l 4Z in let m = number_at l 5Z in let many = number_at l 6Z in let i = number_at l 7Z in let y = number_at l 1Z in let zone = number_at l 2Z in let cloud = number_at l 3Z in let x = images_at l p 0Z many in let a = label_found l x in
  label_checks_told l; label_question_def l; label_say_def l a; label_found_def l x; images_at_def l p 0Z many; images_there_def l p 0Z many i; images_good l y zone cloud p 0Z many i; label_images_def l; Step_laws.steps_are l (9Z + n) m;
  let k = july y in july_def y; let s = all_but_last zone k (k + 12Z) in let w = label_year y in label_year_is zone y; let world = words_from l (p + 6Z * many) in fine_words_def world; usual_told s zone w world; top_told l true cloud s zone w p many; top_told l false cloud s zone w p many;
  Step_laws.course_told l (9Z + n) m (n + 3Z) ((usual_in zone w x.world).class_is :: top_index true cloud zone w x.scenes :: top_index false cloud zone w x.scenes :: values_at l 9Z n) (value_at l 8Z)
let (label_told @ total) (l : word list) : {u : unit | label_right l (label_reply l)} =
  let a = label_reply l in label_right_def l a; label_reply_def l; label_question_def l; Window_laws.all_seven l; label_checks_told l; ends_right_def (label_question l) (label_checks l) (label_say l a) a;
  let n = number_at l 4Z in let m = number_at l 5Z in let s = number_at l 6Z in let i = number_at l 7Z in let y = number_at l 1Z in let zone = number_at l 2Z in let cloud = number_at l 3Z in let p = label_images l in label_images_def l;
  alone_told 2Z; alone_told 13Z; alone_told 27Z; alone_told 28Z; alone_told 29Z; words_from_def l 0Z; words_up l; place_is l 0Z; place_is l 1Z; place_is l 2Z; place_is l 3Z; place_is l 4Z; place_is l 5Z; place_is l 6Z; place_is l 7Z; place_is l 8Z;
  match l with
  | _ :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word _ :: _ ->
    if 0Z <= n && 0Z <= m then begin
      figures_are l 9Z n; past_is l 9Z n; Step_laws.steps_are l (9Z + n) m;
      if all_words l 9Z n && Step_plain.steps_there l (9Z + n) m then begin
        words_enough l 9Z n; Step_laws.behind_there l (9Z + n) m; images_read_is l p 0Z s i;
        if images_there l p 0Z s i then begin
          all_between_is l 9Z n (-1_000_000_000_000Z) 1_000_000_000_000Z; is_class_def (value_at l 8Z); between_is l 8Z 0Z 255Z; Step_laws.steps_fine l (9Z + n) m (n + 3Z); images_refusal_is l y zone cloud p 0Z s i;
          let x = images_at l p 0Z s in alone_told (images_refusal y zone cloud 0Z s i x); label_found_def l x; (match label_found l x with _ :: r -> begins_told r | [] -> ());
          if first_reason (label_checks l) = 0Z then label_found_told l else () end else () end else () end else ()
  | _ -> ()
let (label_one @ total) (l : word list) (a : {a : t option list | label_right l a}) (b : {b : t option list | label_right l b}) : {u : unit | a === b} =
  label_right_def l a; label_right_def l b;
  ends_one (label_question l) (label_checks l) a b (label_say l a) (label_say l b) (fun _ ->
    Window_laws.first_same a b; label_say_def l a; label_say_def l b; label_checks_told l; label_question_def l;
    let n = number_at l 4Z in let cloud = number_at l 3Z in let k = july (number_at l 1Z) in let s = all_but_last (number_at l 2Z) k (k + 12Z) in let p = label_images l in let many = number_at l 6Z in let i = number_at l 7Z in
    images_there_def l p 0Z many i; images_good l (number_at l 1Z) (number_at l 2Z) cloud p 0Z many i; let w = words_from l (p + 6Z * many) in fine_words_def w;
    match a, b with
    | _ :: u :: v :: g :: r, _ :: u' :: v' :: g' :: r' ->
      usual_one s w u u'; top_one l true cloud s p many v v'; top_one l false cloud s p many g g'; Step_laws.course_one l (9Z + n) (number_at l 5Z) (u :: v :: g :: values_at l 9Z n) (value_at l 8Z) r r'
    | _ -> ())

(* {1 Trees} *)

let (trees_checks_told @ total) (l : word list) :
    {u : unit | let why = first_reason (images_checks l (number_at l 1Z) (number_at l 13Z) 0Z 15Z 0Z 0Z (number_at l 14Z)) in
      first_reason (trees_images_checks l) = (if Tree_plain.some_year l then 30Z else if some_wrong l 2Z 3Z 0Z 255Z then 18Z else if some_wrong l 8Z 3Z 1Z 3Z then 25Z else why)} =
  let why = first_reason (images_checks l (number_at l 1Z) (number_at l 13Z) 0Z 15Z 0Z 0Z (number_at l 14Z)) in trees_images_checks_def l;
  Step_laws.four_checks { code = 30Z; holds_ = Tree_plain.some_year l } { code = 18Z; holds_ = some_wrong l 2Z 3Z 0Z 255Z } { code = 25Z; holds_ = some_wrong l 8Z 3Z 1Z 3Z } { code = why; holds_ = why <> 0Z }
let (trees_images_told @ total) (l : word list) : {u : unit | trees_images_right l (trees_images_reply l)} =
  let a = trees_images_reply l in trees_images_right_def l a; trees_images_reply_def l; trees_images_question_def l; trees_checks_told l; ends_right_def (trees_images_question l) (trees_images_checks l) (trees_images_say l a) a;
  let y = number_at l 1Z in let zone = number_at l 13Z in let i = number_at l 14Z in
  alone_told 2Z; words_from_def l 0Z; words_up l; place_is l 0Z; Tree_laws.words_twelve l; past_is l 1Z 12Z; place_is l 13Z; place_is l 14Z; amount_def l; is_class_def None; is_between_def 0Z 255Z None;
  match l with
  | [] -> ()
  | _ :: rest ->
    (match Tree_spec.trees_of rest, past 12Z rest with
     | Some q, Word (Some _) :: Word (Some _) :: _ ->
       images_read_is l 15Z 0Z 0Z i; Tree_laws.trees_fine l q; Tree_laws.same_trees_def l q; Tree_spec.trees_refusal_def q None; alone_told (Tree_spec.trees_refusal q None);
       if images_there l 15Z 0Z 0Z i then begin
         images_refusal_is l y zone 0Z 15Z 0Z 0Z i; let x = images_at l 15Z 0Z 0Z in images_at_def l 15Z 0Z 0Z; alone_told (images_refusal y zone 0Z 0Z 0Z i x); images_there_def l 15Z 0Z 0Z i;
         if first_reason (trees_images_checks l) = 0Z then begin
           images_good l y zone 0Z 15Z 0Z 0Z i; let w = words_from l 15Z in fine_words_def w; tree_year_is zone y; let k = july y in let s = { Class_plain.from_ = month_first k; behind_ = month_first (k + 12Z); zone_ = zone } in usual_told s zone (year_window y) w;
           let world = (usual_in zone (year_window y) x.world).class_is in begins_told (world :: Tree_spec.trees_answer q world); Tree_laws.trees_told l q world; trees_images_say_def l a end else () end else ()
     | _ -> ())
let (trees_images_one @ total) (l : word list) (a : {a : t option list | trees_images_right l a}) (b : {b : t option list | trees_images_right l b}) : {u : unit | a === b} =
  trees_images_right_def l a; trees_images_right_def l b;
  ends_one (trees_images_question l) (trees_images_checks l) a b (trees_images_say l a) (trees_images_say l b) (fun _ ->
    Window_laws.first_same a b; trees_images_say_def l a; trees_images_say_def l b; trees_checks_told l; trees_images_question_def l; let i = number_at l 14Z in images_there_def l 15Z 0Z 0Z i; images_good l (number_at l 1Z) (number_at l 13Z) 0Z 15Z 0Z 0Z i;
    let k = july (number_at l 1Z) in let w = words_from l 15Z in fine_words_def w;
    match a, b with
    | _ :: u :: r, _ :: u' :: r' -> usual_one { Class_plain.from_ = month_first k; behind_ = month_first (k + 12Z); zone_ = number_at l 13Z } w u u'; Tree_laws.trees_one l u r r'
    | _ -> ())

(* {1 Water} *)

let (is_short_vote @ total) (v : t option) (x : {x : t | match v with None -> true | Some y -> y = x && 0Z <= x && x <= 1Z}) : {u : unit | is_between 0Z 1Z v} = is_between_def 0Z 1Z v; from_to_def 0Z x 1Z
(* A vote of a month is a vote. *)
let (radar_vote_is @ total) (l : word list) (s : Class_plain.span) (p : t) (n : t) (v : {v : t option | radar_say l s p n v}) : {u : unit | is_between 0Z 1Z v} =
  radar_say_def l s p n v; let f = waves l s p n < 2Z * low_waves l s p n in flag_def f; is_short_vote v (flag f)
let (wet_vote_is @ total) (s : Class_plain.span) (w : word list) (v : {v : t option | wet_say s w v}) : {u : unit | is_between 0Z 1Z v} =
  wet_say_def s w v; let f = Class_plain.support s 0Z w = Class_plain.most s w w in flag_def f; is_value_def v 0Z; is_value_def v (flag f); is_gone_def v; is_between_def 0Z 1Z v; match v with None -> () | Some x -> from_to_def 0Z x 1Z
let (four_votes_is @ total) (a : {v : t option | is_between 0Z 1Z v}) (b : {v : t option | is_between 0Z 1Z v}) (c : {v : t option | is_between 0Z 1Z v}) (d : {v : t option | is_between 0Z 1Z v}) : {u : unit | Water_laws.four_votes [ a; b; c; d ]} =
  Water_laws.four_votes_def [ a; b; c; d ]; Vote_spec.all_votes_def [ a; b; c; d ]; all_between_def 0Z 1Z [ a; b; c; d ]; all_between_def 0Z 1Z [ b; c; d ]; all_between_def 0Z 1Z [ c; d ]; all_between_def 0Z 1Z [ d ]; all_between_def 0Z 1Z [];
  size_def [ a; b; c; d ]; size_def [ b; c; d ]; size_def [ c; d ]; size_def [ d ]; size_def []

(* The month [i] after month [k]. *)
let (radar_month @ total) (l : word list) (zone : t) (k : {k : t | 23_640Z <= k}) (r : {r : t | 0Z <= r && 9Z + 2Z * r <= amount l && all_timed l 9Z r 1Z && not (Image_plain.odd_values l 9Z r 1Z 1_000_000_000_000Z)}) :
    {u : unit | let v = radar_vote zone (short_window k (k + 1Z)) (images_of (pairs_at l 9Z r)) in radar_say l (all_but_last zone k (k + 1Z)) 9Z r v && is_between 0Z 1Z v} =
  let s = all_but_last zone k (k + 1Z) in let w = short_window k (k + 1Z) in short_is zone k (k + 1Z); radar_told l s zone w 9Z r; radar_vote_is l s 9Z r (radar_vote zone w (images_of (pairs_at l 9Z r)))
let (wet_month @ total) (w : {w : word list | fine_words w}) (zone : t) (k : {k : t | 23_640Z <= k}) :
    {u : unit | let v = wet_vote zone (short_window k (k + 1Z)) (images_of w) in wet_say (all_but_last zone k (k + 1Z)) w v && is_between 0Z 1Z v} =
  let s = all_but_last zone k (k + 1Z) in let win = short_window k (k + 1Z) in short_is zone k (k + 1Z); wet_told s zone win w; wet_vote_is s w (wet_vote zone win (images_of w))
(* Four votes that are said by the months. *)
let[@def] a_four (radar : bool) (l : word list) (w : word list) (zone : t) (k : t) (v : t option list) : bool =
  (match v with [ _; _; _; _ ] -> true | _ -> false) && Water_laws.four_votes v && (if radar then radar_months l zone k v else wet_months w zone k v)
let (radar_four @ total) (l : word list) (w : word list) (zone : t) (k : {k : t | 23_640Z <= k}) (r : {r : t | r = number_at l 6Z && 0Z <= r && 9Z + 2Z * r <= amount l && all_timed l 9Z r 1Z && not (Image_plain.odd_values l 9Z r 1Z 1_000_000_000_000Z)}) :
    {u : unit | a_four true l w zone k (four_months true zone k (images_of (pairs_at l 9Z r)))} =
  let im = images_of (pairs_at l 9Z r) in let v = four_months true zone k im in four_months_def true zone k im; a_four_def true l w zone k v; radar_month l zone k r; radar_month l zone (k + 1Z) r; radar_month l zone (k + 2Z) r; radar_month l zone (k + 3Z) r; radar_months_def l zone k v;
  match v with
  | [ a; b; c; d ] -> four_votes_is a b c d; radar_months_def l zone (k + 1Z) [ b; c; d ]; radar_months_def l zone (k + 2Z) [ c; d ]; radar_months_def l zone (k + 3Z) [ d ]; radar_months_def l zone (k + 4Z) []
  | _ -> ()
let (wet_four @ total) (l : word list) (w : {w : word list | fine_words w}) (zone : t) (k : {k : t | 23_640Z <= k}) : {u : unit | a_four false l w zone k (four_months false zone k (images_of w))} =
  let im = images_of w in let v = four_months false zone k im in four_months_def false zone k im; a_four_def false l w zone k v; wet_month w zone k; wet_month w zone (k + 1Z); wet_month w zone (k + 2Z); wet_month w zone (k + 3Z); wet_months_def w zone k v;
  match v with
  | [ a; b; c; d ] -> four_votes_is a b c d; wet_months_def w zone (k + 1Z) [ b; c; d ]; wet_months_def w zone (k + 2Z) [ c; d ]; wet_months_def w zone (k + 3Z) [ d ]; wet_months_def w zone (k + 4Z) []
  | _ -> ()
let rec (radar_months_one @ total) (l : word list) (zone : t) (k : t) (v : {v : t option list | radar_months l zone k v}) (v' : {v' : t option list | radar_months l zone k v' && size v = size v'}) : {u : unit | v === v'} =
  radar_months_def l zone k v; radar_months_def l zone k v'; size_def v; size_def v';
  match v, v' with a :: r, a' :: r' -> radar_one l (all_but_last zone k (k + 1Z)) 9Z (number_at l 6Z) a a'; radar_months_one l zone (k + 1Z) r r' | [], _ :: r -> values_up r | _ :: r, [] -> values_up r | _ -> ()
let (wet_one @ total) (s : Class_plain.span) (w : word list) (v : {v : t option | wet_say s w v}) (v' : {v' : t option | wet_say s w v'}) : {u : unit | v === v'} =
  wet_say_def s w v; wet_say_def s w v'; let f = flag (Class_plain.support s 0Z w = Class_plain.most s w w) in is_value_def v 0Z; is_value_def v' 0Z; is_value_def v f; is_value_def v' f; is_gone_def v; is_gone_def v'
let rec (wet_months_one @ total) (w : word list) (zone : t) (k : t) (v : {v : t option list | wet_months w zone k v}) (v' : {v' : t option list | wet_months w zone k v' && size v = size v'}) : {u : unit | v === v'} =
  wet_months_def w zone k v; wet_months_def w zone k v'; size_def v; size_def v';
  match v, v' with a :: r, a' :: r' -> wet_one (all_but_last zone k (k + 1Z)) w a a'; wet_months_one w zone (k + 1Z) r r' | [], _ :: r -> values_up r | _ :: r, [] -> values_up r | _ -> ()

let[@def] water_found (l : word list) (x : images) : t option list =
  let gap = number_at l 1Z in let dry = number_at l 2Z in let y = number_at l 3Z in let zone = number_at l 4Z in let cloud = number_at l 5Z in let k = count_of y 7Z in
  let first = four_months true zone k x.radar in let second = four_months false zone (k + 4Z) x.world in let third = four_months false zone (k + 8Z) x.world in let index = top_index true cloud zone (label_year y) x.scenes in
  Some 0Z :: four_put first (four_put second (four_put third (index :: Water_spec.water_answer gap dry index first second third)))
let (water_found_told @ total) (l : {l : word list | water_images_question l && first_reason (images_checks l (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) 9Z (number_at l 6Z) (number_at l 7Z) (number_at l 8Z)) = 0Z}) :
    {u : unit | water_images_say l (water_found l (images_at l 9Z (number_at l 6Z) (number_at l 7Z)))} =
  let r = number_at l 6Z in let n = number_at l 7Z in let i = number_at l 8Z in let y = number_at l 3Z in let zone = number_at l 4Z in let cloud = number_at l 5Z in let gap = number_at l 1Z in let dry = number_at l 2Z in
  let x = images_at l 9Z r n in let a = water_found l x in water_images_question_def l; water_found_def l x; water_images_say_def l a; images_at_def l 9Z r n; images_there_def l 9Z r n i; images_good l y zone cloud 9Z r n i; outside_def 0Z gap 3Z; outside_def 0Z dry 1Z;
  let p = 9Z + 2Z * r in let w = words_from l (p + 6Z * n) in fine_words_def w; let k = july y in july_is y; july_def y; let s = all_but_last zone k (k + 12Z) in label_year_is zone y; top_told l true cloud s zone (label_year y) p n;
  radar_four l w zone k r; wet_four l w zone (k + 4Z); wet_four l w zone (k + 8Z);
  let first = four_months true zone k x.radar in let second = four_months false zone (k + 4Z) x.world in let third = four_months false zone (k + 8Z) x.world in let index = top_index true cloud zone (label_year y) x.scenes in
  a_four_def true l w zone k first; a_four_def false l w zone (k + 4Z) second; a_four_def false l w zone (k + 8Z) third; let r3 = index :: Water_spec.water_answer gap dry index first second third in
  four_put_def third r3; four_put_def second (four_put third r3); four_put_def first (four_put second (four_put third r3)); Water_laws.water_told gap dry index first second third
let (all_eight @ total) (l : word list) :
    {u : unit | all_numbers l 1Z 8Z === (is_number l 1Z && is_number l 2Z && is_number l 3Z && is_number l 4Z && is_number l 5Z && is_number l 6Z && is_number l 7Z && is_number l 8Z)} =
  all_numbers_def l 1Z 8Z; all_numbers_def l 2Z 7Z; all_numbers_def l 3Z 6Z; all_numbers_def l 4Z 5Z; all_numbers_def l 5Z 4Z; all_numbers_def l 6Z 3Z; all_numbers_def l 7Z 2Z; all_numbers_def l 8Z 1Z; all_numbers_def l 9Z 0Z
let (water_images_told @ total) (l : word list) : {u : unit | water_images_right l (water_images_reply l)} =
  let a = water_images_reply l in water_images_right_def l a; water_images_reply_def l; water_images_question_def l; all_eight l; let y = number_at l 3Z in let zone = number_at l 4Z in let cloud = number_at l 5Z in let r = number_at l 6Z in let n = number_at l 7Z in let i = number_at l 8Z in
  let checks = images_checks l y zone cloud 9Z r n i in ends_right_def (water_images_question l) checks (water_images_say l a) a;
  alone_told 2Z; words_from_def l 0Z; words_up l; place_is l 0Z; place_is l 1Z; place_is l 2Z; place_is l 3Z; place_is l 4Z; place_is l 5Z; place_is l 6Z; place_is l 7Z; place_is l 8Z; range_is 0Z (number_at l 1Z) 3Z; range_is 0Z (number_at l 2Z) 1Z;
  match l with
  | _ :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: Word (Some _) :: _ ->
    images_read_is l 9Z r n i;
    if images_there l 9Z r n i then begin
      images_refusal_is l y zone cloud 9Z r n i; let x = images_at l 9Z r n in alone_told (images_refusal y zone cloud r n i x); water_found_def l x; (match water_found l x with _ :: r -> begins_told r | [] -> ());
      if water_images_question l && first_reason checks = 0Z then water_found_told l else () end else ()
  | _ -> ()
let (water_images_one @ total) (l : word list) (a : {a : t option list | water_images_right l a}) (b : {b : t option list | water_images_right l b}) : {u : unit | a === b} =
  water_images_right_def l a; water_images_right_def l b; let y = number_at l 3Z in let zone = number_at l 4Z in let cloud = number_at l 5Z in let r = number_at l 6Z in let n = number_at l 7Z in
  ends_one (water_images_question l) (images_checks l y zone cloud 9Z r n (number_at l 8Z)) a b (water_images_say l a) (water_images_say l b) (fun _ ->
    Window_laws.first_same a b; water_images_say_def l a; water_images_say_def l b; let k = july y in let p = 9Z + 2Z * r in let w = words_from l (p + 6Z * n) in
    match a, b with
    | _ :: v1 :: v2 :: v3 :: v4 :: v5 :: v6 :: v7 :: v8 :: v9 :: v10 :: v11 :: v12 :: x :: r, _ :: u1 :: u2 :: u3 :: u4 :: u5 :: u6 :: u7 :: u8 :: u9 :: u10 :: u11 :: u12 :: x' :: r' ->
      let four (a : t option) (b : t option) (c : t option) (d : t option) : {u : unit | size [ a; b; c; d ] = 4Z} = size_def [ a; b; c; d ]; size_def [ b; c; d ]; size_def [ c; d ]; size_def [ d ]; size_def [] in
      four v1 v2 v3 v4; four v5 v6 v7 v8; four v9 v10 v11 v12; four u1 u2 u3 u4; four u5 u6 u7 u8; four u9 u10 u11 u12;
      radar_months_one l zone k [ v1; v2; v3; v4 ] [ u1; u2; u3; u4 ]; wet_months_one w zone (k + 4Z) [ v5; v6; v7; v8 ] [ u5; u6; u7; u8 ]; wet_months_one w zone (k + 8Z) [ v9; v10; v11; v12 ] [ u9; u10; u11; u12 ];
      top_one l true (number_at l 5Z) (all_but_last zone k (k + 12Z)) p n x x'; Water_laws.water_one (number_at l 1Z) (number_at l 2Z) x [ v1; v2; v3; v4 ] [ v5; v6; v7; v8 ] [ v9; v10; v11; v12 ] r r'
    | _ -> ())

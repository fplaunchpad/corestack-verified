(* The figures and votes that image_spec.ml takes from the images are right by image_plain.ml, and no others are. *)
open Bigint
open Word_spec
open Cell_spec
open Window_spec
open Class_spec
open Row_spec
open Vote_spec
open Image_spec
open Plain
open Common_plain
open Class_plain
open Row_plain
open Image_plain
open Common_laws
open Row_laws

(* {1 Lists of images by their places}  An image of the radar is two words, and one of Sentinel-2 six. *)

let[@def] pairs_at (l : word list) (p : t) (n : t) : word list = up_to (2Z * n) (words_from l p)
let[@def] scenes_at (l : word list) (p : t) (n : t) : word list = up_to (6Z * n) (words_from l p)
let (up_one @ total) (l : word list) (p : {p : t | 0Z <= p && p < amount l}) (n : {n : t | 1Z <= n}) : {u : unit | match words_from l p with [] -> false | w :: _ -> up_to n (words_from l p) === w :: up_to (n - 1Z) (words_from l (p + 1Z))} =
  up_to_def n (words_from l p); step_on l p
let (pair_first @ total) (l : word list) (p : {p : t | 0Z <= p}) (n : {n : t | 1Z <= n && p + 2Z * n <= amount l}) :
    {u : unit | let w = pairs_at l p n in let more = pairs_at l (p + 2Z) (n - 1Z) in
      are_images w === (is_number l p && is_word l (p + 1Z) && are_images more)
      && (not (is_number l p && is_word l (p + 1Z)) || images_of w === { time = number_at l p; value = value_at l (p + 1Z) } :: images_of more)} =
  let w = pairs_at l p n in pairs_at_def l p n; pairs_at_def l (p + 2Z) (n - 1Z); up_one l p (2Z * n); up_one l (p + 1Z) (2Z * n - 1Z); are_images_def w; images_of_def w; place_is l p; place_is l (p + 1Z)
let (pair_none @ total) (l : word list) (p : t) : {u : unit | are_images (pairs_at l p 0Z) && images_of (pairs_at l p 0Z) === []} = pairs_at_def l p 0Z; up_to_def 0Z (words_from l p); are_images_def []; images_of_def []
let[@def] scene_at (l : word list) (p : t) : scene = { at_ = number_at l p; share = value_at l (p + 1Z); marks = value_at l (p + 2Z); b3 = value_at l (p + 3Z); b4 = value_at l (p + 4Z); b8 = value_at l (p + 5Z) }
let[@def] is_scene (l : word list) (p : t) : bool = is_number l p && is_word l (p + 1Z) && is_word l (p + 2Z) && is_word l (p + 3Z) && is_word l (p + 4Z) && is_word l (p + 5Z)
let (scene_first @ total) (l : word list) (p : {p : t | 0Z <= p}) (n : {n : t | 1Z <= n && p + 6Z * n <= amount l}) :
    {u : unit | let w = scenes_at l p n in let more = scenes_at l (p + 6Z) (n - 1Z) in are_scenes w === (is_scene l p && are_scenes more) && (not (is_scene l p) || scenes_of w === scene_at l p :: scenes_of more)} =
  let w = scenes_at l p n in scenes_at_def l p n; scenes_at_def l (p + 6Z) (n - 1Z); up_one l p (6Z * n); up_one l (p + 1Z) (6Z * n - 1Z); up_one l (p + 2Z) (6Z * n - 2Z); up_one l (p + 3Z) (6Z * n - 3Z); up_one l (p + 4Z) (6Z * n - 4Z); up_one l (p + 5Z) (6Z * n - 5Z);
  are_scenes_def w; scenes_of_def w; is_scene_def l p; scene_at_def l p; place_is l p; place_is l (p + 1Z); place_is l (p + 2Z); place_is l (p + 3Z); place_is l (p + 4Z); place_is l (p + 5Z)
let (scene_none @ total) (l : word list) (p : t) : {u : unit | are_scenes (scenes_at l p 0Z) && scenes_of (scenes_at l p 0Z) === []} = scenes_at_def l p 0Z; up_to_def 0Z (words_from l p); are_scenes_def []; scenes_of_def []
let (one_word @ total) (l : word list) (i : t) (low : t) (high : t) : {u : unit | all_words l i 1Z === is_word l i && some_wrong l i 1Z low high === wrong_at l i low high} = all_words_def l i 1Z; all_words_def l (i + 1Z) 0Z; some_wrong_def l i 1Z low high; some_wrong_def l (i + 1Z) 0Z low high
let (words_five @ total) (l : word list) (i : t) : {u : unit | all_words l i 5Z === (is_word l i && is_word l (i + 1Z) && is_word l (i + 2Z) && is_word l (i + 3Z) && is_word l (i + 4Z))} =
  all_words_def l i 5Z; all_words_def l (i + 1Z) 4Z; all_words_def l (i + 2Z) 3Z; all_words_def l (i + 3Z) 2Z; all_words_def l (i + 4Z) 1Z; all_words_def l (i + 5Z) 0Z
let (time_is @ total) (t : t) : {u : unit | is_time t === not (outside 0Z t 10_000_000_000_000Z)} = is_time_def t; range_is 0Z t 10_000_000_000_000Z

let rec (pairs_are @ total) (l : word list) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n && p + 2Z * n <= amount l}) :
    {u : unit | let w = pairs_at l p n in are_images w === all_timed l p n 1Z && (not (are_images w) || (are_times (images_of w) === not (odd_timed l p n 1Z) && radar_values (images_of w) === not (Image_plain.odd_values l p n 1Z 1_000_000_000_000Z)))} =
  let w = pairs_at l p n in let r = images_of w in all_timed_def l p n 1Z; odd_timed_def l p n 1Z; Image_plain.odd_values_def l p n 1Z 1_000_000_000_000Z; are_times_def r; radar_values_def r;
  if n = 0Z then pair_none l p
  else begin
    pair_first l p n; pairs_are l (p + 2Z) (n - 1Z); one_word l (p + 1Z) (0Z - 1_000_000_000_000Z) 1_000_000_000_000Z; time_is (number_at l p); Row_spec.is_allowed_def (value_at l (p + 1Z)); between_is l (p + 1Z) (-1_000_000_000_000Z) 1_000_000_000_000Z end
[@@decreases n]
let rec (scenes_are @ total) (l : word list) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n && p + 6Z * n <= amount l}) :
    {u : unit | let w = scenes_at l p n in are_scenes w === all_timed l p n 5Z && (not (are_scenes w) || (scene_times (scenes_of w) === not (odd_timed l p n 5Z) && scene_values (scenes_of w) === not (odd_scenes l p n)))} =
  let w = scenes_at l p n in let r = scenes_of w in all_timed_def l p n 5Z; odd_timed_def l p n 5Z; odd_scenes_def l p n; scene_times_def r; scene_values_def r;
  if n = 0Z then scene_none l p
  else begin
    scene_first l p n; is_scene_def l p; scene_at_def l p; scenes_are l (p + 6Z) (n - 1Z); words_five l (p + 1Z); Tree_laws.words_three l (p + 3Z) (-1_000_000_000Z) 1_000_000_000Z; time_is (number_at l p);
    is_share_def (value_at l (p + 1Z)); is_quality_def (value_at l (p + 2Z)); between_is l (p + 1Z) 0Z 100_000_000Z; between_is l (p + 2Z) 0Z 65_535Z;
    is_band_def (value_at l (p + 3Z)); is_band_def (value_at l (p + 4Z)); is_band_def (value_at l (p + 5Z)); between_is l (p + 3Z) (-1_000_000_000Z) 1_000_000_000Z; between_is l (p + 4Z) (-1_000_000_000Z) 1_000_000_000Z; between_is l (p + 5Z) (-1_000_000_000Z) 1_000_000_000Z end
[@@decreases n]

(* {1 The largest index} *)

let[@def] same_span (s : span) (zone : t) (w : window) : bool = s.from_ = w.from && s.behind_ = w.behind && s.zone_ = zone
let (seen_is @ total) (s : span) (zone : t) (w : {w : window | same_span s zone w}) (time : t) : {u : unit | is_in zone w time === votes_at s time} = same_span_def s zone w; votes_at_def s time; in_is zone w time
let (up_to_more @ total) (x : t) (y : {y : t | 0Z < x + y}) (r : {r : t | is_nearest (1_000_000Z * (x - y)) (x + y) r}) (m : {m : t | r <= m}) : {u : unit | 2Z * (1_000_000Z * (x - y)) < (2Z * m + 1Z) * (x + y)} =
  let q = x + y in is_nearest_def (1_000_000Z * (x - y)) q r; let _ : {u : unit | (2Z * m + 1Z) * q = 2Z * (r * q) + q + 2Z * ((m - r) * q) && 0Z <= (m - r) * q} = () in ()
let (not_above @ total) (x : t) (y : {y : t | 0Z < x + y}) (r : {r : t | is_nearest (1_000_000Z * (x - y)) (x + y) r}) (m : {m : t | 2Z * (1_000_000Z * (x - y)) < (2Z * m + 1Z) * (x + y)}) : {u : unit | r <= m} =
  let q = x + y in is_nearest_def (1_000_000Z * (x - y)) q r; if r <= m then () else begin Place_laws.apart m r q; let _ : {u : unit | (2Z * m + 1Z) * q = 2Z * (m * q) + q} = () in () end
(* The bits by a division and by taking 4,096 away are the same. *)
let rec (below_is @ total) (q : {q : t | 0Z <= q}) : {u : unit | let k = below_4096 q in 0Z <= k && k < 4_096Z && k = q mod 4_096Z} = below_4096_def q; if q < 4_096Z then () else below_is (q - 4_096Z)
[@@decreases q]
let (bits_are @ total) (q : t) : {u : unit | no_cloud_bits q === (0Z <= q && below_4096 q < 1_024Z)} = no_cloud_bits_def q; if 0Z <= q then below_is q else ()
let (seen_told @ total) (l : word list) (cloud : t) (p : t) : {u : unit | is_seen cloud (scene_at l p) === clear_at l cloud p} =
  let x = scene_at l p in scene_at_def l p; is_seen_def cloud x; clear_at_def l cloud p; value_at_def l (p + 1Z); value_at_def l (p + 2Z); bits_are (number_at l (p + 2Z))
(* The index of one image. *)
let (index_told @ total) (l : word list) (wet : bool) (cloud : t) (s : span) (p : {p : t | is_scene l p}) :
    {u : unit | match index_of wet cloud (scene_at l p) with None -> not (has_index l wet cloud s p) | Some r -> has_index l wet cloud s p === votes_at s (number_at l p) && index_is l wet p r && index_up_to l wet p r} =
  scene_at_def l p; is_scene_def l p; seen_told l cloud p; index_of_def wet cloud (scene_at l p); has_index_def l wet cloud s p; plus_place_def wet p; minus_place_def wet p; let i = plus_place wet p in let j = minus_place wet p in value_at_def l i; value_at_def l j;
  Value_spec.difference_def 1Z (value_at l i) (value_at l j); let x = number_at l i in let y = number_at l j in
  match index_of wet cloud (scene_at l p) with
  | None -> ()
  | Some r -> index_is_def l wet p r; index_up_to_def l wet p r; if x + y = 0Z then () else begin Place_laws.nearest_is (1_000_000Z * (x - y)) (x + y); up_to_more x y r r end
let (higher_more @ total) (l : word list) (wet : bool) (p : t) (r : t) (m : {m : t | r <= m}) : {u : unit | not (0Z <= number_at l (plus_place wet p) && 0Z <= number_at l (minus_place wet p) && index_up_to l wet p r) || index_up_to l wet p m} =
  index_up_to_def l wet p r; index_up_to_def l wet p m; let x = number_at l (plus_place wet p) in let y = number_at l (minus_place wet p) in
  if 0Z <= x && 0Z <= y && 0Z < x + y then begin let _ : {u : unit | (2Z * m + 1Z) * (x + y) = (2Z * r + 1Z) * (x + y) + 2Z * ((m - r) * (x + y)) && 0Z <= (m - r) * (x + y)} = () in () end else ()
let rec (none_higher_more @ total) (l : word list) (wet : bool) (cloud : t) (s : span) (r : t) (m : {m : t | r <= m}) (p : t) (n : {n : t | none_higher l wet cloud s r p n}) : {u : unit | none_higher l wet cloud s m p n} =
  none_higher_def l wet cloud s r p n; none_higher_def l wet cloud s m p n; if n <= 0Z then () else begin has_index_def l wet cloud s p; higher_more l wet p r m; none_higher_more l wet cloud s r m (p + 6Z) (n - 1Z) end
[@@decreases if n < 0Z then 0Z else n]
let rec (none_higher_any @ total) (l : word list) (wet : bool) (cloud : t) (s : span) (r : t) (p : t) (n : {n : t | no_index l wet cloud s p n}) : {u : unit | none_higher l wet cloud s r p n} =
  no_index_def l wet cloud s p n; none_higher_def l wet cloud s r p n; if n <= 0Z then () else none_higher_any l wet cloud s r (p + 6Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let rec (tops_told @ total) (l : word list) (wet : bool) (cloud : t) (s : span) (zone : t) (w : {w : window | same_span s zone w}) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n && p + 6Z * n <= amount l && all_timed l p n 5Z}) :
    {u : unit | let k = Figure_spec.known_values (indices wet cloud zone w (scenes_of (scenes_at l p n))) in match k with [] -> no_index l wet cloud s p n | _ :: _ -> let r = Figure_spec.largest k in none_higher l wet cloud s r p n && one_as_high l wet cloud s r p n} =
  let c = scenes_of (scenes_at l p n) in let g = indices wet cloud zone w c in let k = Figure_spec.known_values g in indices_def wet cloud zone w c; Figure_spec.known_values_def g; Figure_spec.largest_def k; no_index_def l wet cloud s p n; all_timed_def l p n 5Z;
  let r = Figure_spec.largest k in none_higher_def l wet cloud s r p n; one_as_high_def l wet cloud s r p n;
  if n = 0Z then begin scene_none l p; Figure_spec.known_values_def [] end
  else begin
    scene_first l p n; is_scene_def l p; words_five l (p + 1Z); scene_at_def l p; seen_is s zone w (number_at l p); has_index_def l wet cloud s p; index_told l wet cloud s p; tops_told l wet cloud s zone w (p + 6Z) (n - 1Z);
    let g' = indices wet cloud zone w (scenes_of (scenes_at l (p + 6Z) (n - 1Z))) in let k' = Figure_spec.known_values g' in
    match index_of wet cloud (scene_at l p) with
    | None -> Figure_spec.known_values_def (None :: g')
    | Some x ->
      Figure_spec.known_values_def (Some x :: g');
      if votes_at s (number_at l p) then begin
        higher_more l wet p x r;
        match k' with [] -> none_higher_any l wet cloud s r (p + 6Z) (n - 1Z) | _ :: _ -> none_higher_more l wet cloud s (Figure_spec.largest k') r (p + 6Z) (n - 1Z) end
      else () end
[@@decreases n]
let (top_told @ total) (l : word list) (wet : bool) (cloud : t) (s : span) (zone : t) (w : {w : window | same_span s zone w}) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n && p + 6Z * n <= amount l && all_timed l p n 5Z}) :
    {u : unit | top_say l wet cloud s p n (top_index wet cloud zone w (scenes_of (scenes_at l p n)))} =
  let c = scenes_of (scenes_at l p n) in top_index_def wet cloud zone w c; top_of_def (indices wet cloud zone w c); top_say_def l wet cloud s p n (top_index wet cloud zone w c); tops_told l wet cloud s zone w p n
let rec (as_high @ total) (l : word list) (wet : bool) (cloud : t) (s : span) (r : t) (m : t) (p : t) (n : {n : t | one_as_high l wet cloud s r p n && none_higher l wet cloud s m p n}) : {u : unit | r <= m && not (no_index l wet cloud s p n)} =
  one_as_high_def l wet cloud s r p n; none_higher_def l wet cloud s m p n; no_index_def l wet cloud s p n; has_index_def l wet cloud s p; index_is_def l wet p r; index_up_to_def l wet p m; let x = number_at l (plus_place wet p) in let y = number_at l (minus_place wet p) in
  if has_index l wet cloud s p && index_is l wet p r then (if x + y = 0Z then () else not_above x y r m) else as_high l wet cloud s r m (p + 6Z) (n - 1Z)
[@@decreases if n < 0Z then 0Z else n]
let (top_one @ total) (l : word list) (wet : bool) (cloud : t) (s : span) (p : t) (n : t) (v : {v : t option | top_say l wet cloud s p n v}) (v' : {v' : t option | top_say l wet cloud s p n v'}) : {u : unit | v === v'} =
  top_say_def l wet cloud s p n v; top_say_def l wet cloud s p n v';
  match v, v' with Some r, Some m -> as_high l wet cloud s r m p n; as_high l wet cloud s m r p n | Some r, None -> as_high l wet cloud s r r p n | None, Some m -> as_high l wet cloud s m m p n | None, None -> ()

(* {1 The most frequent class}  By the laws of native/images about a line of its own. *)

let[@def] fine_words (w : word list) : bool = Window_plain.are_pairs w && not (odd_class w)
(* No class has more votes than the most. *)
let (at_most_most @ total) (s : span) (w : {w : word list | fine_words w}) (d : {d : t | 0Z <= d && d <= 255Z}) : {u : unit | support s d w <= most s w w} =
  fine_words_def w; let v = Class_laws.cast s w in let c = Class_laws.most_reached v 0Z in Class_laws.most_is s w c w; Class_laws.tally_most v 0Z d; Class_laws.counts_are s d w; Class_laws.counts_are s c w; Class_laws.tally_most v 0Z c;
  Class_laws.votes_up d v; Class_laws.votes_up c v
let[@def] line_of (s : span) (w : word list) : word list = Word (Some 4Z) :: Word (Some s.from_) :: Word (Some s.behind_) :: Word (Some s.zone_) :: Word (Some 0Z) :: Word (Some 0Z) :: w
let (line_told @ total) (s : span) (w : word list) : {u : unit | let l = line_of s w in number_at l 1Z = s.from_ && number_at l 2Z = s.behind_ && number_at l 3Z = s.zone_ && number_at l 4Z = 0Z && words_from l 6Z === w} =
  let l = line_of s w in line_of_def s w; words_from_def l 0Z; place_is l 0Z; place_is l 1Z; place_is l 2Z; place_is l 3Z; place_is l 4Z; place_is l 5Z
let (usual_told @ total) (s : span) (zone : t) (win : {w : window | same_span s zone w}) (w : {w : word list | fine_words w}) :
    {u : unit | let x = usual_in zone win (images_of w) in usual_say s w x.class_is && (x.why_not = 1Z) === (Window_plain.number_in_window s.from_ s.behind_ s.zone_ w = 0Z)} =
  same_span_def s zone win; fine_words_def w; let found = inside zone win (images_of w) in let r = class_answer 0Z found in let l = line_of s w in let a = Some 0Z :: r in line_told s w; Class_laws.found_told l a; class_say_def l a; usual_in_def zone win (images_of w);
  let x = usual_in zone win (images_of w) in usual_say_def s w x.class_is; Window_laws.inside_are zone win w; many_def found; Class_laws.counts_are s 0Z w; Class_laws.cast_def s w; votes_of_def found; how_many_def (Class_laws.cast s w); (match found with [] -> () | _ :: more -> Window_laws.many_up more);
  match r with
  | [ c; Some why; votes; known; lead ] -> shows_def (Some why) 0Z; shows_def (Some why) 1Z; shows_def (Some why) 2Z
  | _ -> class_answer_def 0Z found
let (usual_one @ total) (s : span) (w : {w : word list | fine_words w}) (v : {v : t option | usual_say s w v}) (v' : {v' : t option | usual_say s w v'}) : {u : unit | v === v'} =
  usual_say_def s w v; usual_say_def s w v'; fine_words_def w;
  match v, v' with
  | Some c, Some d -> Class_laws.most_some s w; if c < d then Class_laws.lower_found s w d c w else if d < c then Class_laws.lower_found s w c d w else ()
  | _ -> ()

(* {1 A month of Dynamic World} *)

let rec (no_support @ total) (s : span) (w : {w : word list | fine_words w}) (c : {c : t | c < 0Z || 255Z < c}) : {u : unit | support s c w = 0Z} =
  fine_words_def w; Window_plain.are_pairs_def w; odd_class_def w; support_def s c w;
  match w with
  | Word (Some time) :: Word v :: rest -> fine_words_def rest; no_support s rest c; (match v with Some d -> outside_def 0Z d 255Z; flag_def (votes_at s time && d = c) | None -> ())
  | _ -> ()

let (wet_told @ total) (s : span) (zone : t) (win : {w : window | same_span s zone w}) (w : {w : word list | fine_words w}) : {u : unit | wet_say s w (wet_vote zone win (images_of w))} =
  let v = wet_vote zone win (images_of w) in wet_vote_def zone win (images_of w); let x = usual_in zone win (images_of w) in usual_told s zone win w; usual_say_def s w x.class_is; wet_say_def s w v; fine_words_def w; Tree_laws.one_range x.class_is 0Z 0Z;
  let m = most s w w in flag_def (support s 0Z w = m); some_told 0Z; some_told 1Z; is_gone_def v; is_value_def v 0Z;
  match x.class_is with
  | None -> ()
  | Some c -> Class_laws.most_some s w; at_most_most s w 0Z; if c < 0Z then no_support s w c else if 0Z < c && support s 0Z w = m then Class_laws.lower_found s w c 0Z w else ()

(* {1 A month of the radar}  The votes of the images as words of their own. *)

let[@def] rec vote_words (l : image list) : word list = match l with [] -> [] | x :: rest -> Word (Some x.time) :: Word x.value :: vote_words rest
let (radar_is @ total) (v : {v : t option | Row_spec.is_allowed v}) : {u : unit | vote_of v [ { low = -1_000_000_000_000Z; high = -16_000_001Z } ] === (match v with None -> None | Some x -> Some (if x < -16_000_000Z then 1Z else 0Z))} =
  Tree_laws.one_range v (-1_000_000_000_000Z) (-16_000_001Z); Row_spec.is_allowed_def v; is_between_def (-1_000_000_000_000Z) 1_000_000_000_000Z v; match v with None -> () | Some x -> from_to_def (-1_000_000_000_000Z) x 1_000_000_000_000Z
let rec (waves_are @ total) (s : span) (l : word list) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n && p + 2Z * n <= amount l && all_timed l p n 1Z && not (Image_plain.odd_values l p n 1Z 1_000_000_000_000Z)}) (c : t) :
    {u : unit | let g = voted (images_of (pairs_at l p n)) in let w = vote_words g in
      images_of w === g && fine_words w && voters s w = waves l s p n && support s 1Z w = low_waves l s p n && support s 0Z w = waves l s p n - low_waves l s p n && 0Z <= low_waves l s p n && low_waves l s p n <= waves l s p n && (c = 0Z || c = 1Z || support s c w = 0Z)} =
  let r = images_of (pairs_at l p n) in let g = voted r in let w = vote_words g in
  voted_def r; vote_words_def g; images_of_def w; fine_words_def w; Window_plain.are_pairs_def w; odd_class_def w; voters_def s w; support_def s 1Z w; support_def s 0Z w; support_def s c w; waves_def l s p n; low_waves_def l s p n; all_timed_def l p n 1Z; Image_plain.odd_values_def l p n 1Z 1_000_000_000_000Z;
  if n = 0Z then pair_none l p
  else begin
    pair_first l p n; let q = p + 1Z in one_word l q (0Z - 1_000_000_000_000Z) 1_000_000_000_000Z; Row_spec.is_allowed_def (value_at l q); between_is l q (-1_000_000_000_000Z) 1_000_000_000_000Z; radar_is (value_at l q); value_at_def l q; waves_are s l (p + 2Z) (n - 1Z) c;
    fine_words_def (vote_words (voted (images_of (pairs_at l (p + 2Z) (n - 1Z)))));
    let t = votes_at s (number_at l p) in let x = number_at l q in outside_def 0Z 0Z 255Z; outside_def 0Z 1Z 255Z; flag_def t; flag_def (t && is_number l q); flag_def (t && is_number l q && x < -16_000_000Z);
    let v = if x < -16_000_000Z then 1Z else 0Z in flag_def (t && v = 1Z); flag_def (t && v = 0Z); flag_def (t && v = c) end
[@@decreases n]
let (radar_told @ total) (l : word list) (s : span) (zone : t) (win : {w : window | same_span s zone w}) (p : {p : t | 0Z <= p}) (n : {n : t | 0Z <= n && p + 2Z * n <= amount l && all_timed l p n 1Z && not (Image_plain.odd_values l p n 1Z 1_000_000_000_000Z)}) :
    {u : unit | radar_say l s p n (radar_vote zone win (images_of (pairs_at l p n)))} =
  let im = images_of (pairs_at l p n) in let g = voted im in let w = vote_words g in let v = radar_vote zone win im in radar_vote_def zone win im; waves_are s l p n 0Z; usual_told s zone win w; usual_say_def s w v; radar_say_def l s p n v; fine_words_def w;
  match v with
  | None -> ()
  | Some c ->
    waves_are s l p n c; Class_laws.most_some s w; at_most_most s w 0Z; at_most_most s w 1Z; let all = waves l s p n in let low = low_waves l s p n in flag_def (all < 2Z * low);
    if c = 1Z && all - low = most s w w then Class_laws.lower_found s w 1Z 0Z w else ()
let (radar_one @ total) (l : word list) (s : span) (p : t) (n : t) (v : {v : t option | radar_say l s p n v}) (v' : {v' : t option | radar_say l s p n v'}) : {u : unit | v === v'} = radar_say_def l s p n v; radar_say_def l s p n v'

(* {1 Windows} *)

let (short_is @ total) (zone : t) (k : {k : t | 23_640Z <= k}) (m : {m : t | 23_640Z <= m}) : {u : unit | same_span (all_but_last zone k m) zone (short_window k m)} =
  let s = all_but_last zone k m in all_but_last_def zone k m; short_window_def k m; first_is k; first_is m; same_span_def s zone (short_window k m)
let (july_is @ total) (y : t) : {u : unit | count_of y 7Z = july y && count_of (y + 1Z) 7Z = july y + 12Z} = july_def y; count_of_def y 7Z; count_of_def (y + 1Z) 7Z
let (label_year_is @ total) (zone : t) (y : {y : t | 1_970Z <= y}) : {u : unit | same_span (all_but_last zone (july y) (july y + 12Z)) zone (label_year y)} = label_year_def y; july_is y; july_def y; short_is zone (july y) (july y + 12Z)
let (tree_year_is @ total) (zone : t) (y : {y : t | 1_970Z <= y}) : {u : unit | let k = july y in same_span { from_ = month_first k; behind_ = month_first (k + 12Z); zone_ = zone } zone (year_window y)} =
  let k = july y in year_window_def y; july_is y; july_def y; month_window_def k (k + 12Z); first_is k; first_is (k + 12Z); same_span_def { from_ = month_first k; behind_ = month_first (k + 12Z); zone_ = zone } zone (year_window y)

(* {1 The images of a line} *)

let[@def] images_at (l : word list) (p : t) (r : t) (n : t) : images = { radar = images_of (pairs_at l p r); scenes = scenes_of (scenes_at l (p + 2Z * r) n); world = images_of (words_from l (p + 2Z * r + 6Z * n)) }
let (images_read_is @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (r : t) (n : t) (i : t) :
    {u : unit | match images_read r n i (words_from l p) with None -> not (images_there l p r n i) | Some x -> images_there l p r n i && x === images_at l p r n} =
  let w = words_from l p in images_read_def r n i w; images_there_def l p r n i; images_at_def l p r n; amount_from l p; Place_laws.amount_up w;
  if 0Z <= r && 0Z <= n && 0Z <= i && amount l = p + 2Z * r + 6Z * n + 2Z * i then begin
    past_is l p (2Z * r); past_is l (p + 2Z * r) (6Z * n); pairs_at_def l p r; scenes_at_def l (p + 2Z * r) n; pairs_are l p r; scenes_are l (p + 2Z * r) n; Window_laws.images_are (words_from l (p + 2Z * r + 6Z * n)) end else ()
let (images_refusal_is @ total) (l : word list) (y : t) (zone : t) (cloud : t) (p : {p : t | 0Z <= p}) (r : t) (n : t) (i : {i : t | images_there l p r n i}) : {u : unit | images_refusal y zone cloud r n i (images_at l p r n) = first_reason (images_checks l y zone cloud p r n i)} =
  let x = images_at l p r n in let w = words_from l (p + 2Z * r + 6Z * n) in images_there_def l p r n i; images_at_def l p r n; images_refusal_def y zone cloud r n i x; images_checks_def l y zone cloud p r n i; is_share_def (Some cloud); is_between_def 0Z 100_000_000Z (Some cloud); range_is 0Z cloud 100_000_000Z; range_is 1_970Z y 2_199Z; zone_is zone;
  pairs_are l p r; scenes_are l (p + 2Z * r) n; Window_laws.times_are w; Class_laws.classes_fine w;
  let c1 = { code = 30Z; holds_ = outside 1_970Z y 2_199Z } in let c2 = { code = 12Z; holds_ = no_zone zone } in let c3 = { code = 13Z; holds_ = 100_001Z <= r || 10_001Z <= n || 100_001Z <= i } in
  let c4 = { code = 14Z; holds_ = odd_timed l p r 1Z || odd_timed l (p + 2Z * r) n 5Z || Window_plain.odd_time w } in
  let c5 = { code = 15Z; holds_ = outside 0Z cloud 100_000_000Z || Image_plain.odd_values l p r 1Z 1_000_000_000_000Z || odd_scenes l (p + 2Z * r) n } in let c6 = { code = 18Z; holds_ = odd_class w } in
  first_reason_def [ c1; c2; c3; c4; c5; c6 ]; first_reason_def [ c2; c3; c4; c5; c6 ]; Step_laws.four_checks c3 c4 c5 c6

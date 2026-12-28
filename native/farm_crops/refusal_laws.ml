(* The reason that [refusal] of question_spec.ml gives is the first that holds in the words of plain.ml, and it gives none when none holds. *)
open Bigint
open Land_spec
open Crop_spec
open Question_spec
open Plain
open Read_laws

(* {1 Watersheds} *)

let (off_is @ total) (c : corner) : {u : unit | on_map c === not (off_map c)} = on_map_def c; off_map_def c
let rec (corners_off @ total) (r : ring) : {u : unit | corners_right r === not (off_ring r)} = corners_right_def r; off_ring_def r; match r with [] -> () | c :: rest -> off_is c; corners_off rest
let rec (rings_off @ total) (p : part) : {u : unit | rings_right p === not (off_part p)} = rings_right_def p; off_part_def p; match p with [] -> () | r :: rest -> corners_off r; rings_off rest
let rec (parts_off @ total) (o : shed) : {u : unit | parts_right o === not (off_shed o)} = parts_right_def o; off_shed_def o; match o with [] -> () | p :: rest -> rings_off p; parts_off rest
let rec (sheds_off @ total) (l : shed list) : {u : unit | sheds_right l === not (off_land l)} = sheds_right_def l; off_land_def l; match l with [] -> () | o :: rest -> parts_off o; sheds_off rest

let (three_is @ total) (l : t list) (p : t) (n : t) : {u : unit | three_corners (corners_from l p n) === not (n <= 2Z)} =
  three_corners_def (corners_from l p n); corners_from_def l p n; corners_from_def l (p + 2Z) (n - 1Z); corners_from_def l (p + 2Z + 2Z) (n - 1Z - 1Z)
let rec (rings_thin @ total) (l : t list) (p : t) (n : t) : {u : unit | all_three (rings_from l p n) === not (thin_ring l p n)} =
  let r = rings_from l p n in rings_from_def l p n; all_three_def r; thin_ring_def l p n; if n < 1Z then () else begin three_is l (p + 1Z) (number_at l p); rings_thin l (ring_end l p) (n - 1Z) end
[@@decreases if n < 0Z then 0Z else n]
let rec (parts_thin @ total) (l : t list) (p : t) (n : t) : {u : unit | all_shaped (parts_from l p n) === not (thin_part l p n)} =
  let r = parts_from l p n in parts_from_def l p n; all_shaped_def r; thin_part_def l p n;
  if n < 1Z then () else begin let k = number_at l p in let q = rings_from l (p + 1Z) k in part_shaped_def q; rings_from_def l (p + 1Z) k; rings_thin l (p + 1Z) k; parts_thin l (rings_end l (p + 1Z) k) (n - 1Z) end
[@@decreases if n < 0Z then 0Z else n]
let rec (sheds_thin @ total) (l : t list) (p : t) (n : t) : {u : unit | sheds_shaped (sheds_from l p n) === not (thin_shed l p n)} =
  let r = sheds_from l p n in sheds_from_def l p n; sheds_shaped_def r; thin_shed_def l p n;
  if n < 1Z then () else begin let k = number_at l p in let q = parts_from l (p + 1Z) k in shed_shaped_def q; parts_from_def l (p + 1Z) k; parts_thin l (p + 1Z) k; sheds_thin l (parts_end l (p + 1Z) k) (n - 1Z) end
[@@decreases if n < 0Z then 0Z else n]

let rec (points_off @ total) (l : t list) (p : t) (n : {n : t | 0Z <= n && amount l = p + 2Z * n}) :
    {u : unit | corners_right (corners_from l p n) === not (one_out l p 2Z (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z 0Z || one_out l (p + 1Z) 2Z (-90_000_000_000_000_000Z) 90_000_000_000_000_000Z 0Z)} =
  let r = corners_from l p n in corners_from_def l p n; corners_right_def r; one_out_def l p 2Z (-180_000_000_000_000_000Z) 180_000_000_000_000_000Z 0Z; one_out_def l (p + 1Z) 2Z (-90_000_000_000_000_000Z) 90_000_000_000_000_000Z 0Z;
  if n < 1Z then () else begin corner_at_def l p; on_map_def (corner_at l p); points_off l (p + 2Z) (n - 1Z) end
[@@decreases n]

(* {1 Records} *)

type lot = {n : t | 0Z <= n}
let rec (farms_out @ total) (l : t list) (p : t) (n : {n : lot | amount l = p + 5Z * n}) : {u : unit | farms_right (shapes_from l p n) === not (one_out l p 5Z 0Z 1_000_000_000Z 0Z)} =
  let r = shapes_from l p n in shapes_from_def l p n; farms_right_def r; one_out_def l p 5Z 0Z 1_000_000_000Z 0Z; if n < 1Z then () else begin shape_at_def l p; farms_out l (p + 5Z) (n - 1Z) end
[@@decreases n]
let rec (insides_out @ total) (l : t list) (p : t) (n : {n : lot | amount l = p + 5Z * n}) : {u : unit | insides_right (shapes_from l p n) === not (one_out l (p + 1Z) 5Z 0Z 1Z 0Z)} =
  let r = shapes_from l p n in shapes_from_def l p n; insides_right_def r; one_out_def l (p + 1Z) 5Z 0Z 1Z 0Z; if n < 1Z then () else begin shape_at_def l p; insides_out l (p + 5Z) (n - 1Z) end
[@@decreases n]
let[@def transparent] big (u : unit) : t = 1_000_000_000_000_000_000Z
let (missing_is @ total) (low : t) (v : t) (high : t) : {u : unit | right_or_missing low v high === (v = gone () || inside low v high)} = right_or_missing_def low v high; missing_def ()
let rec (values_out @ total) (l : t list) (p : t) (n : {n : lot | amount l = p + 5Z * n}) :
    {u : unit | values_right (shapes_from l p n) === not (one_out l (p + 2Z) 5Z (-1_000_000_000_000Z) 1_000_000_000_000Z (gone ()) || one_out l (p + 3Z) 5Z 0Z (big ()) (gone ()) || one_out l (p + 4Z) 5Z 0Z (big ()) (gone ()))} =
  let r = shapes_from l p n in shapes_from_def l p n; values_right_def r;
  one_out_def l (p + 2Z) 5Z (-1_000_000_000_000Z) 1_000_000_000_000Z (gone ()); one_out_def l (p + 3Z) 5Z 0Z (big ()) (gone ()); one_out_def l (p + 4Z) 5Z 0Z (big ()) (gone ());
  if n < 1Z then () else begin
    shape_at_def l p; let s = shape_at l p in value_right_def s; missing_is (-1_000_000_000_000Z) s.seen 1_000_000_000_000Z; missing_is 0Z s.sure (big ()); missing_is 0Z s.area (big ()); values_out l (p + 5Z) (n - 1Z) end
[@@decreases n]

(* {1 Predictions} *)

let rec (fields_out @ total) (l : t list) (p : t) (n : {n : lot | amount l = p + 9Z * n}) : {u : unit | fields_right (predictions_from l p n) === not (one_out l p 9Z 0Z 1_000_000_000Z 0Z)} =
  let r = predictions_from l p n in predictions_from_def l p n; fields_right_def r; one_out_def l p 9Z 0Z 1_000_000_000Z 0Z; if n < 1Z then () else begin prediction_at_def l p; fields_out l (p + 9Z) (n - 1Z) end
[@@decreases n]
let[@def transparent] time_out (l : t list) (p : t) : bool = one_out l p 9Z (-2_208_988_800Z) 4_102_444_799Z 0Z
let rec (times_out @ total) (l : t list) (p : t) (n : {n : lot | amount l = p + 9Z * n}) : {u : unit | times_right (predictions_from l p n) === not (time_out l (p + 1Z) || time_out l (p + 2Z))} =
  let r = predictions_from l p n in predictions_from_def l p n; times_right_def r; one_out_def l (p + 1Z) 9Z (-2_208_988_800Z) 4_102_444_799Z 0Z; one_out_def l (p + 2Z) 9Z (-2_208_988_800Z) 4_102_444_799Z 0Z;
  if n < 1Z then () else begin prediction_at_def l p; let s = prediction_at l p in time_right_def s.from; time_right_def s.upto; times_out l (p + 9Z) (n - 1Z) end
[@@decreases n]
let[@def transparent] crop_out (l : t list) (p : t) : bool = one_out l p 9Z 0Z 1_000_000_000Z 0Z
let rec (crops_out @ total) (l : t list) (p : t) (n : {n : lot | amount l = p + 9Z * n}) : {u : unit | crops_right (predictions_from l p n) === not (crop_out l (p + 3Z) || crop_out l (p + 4Z) || crop_out l (p + 5Z))} =
  let r = predictions_from l p n in predictions_from_def l p n; crops_right_def r; one_out_def l (p + 3Z) 9Z 0Z 1_000_000_000Z 0Z; one_out_def l (p + 4Z) 9Z 0Z 1_000_000_000Z 0Z; one_out_def l (p + 5Z) 9Z 0Z 1_000_000_000Z 0Z;
  if n < 1Z then () else begin prediction_at_def l p; let s = prediction_at l p in crop_right_def s.c1; crop_right_def s.c2; crop_right_def s.c3; crops_out l (p + 9Z) (n - 1Z) end
[@@decreases n]
let[@def transparent] sure_out (l : t list) (p : t) : bool = one_out l p 9Z 0Z (big ()) (gone ())
let rec (sures_out @ total) (l : t list) (p : t) (n : {n : lot | amount l = p + 9Z * n}) : {u : unit | sures_right (predictions_from l p n) === not (sure_out l (p + 6Z) || sure_out l (p + 7Z) || sure_out l (p + 8Z))} =
  let r = predictions_from l p n in predictions_from_def l p n; sures_right_def r; one_out_def l (p + 6Z) 9Z 0Z (big ()) (gone ()); one_out_def l (p + 7Z) 9Z 0Z (big ()) (gone ()); one_out_def l (p + 8Z) 9Z 0Z (big ()) (gone ());
  if n < 1Z then () else begin
    prediction_at_def l p; let s = prediction_at l p in sure_right_def s.s1; sure_right_def s.s2; sure_right_def s.s3; missing_is 0Z s.s1 (big ()); missing_is 0Z s.s2 (big ()); missing_is 0Z s.s3 (big ()); sures_out l (p + 9Z) (n - 1Z) end
[@@decreases n]

(* {1 The first reason} *)

let (refused_told @ total) (l : t list) (q : {q : question | stands l q}) : {u : unit | let why = refusal q in if why = 0Z then is_accepted l else is_refused l why} =
  let why = refusal q in let section = number_at l 0Z in let first = 10Z * section + 1Z in
  stands_def l q; refusal_def q; is_accepted_def l; is_refused_def l why; last_reason_def section;
  wrong_def l first; wrong_def l (first + 1Z); wrong_def l (first + 2Z); wrong_def l (first + 3Z); wrong_def l (first + 4Z);
  let last = last_reason section in let before = why - 1Z in
  none_holds_def l first last; none_holds_def l (first + 1Z) last; none_holds_def l (first + 2Z) last; none_holds_def l (first + 3Z) last; none_holds_def l (first + 4Z) last; none_holds_def l (first + 5Z) last;
  none_holds_def l first before; none_holds_def l (first + 1Z) before; none_holds_def l (first + 2Z) before; none_holds_def l (first + 3Z) before; none_holds_def l (first + 4Z) before; none_holds_def l (first + 5Z) before;
  match q with
  | Points (_, o, _) -> let w = number_at l 2Z in sheds_from_def l 3Z w; land_of_def l; sheds_thin l 3Z w; sheds_off o; points_off l (points_place l + 1Z) (points_count l)
  | Farms _ -> let n = number_at l 3Z in farms_out l 4Z n; insides_out l 4Z n; values_out l 4Z n
  | Year (start, stop, shift) -> time_right_def start; time_right_def stop; shift_right_def shift
  | Crops (shift, _, _) -> let n = number_at l 3Z in shift_right_def shift; fields_out l 4Z n; times_out l 4Z n; crops_out l 4Z n; sures_out l 4Z n
  | Series (first, last) -> day_right_def first; day_right_def last

(* The entries that look at one pixel a second time: 182, 206 with 215, 210, 212, 213 and 218. Each law is about a file [b] that is accepted,
   the result [m] of the program for it, and one pixel. The values are those of [Read_laws.pixel], and the codes and limits are written out. *)
open File_spec
open Answer_spec
open Read_laws

module Table = struct
  (* The classes of the global land cover map by ranges. The forests are 51, 52, 61, 62 and so on to 92, and 185. *)
  let[@def] ends_in (v : int) (tens : int) = v = tens + 1 || v = tens + 2
  let[@def] forest_of_glc (v : int) =
    if v < 10 || 220 < v then -1_000_000
    else if v < 100 then (if ends_in v 50 || ends_in v 60 || ends_in v 70 || ends_in v 80 || ends_in v 90 then 1 else if v <= 12 || v = 20 then 0 else -1_000_000)
    else if 181 <= v && v <= 187 then (if v = 185 then 1 else 0)
    else if (120 <= v && v <= 122) || v = 130 || v = 140 || v = 150 || v = 152 || v = 153 || v = 190 || (200 <= v && v <= 202) || v = 210 || v = 220 then 0
    else -1_000_000

  (* Classes of the land cover: with trees, without, or neither. *)
  let[@def] yes (v : int) = match v with 6 | 13 -> true | _ -> false
  let[@def] no (v : int) = match v with 1 | 2 | 3 | 4 | 5 | 7 | 8 | 9 | 10 | 11 | 12 -> true | _ -> false
  let[@def] none (v : int) = v = 0 || v = -1_000_000
  (* Two years agree on trees, or on no trees. *)
  let[@def] by_trees (a : int) (b : int) (c : int) =
    if (yes a && yes b) || (yes a && yes c) || (yes b && yes c) then 1 else if (no a && no b) || (no a && no c) || (no b && no c) then 0 else -1_000_000
  (* The class of the first year when another year has it, else that of the middle one. No data is a class too. *)
  let[@def] by_class (a : int) (b : int) (c : int) (keep : int) =
    let v = if (none a && (none b || none c)) || (a <> b && a = c) then a else b in
    if none v then -1_000_000 else if keep = 1 then v else if yes v then 1 else 0

  let[@def] patch_change (a : int) (b : int) =
    match a, b with
    | 0, 0 -> 0 | 0, 1 -> 2 | 0, 2 -> 6
    | 1, 0 -> 3 | 1, 1 -> 1 | 1, 2 -> 7
    | 2, 0 -> 4 | 2, 1 -> 5 | 2, 2 -> 8
    | _ -> -1_000_000

  let[@def] two (v : int) (a : int) (b : int) (c : int) = (a = v && b = v) || (a = v && c = v) || (b = v && c = v)
  let[@def] three_contexts (tie : int) (a : int) (b : int) (c : int) =
    if two 0 a b c then 0 else if two 1 a b c then 1 else if two 2 a b c then 2 else if a < 0 || b < 0 || c < 0 then -1_000_000 else match tie with 0 -> 0 | _ -> b

  (* [t]: trees. The last class of density is 2 and that of height 3. *)
  let[@def] class_on_trees (height : int) (gaps : int) (name : int) (v : int) (t : int) =
    match t with
    | 1 -> if v <> -1_000_000 then v else (match name, height with 1, 0 -> 2 | 1, _ -> 3 | _ -> -9_999)
    | 0 -> -9_999
    | _ -> if gaps = 1 then -1_000_000 else -9_999

  (* The first answer that holds, the strongest reason first. A missing number is below 1. *)
  let[@def] tree_change (clash : int) (gaps : int) (name : int) (loss : int) (gain : int) (health : int) =
    if gaps = 1 && (loss = -1_000_000 || gain = -1_000_000) then -1_000_000
    else if clash = 1 && ((loss = 1 && gain <> 1) || (gain = 1 && loss <> 1) || (2 <= loss && 2 <= gain)) then -1_000_000
    else if gain = 1 then (match health with
      | -1 | 1 | 3 | 4 | 5 -> health
      | _ -> if 2 <= loss then -2 else if health = -1_000_000 && name = 1 then 5 else 0)
    else if 2 <= gain then 2 else if 2 <= loss then -2 else -9_999
end

(* {1 The program gives these} *)

let[@def] made_from (b : bytes) (m : made) : bool @ ghost = ghost_ (right b (Made m))

(* An answer to an accepted file has a map of the size that is wanted, and its pixels are those of the definition. *)
let (opened @ total) (b : bytes) (m : {m : made | made_from b m}) : {u : unit | refused b === None && made_right b m} = ghost_ (made_from_def b m; right_def b (Made m))

let (value_is @ total) (b : accepted) (m : {m : made | made_from b m && not (on_ground (entry b)) && entry b <> 216}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | m.h = rows b && m.d = cols b && out m r c = alone b (Window_spec.spot (cols b) r c)} = ghost_ (
  opened b m; made_right_def b m; out_rows_def b; out_cols_def b; out_pixels_def b; out_def m r c; on_ground_def (entry b); Program.accepted b;
  maps_def (entry b); let p = Window_spec.spot (cols b) r c in pixel_is b 0 r c; Made.known_at (is_alone b) m.out (pixels b) p; is_alone_def b p (Walk_spec.at m.out p); alone_def b p)

(* Each number of an accepted file is one that may stand there. *)
let rec (map_allowed @ total) (b : bytes) (m : int) (n : {n : int | map_right b m n}) (p : {p : int | 0 <= p && p < n}) : {u : unit | allowed (entry b) (arg b 1) (arg b 2) m (cell b m p)} =
  map_right_def b m n; if p = n - 1 then () else map_allowed b m (n - 1) p
[@@decreases let n : int = n in if 0 < n then n else 0]
let rec (maps_allowed @ total) (b : bytes) (k : {k : int | maps_right b k}) (m : {m : int | 0 <= m && m < k}) (p : {p : int | 0 <= p && p < pixels b}) : {u : unit | allowed (entry b) (arg b 1) (arg b 2) m (cell b m p)} =
  maps_right_def b k; if m = k - 1 then map_allowed b m (pixels b) p else maps_allowed b (k - 1) m p
[@@decreases let k : int = k in if 0 < k then k else 0]
(* What is known of a pixel of map [m]. *)
let (allowed_is @ total) (b : accepted) (m : {m : int | 0 <= m && m < maps (entry b)}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | let e = entry b in let v = pixel b m r c in cell b m (Window_spec.spot (cols b) r c) = v
      && ((e <> 206 && e <> 209) || v = -1_000_000 || (0 <= v && v <= 13)) && ((e <> 207 && e <> 217) || v = -1_000_000 || v = 0 || v = 1) && (e <> 216 || v = -1_000_000 || (0 <= v && v <= 13))
      && ((e <> 210 && e <> 218) || v = -1_000_000 || v = 0 || v = 1 || v = 2) && (e <> 212 || m = 0 || v = -1_000_000 || v = 0 || v = 1) && (e <> 212 || m = 1 || v = -1_000_000 || (0 <= v && v <= 3))
      && (e <> 213 || m = 2 || v = -1_000_000 || (0 <= v && v <= 5)) && (e <> 213 || m <> 2 || v = -1_000_000 || (-2 <= v && v <= 5))} =
  Program.accepted b; pixel_is b m r c; let v = pixel b m r c in maps_allowed b (maps (entry b)) m (Window_spec.spot (cols b) r c);
  allowed_def (entry b) (arg b 1) (arg b 2) m v; is_class_def v; is_answer_def v; up_to_def 2 v; up_to_def 3 v; up_to_def 5 v

(* {2 One law for each entry} *)

let (glc_same @ total) (v : int) : {u : unit | Rule_spec.glc v = Table.forest_of_glc v} =
  Rule_spec.glc_def v; Rule_spec.glc_forest_def v; Rule_spec.glc_other_def v; Table.forest_of_glc_def v;
  Table.ends_in_def v 50; Table.ends_in_def v 60; Table.ends_in_def v 70; Table.ends_in_def v 80; Table.ends_in_def v 90
let (glc_told @ total) (b : {b : accepted | entry b = 182}) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | out m r c = Table.forest_of_glc (pixel b 0 r c)} = ghost_ (
  on_ground_def 182; maps_def 182; value_is b m r c; let v = pixel b 0 r c in pixel_is b 0 r c; alone_def b (Window_spec.spot (cols b) r c);
  glc_same v)

let (years_told @ total) (b : {b : accepted | entry b = 206}) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | let x = pixel b 0 r c in let y = pixel b 1 r c in let z = pixel b 2 r c in
      out m r c = (if arg b 1 = 0 then Table.by_trees x y z else Table.by_class x y z (arg b 2)) && (arg b 1 = 0 || arg b 1 = 1)} = ghost_ (
  on_ground_def 206; maps_def 206; value_is b m r c; allowed_is b 0 r c; allowed_is b 1 r c; allowed_is b 2 r c; alone_def b (Window_spec.spot (cols b) r c);
  Program.accepted b; arguments_right_def b; yes_no_def (arg b 1);
  let x = pixel b 0 r c in let y = pixel b 1 r c in let z = pixel b 2 r c in
  let open Rule_spec in
  let one (v : {v : int | v = -1_000_000 || (0 <= v && v <= 13)}) : {u : unit | known v = (if v = 0 then -1_000_000 else v) && Table.none v = (known v = -1_000_000)
      && tree_of (known v) = (if Table.yes v then 1 else if Table.no v then 0 else -1_000_000) && (known v = -1_000_000 || Table.yes v || Table.no v) && not (Table.yes v && Table.no v) && not (Table.none v && Table.yes v) && not (Table.none v && Table.no v)} =
    known_def v; tree_of_def (known v); missing_def (known v); has_trees_def (known v); Table.yes_def v; Table.no_def v; Table.none_def v in
  one x; one y; one z;
  Table.by_trees_def x y z; Table.by_class_def x y z (arg b 2); years_def (arg b 1) (arg b 2) x y z;
  let a = tree_of (known x) in let e = tree_of (known y) in let g = tree_of (known z) in most_trees_def a e g; votes_def 1 a e g; votes_def 0 a e g; most_class_def (known x) (known y) (known z))

let (change_told @ total) (b : {b : accepted | entry b = 218}) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | out m r c = Table.patch_change (pixel b 0 r c) (pixel b 1 r c)} = ghost_ (
  on_ground_def 218; maps_def 218; value_is b m r c; allowed_is b 0 r c; allowed_is b 1 r c; alone_def b (Window_spec.spot (cols b) r c);
  let x = pixel b 0 r c in let y = pixel b 1 r c in Rule_spec.change_def x y; Rule_spec.missing_def x; Rule_spec.missing_def y; Table.patch_change_def x y)

let (contexts_told @ total) (b : {b : accepted | entry b = 210}) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | out m r c = Table.three_contexts (arg b 1) (pixel b 0 r c) (pixel b 1 r c) (pixel b 2 r c) && (arg b 1 = 0 || arg b 1 = 1)} = ghost_ (
  on_ground_def 210; maps_def 210; value_is b m r c; allowed_is b 0 r c; allowed_is b 1 r c; allowed_is b 2 r c; alone_def b (Window_spec.spot (cols b) r c);
  Program.accepted b; arguments_right_def b; yes_no_def (arg b 1);
  let x = pixel b 0 r c in let y = pixel b 1 r c in let z = pixel b 2 r c in
  Rule_spec.contexts_def (arg b 1) x y z; Rule_spec.missing_def x; Rule_spec.missing_def y; Rule_spec.missing_def z;
  Table.three_contexts_def (arg b 1) x y z; Table.two_def 0 x y z; Table.two_def 1 x y z; Table.two_def 2 x y z)

let (canopy_told @ total) (b : {b : accepted | entry b = 212}) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | out m r c = Table.class_on_trees (arg b 1) (arg b 2) (arg b 3) (pixel b 0 r c) (pixel b 1 r c)} = ghost_ (
  on_ground_def 212; maps_def 212; value_is b m r c; allowed_is b 0 r c; allowed_is b 1 r c; alone_def b (Window_spec.spot (cols b) r c);
  Program.accepted b; arguments_right_def b; yes_no_def (arg b 1); yes_no_def (arg b 2); yes_no_def (arg b 3);
  let v = pixel b 0 r c in let t = pixel b 1 r c in
  Rule_spec.canopy_def (arg b 1) (arg b 2) (arg b 3) v t; Rule_spec.filled_def (arg b 2) t; Rule_spec.missing_def t; Rule_spec.missing_def (Rule_spec.filled (arg b 2) t); Rule_spec.missing_def v;
  Table.class_on_trees_def (arg b 1) (arg b 2) (arg b 3) v t)

let (overall_told @ total) (b : {b : accepted | entry b = 213}) (m : {m : made | made_from b m}) (r : {r : int | 0 <= r && r < rows b}) (c : {c : int | 0 <= c && c < cols b}) :
    {u : unit | out m r c = Table.tree_change (arg b 1) (arg b 2) (arg b 3) (pixel b 0 r c) (pixel b 1 r c) (pixel b 2 r c)} = ghost_ (
  on_ground_def 213; maps_def 213; value_is b m r c; allowed_is b 0 r c; allowed_is b 1 r c; allowed_is b 2 r c; alone_def b (Window_spec.spot (cols b) r c);
  Program.accepted b; arguments_right_def b; yes_no_def (arg b 1); yes_no_def (arg b 2); yes_no_def (arg b 3);
  let x = pixel b 0 r c in let y = pixel b 1 r c in let z = pixel b 2 r c in
  let open Rule_spec in
  let l = filled (arg b 2) x in let g = filled (arg b 2) y in
  overall_def (arg b 1) (arg b 2) (arg b 3) x y z; filled_def (arg b 2) x; filled_def (arg b 2) y; missing_def x; missing_def y; missing_def l; missing_def g; missing_def z;
  one_side_def l; one_side_def g; says_def z; contradict_def l g; Table.tree_change_def (arg b 1) (arg b 2) (arg b 3) x y z)

(* Laws for a reader: from the stored numbers to the value of a scene, step by step, in numbers. With [Said_laws.corner_is], which says what number [j] of a corner is, and
   [Said_laws.window_says], which makes the figure from the values, they go from the question to the reply. The names of the second statement that they use are unfolded here one step at a time:
   an equation for the empty list or count, and one for a part more. *)
open Bigint
open Et_asked
open Reader_laws
open Question_laws
open Said_laws

let[@def] told_month (c : et) : Chain_spec.chain = Et_spec.chain_of c
let[@def] trees_told (c : et) : Asked_spec.tree list = Sheet_spec.trees_of c.stored

(* {1 A corner}  Place [j] of the numbers of one image: it counts once when it is there. *)

let (numbers_add @ total) (w : Chain_spec.weather) (k : t) (is_right : bool) (is_upper : bool) (j : t) (n : t) :
    {ok : unit | let v = Plain_scene.number_said j k is_right is_upper w in
      Plain_scene.image_known k is_right is_upper w j n = (if n <= j then 0Z else (match v with None -> 0Z | Some _ -> 1Z) + Plain_scene.image_known k is_right is_upper w (j + 1Z) n)
      && Plain_scene.image_adds k is_right is_upper w j n = (if n <= j then 0Z else (match v with None -> 0Z | Some v -> v) + Plain_scene.image_adds k is_right is_upper w (j + 1Z) n)} =
  Plain_scene.image_known_def k is_right is_upper w j n; Plain_scene.image_adds_def k is_right is_upper w j n; Plain_scene.number_there_def j k is_right is_upper w; Plain_scene.number_adds_def j k is_right is_upper w
(* The images of the day, each as a mean s / m of the numbers that it has: sum / under is the sum of these means, and [images] how many there are. The corner is sum / (under x images). *)
type means = { sum : t; under : t; images : t }
let[@def] means_of (time : t) (k : t) (is_right : bool) (is_upper : bool) (n : t) (l : Chain_spec.weather list) : means =
  let p = Plain_scene.images_told time k is_right is_upper n l in { sum = Plain_forest.excess 0Z p; under = Plain_forest.unders p; images = Plain_scene.members_known p }
let (image_joins @ total) (time : t) (k : t) (is_right : bool) (is_upper : bool) (n : t) (w : Chain_spec.weather) (r : Chain_spec.weather list) :
    {ok : unit | let a = means_of time k is_right is_upper n (w :: r) in let b = means_of time k is_right is_upper n r in let z = means_of time k is_right is_upper n [] in
      let s = Plain_scene.image_adds k is_right is_upper w 0Z n in let m = Plain_scene.image_known k is_right is_upper w 0Z n in z.sum = 0Z && z.under = 1Z && z.images = 0Z
      && (if time - 43_200_000Z <= w.Chain_spec.given_at && w.Chain_spec.given_at < time + 43_200_000Z && m <> 0Z then a.sum = s * b.under + m * b.sum && a.under = m * b.under && a.images = b.images + 1Z
        else a.sum = b.sum && a.under = b.under && a.images = b.images)} =
  let l = Plain_scene.images_told time k is_right is_upper n (w :: r) in let e = Plain_scene.images_told time k is_right is_upper n [] in means_of_def time k is_right is_upper n (w :: r); means_of_def time k is_right is_upper n r; means_of_def time k is_right is_upper n [];
  Plain_scene.images_told_def time k is_right is_upper n (w :: r); Plain_scene.images_told_def time k is_right is_upper n []; Plain_forest.excess_def 0Z l; Plain_forest.unders_def l; Plain_scene.members_known_def l; Plain_forest.excess_def 0Z e; Plain_forest.unders_def e; Plain_scene.members_known_def e;
  Plain_forest.in_day_def time w.Chain_spec.given_at; Plain_range.off_def (-43_200_000Z) (w.Chain_spec.given_at - time) 43_199_999Z
(* The four corners of quantity [k] for a scene, each a / b with its weight in the numbers of the place. [b] is 0 when no image of the day has a number there. *)
let (corner_told @ total) (c : {c : et | has_place c}) (column : t) (row : t) (right : t) (down : {down : t | lies c column row right down}) (time : t) (k : t) (is_right : bool) (is_upper : bool) :
    {ok : unit | let p = Plain_scene.corner (told_month c) time k is_right is_upper in let m = means_of time k is_right is_upper (if c.degree then 16Z else 1Z) (told_month c).Chain_spec.weathers in
      p.Plain_forest.heavy = (if is_upper then 1_000_000_000Z - down else down) * (if is_right then right else 1_000_000_000Z - right) && p.Plain_forest.adds = m.sum && p.Plain_forest.known = m.images * m.under} =
  let m = Et_spec.chain_of c in told_month_def c; shares_are_given c column row right down; Plain_scene.corner_def m time k is_right is_upper; means_of_def time k is_right is_upper (m.Chain_spec.side * m.Chain_spec.side) m.Chain_spec.weathers

(* {1 A question at a split}  Feature 9 + k is quantity k. Of the four corners those count that have a weight and a number. With the corners a / b and the weights h, the quantity is above
   the limit exactly when the sum of h (a / b - limit) is above 0, here times the product of all b. *)

(* One corner more: from e / u to e / u + h (a / b - limit). A corner without a weight or a number changes nothing. *)
let[@def] is_out (q : Plain_forest.part) : bool = q.Plain_forest.heavy = 0Z || q.Plain_forest.known = 0Z
let[@def] over_by (q : Plain_forest.part) (limit : t) (e : t) (u : t) : t = if is_out q then e else q.Plain_forest.known * e + q.Plain_forest.heavy * (q.Plain_forest.adds - limit * q.Plain_forest.known) * u
let[@def] under_by (q : Plain_forest.part) (u : t) : t = if is_out q then u else q.Plain_forest.known * u
let (one_corner @ total) (q : Plain_forest.part) (limit : t) (e : t) (u : t) :
    {ok : unit | let h = q.Plain_forest.heavy in let a = q.Plain_forest.adds in let b = q.Plain_forest.known in over_by q limit e u = (if h = 0Z || b = 0Z then e else b * e + h * (a - limit * b) * u) && under_by q u = (if h = 0Z || b = 0Z then u else b * u)} =
  over_by_def q limit e u; under_by_def q u; is_out_def q
let (quantity_above @ total) (c : et) (s : Chain_spec.scene) (k : {k : t | 0Z <= k}) (limit : t) :
    {ok : unit | let p (is_right : bool) (is_upper : bool) = Plain_scene.corner (told_month c) s.Chain_spec.at k is_right is_upper in
      let x = p false false in let y = p true false in let z = p false true in let v = p true true in let u4 = under_by v 1Z in let u3 = under_by z u4 in let u2 = under_by y u3 in
      Plain_scene.above (told_month c) s (9Z + k) limit === (0Z < over_by x limit (over_by y limit (over_by z limit (over_by v limit 0Z 1Z) u4) u3) u2)} =
  let m = told_month c in let at = s.Chain_spec.at in let x = Plain_scene.corner m at k false false in let y = Plain_scene.corner m at k true false in let z = Plain_scene.corner m at k false true in let v = Plain_scene.corner m at k true true in
  Plain_scene.above_def m s (9Z + k) limit; Plain_scene.four_corners_def m at k; let u4 = under_by v 1Z in let u3 = under_by z u4 in let u2 = under_by y u3 in
  let e4 = over_by v limit 0Z 1Z in let e3 = over_by z limit e4 u4 in let e2 = over_by y limit e3 u3 in
  let one (q : Plain_forest.part) (r : Plain_forest.part list) (e : {e : t | Plain_forest.excess limit r = e}) (u : {u : t | Plain_forest.unders r = u}) : {ok : unit | Plain_forest.excess limit (q :: r) = over_by q limit e u && Plain_forest.unders (q :: r) = under_by q u} =
    Plain_forest.excess_def limit (q :: r); Plain_forest.unders_def (q :: r); over_by_def q limit e u; under_by_def q u; is_out_def q in
  Plain_forest.excess_def limit []; Plain_forest.unders_def []; one v [] 0Z 1Z; one z [ v ] e4 u4; one y [ z; v ] e3 u3; one x [ y; z; v ] e2 u2

(* Features 0 to 8 in the eight stored numbers: when each is above a limit in billionths. Two bands u and v have (u - v) / (u + v), or 0 when both are 0.
   Feature 0 is above the limit x when s = 2 B5 + 1 - 2 x is above 0 and its square above (2 B5 - 1)^2 + 8 B4. *)
let (bands_above @ total) (c : Chain_spec.chain) (s : {s : Chain_spec.scene | Feature_laws.is_stored (Plain_scene.seen_at c s)}) (limit : t) :
    {ok : unit | let b (v : t option) : t = (match v with Some v -> v | None -> 0Z) in let two (u : t) (v : t) : bool = if u + v = 0Z then limit < 0Z else limit * (u + v) < (u - v) * 1_000_000_000Z in let is (n : t) = Plain_scene.above c s n limit in
      let b1 = b s.Chain_spec.n1 in let b2 = b s.Chain_spec.n2 in let b3 = b s.Chain_spec.n3 in let b4 = b s.Chain_spec.n4 in let b5 = b s.Chain_spec.n5 in let b6 = b s.Chain_spec.n6 in let b7 = b s.Chain_spec.n7 in
      let s0 = 1_000_000_000Z * (2Z * b5 + 1Z) - 2Z * limit in is 0Z === (0Z < s0 && 1_000_000_000_000_000_000Z * ((2Z * b5 - 1Z) * (2Z * b5 - 1Z) + 8Z * b4) < s0 * s0) &&
      is 1Z === two b5 b6 && is 2Z === two b5 b4 && is 3Z === two b3 b5 && is 4Z === (limit * (2Z * (b5 + b4) + 1Z) < 3Z * (b5 - b4) * 1_000_000_000Z) && is 5Z === two b6 b5 && is 6Z === two b5 b7
      && is 7Z === (limit * 1_016Z < (356Z * b1 + 130Z * b2 + 373Z * b3 + 85Z * b4 + 72Z * b5 - 18Z) * 1_000_000_000Z) && is 8Z === (limit < (341_802Z * b s.Chain_spec.n8 + 14_900_000_000Z) * 10Z)} =
  let q = Plain_scene.no_images c s in let p = Plain_scene.seen_at c s in Plain_scene.seen_at_def c s; Feature_laws.is_stored_def p;
  let one (n : t) : {u : unit | Plain_scene.above c s n limit === (if 9Z <= n then 0Z < Plain_forest.excess limit (Plain_scene.four_corners c s.Chain_spec.at (n - 9Z)) else Plain_forest.is_above q p n limit)} = Plain_scene.above_def c s n limit in
  let pair (u : t) (v : t) : {ok : unit | Plain_forest.apart_above u v limit === (if u = 0Z && v = 0Z then limit < 0Z else limit * (u + v) < (u - v) * 1_000_000_000Z)} = Plain_forest.apart_above_def u v limit in
  Plain_forest.band_def s.Chain_spec.n1; Plain_forest.band_def s.Chain_spec.n2; Plain_forest.band_def s.Chain_spec.n3; Plain_forest.band_def s.Chain_spec.n4; Plain_forest.band_def s.Chain_spec.n5; Plain_forest.band_def s.Chain_spec.n6; Plain_forest.band_def s.Chain_spec.n7; Plain_forest.band_def s.Chain_spec.n8;
  let b3 = Plain_forest.band s.Chain_spec.n3 in let b4 = Plain_forest.band s.Chain_spec.n4 in let b5 = Plain_forest.band s.Chain_spec.n5 in let b6 = Plain_forest.band s.Chain_spec.n6 in let b7 = Plain_forest.band s.Chain_spec.n7 in pair b5 b6; pair b5 b4; pair b3 b5; pair b6 b5; pair b5 b7;
  let up (v : t option) : {u : unit | Range_spec.stored_in v === (match v with None -> true | Some v -> 0Z <= v && v <= 65_535Z)} = Range_spec.stored_in_def v; Range_spec.in_or_missing_def 0Z v 65_535Z; (match v with None -> () | Some v -> Range_spec.in__def 0Z v 65_535Z) in up s.Chain_spec.n3; up s.Chain_spec.n4; up s.Chain_spec.n5; up s.Chain_spec.n6; up s.Chain_spec.n7;
  (let n = 1_000_000_000Z * (2Z * b5 + 1Z) in let _ : {ok : unit | (n - 2Z * limit) * (n - 2Z * limit) = n * n - 4Z * (n * limit) + 4Z * (limit * limit)} = () in
   let _ : {ok : unit | n * n = 1_000_000_000_000_000_000Z * ((2Z * b5 - 1Z) * (2Z * b5 - 1Z)) + 8_000_000_000_000_000_000Z * b5} = () in Plain_forest.root_above_def b4 b5 limit);
  one 0Z; Plain_forest.is_above_def q p 0Z limit; one 1Z; Plain_forest.is_above_def q p 1Z limit; one 2Z; Plain_forest.is_above_def q p 2Z limit; one 3Z; Plain_forest.is_above_def q p 3Z limit; one 4Z; Plain_forest.is_above_def q p 4Z limit; one 5Z; Plain_forest.is_above_def q p 5Z limit; one 6Z; Plain_forest.is_above_def q p 6Z limit; one 7Z; Plain_forest.is_above_def q p 7Z limit; one 8Z; Plain_forest.is_above_def q p 8Z limit

(* {1 When a scene has a value}  Its eight numbers are there, an image is of its day, and none of the 17 quantities is missing. *)

let[@def] rec of_day (time : t) (l : Chain_spec.weather list) : t = match l with [] -> 0Z | w :: r -> of_day time r + (if time - 43_200_000Z <= w.Chain_spec.given_at && w.Chain_spec.given_at < time + 43_200_000Z then 1Z else 0Z)
let rec (of_day_is @ total) (time : t) (l : Chain_spec.weather list) : {u : unit | 0Z <= of_day time l && Plain_scene.no_weather time l === (of_day time l = 0Z)} =
  of_day_def time l; Plain_scene.no_weather_def time l; match l with [] -> () | w :: r -> Plain_forest.in_day_def time w.Chain_spec.given_at; Plain_range.off_def (-43_200_000Z) (w.Chain_spec.given_at - time) 43_199_999Z; of_day_is time r
(* The quantities from 0 up to [n] that are missing: how many. *)
let[@def] is_lost (c : et) (time : t) (k : t) : bool = Plain_forest.is_missing c.leave (Plain_scene.four_corners (told_month c) time k)
let[@def] rec lost_among (c : et) (time : t) (n : t) : t = if n <= 0Z then 0Z else lost_among c time (n - 1Z) + (if is_lost c time (n - 1Z) then 1Z else 0Z)
[@@decreases if n <= 0Z then 0Z else n]
let (leave_kept @ total) (c : et) : {u : unit | (told_month c).Chain_spec.leave === c.leave && (told_month c).Chain_spec.weathers === (Et_spec.chain_of c).Chain_spec.weathers} = told_month_def c; Et_spec.chain_of_def c
let rec (lost_is @ total) (c : et) (time : t) (n : t) : {u : unit | 0Z <= lost_among c time n && Plain_scene.some_missing (told_month c) time n === (0Z < lost_among c time n)} =
  lost_among_def c time n; Plain_scene.some_missing_def (told_month c) time n; leave_kept c; if n <= 0Z then () else begin is_lost_def c time (n - 1Z); lost_is c time (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
(* With `none` one corner with a weight and without a number is enough. With `leave` all with a weight have to be without one. *)
let (lost_when @ total) (c : et) (time : t) (k : t) :
    {ok : unit | let p (is_right : bool) (is_upper : bool) = Plain_scene.corner (told_month c) time k is_right is_upper in let gap (q : Plain_forest.part) : bool = q.Plain_forest.heavy <> 0Z && q.Plain_forest.known = 0Z in let empty (q : Plain_forest.part) : bool = q.Plain_forest.heavy = 0Z || q.Plain_forest.known = 0Z in
      let x = p false false in let y = p true false in let z = p false true in let v = p true true in is_lost c time k === (if c.leave then empty x && empty y && empty z && empty v else gap x || gap y || gap z || gap v)} =
  let m = told_month c in let x = Plain_scene.corner m time k false false in let y = Plain_scene.corner m time k true false in let z = Plain_scene.corner m time k false true in let v = Plain_scene.corner m time k true true in is_lost_def c time k; Plain_scene.four_corners_def m time k;
  Plain_forest.is_missing_def c.leave [ x; y; z; v ]; Plain_forest.all_empty_def [ x; y; z; v ]; Plain_forest.all_empty_def [ y; z; v ]; Plain_forest.all_empty_def [ z; v ]; Plain_forest.all_empty_def [ v ]; Plain_forest.all_empty_def []; Plain_forest.some_empty_def [ x; y; z; v ]; Plain_forest.some_empty_def [ y; z; v ]; Plain_forest.some_empty_def [ z; v ]; Plain_forest.some_empty_def [ v ]; Plain_forest.some_empty_def []

(* {1 The trees}  The way begins at node 0. At a split it goes on to the first node when the feature is at most the limit, and else to the second, and a leaf ends it. Each tree adds its leaf once. *)

let[@def] rec leaf_from (c : et) (s : Chain_spec.scene) (l : Asked_spec.node list) (i : t) (k : t) (r : Asked_spec.node list) : t =
  match r with
  | [] -> 0Z
  | v :: r -> if i < k then leaf_from c s l (i + 1Z) k r else (match v with Asked_spec.Leaf v -> v | Asked_spec.Split p -> leaf_from c s l (i + 1Z) (if Plain_scene.above (told_month c) s p.Asked_spec.feature p.Asked_spec.limit then p.Asked_spec.beyond else p.Asked_spec.at_most) r)
let[@def] rec leaves_add (c : et) (s : Chain_spec.scene) (l : Asked_spec.tree list) : t = match l with [] -> 0Z | v :: r -> leaf_from c s v.Asked_spec.nodes 0Z 0Z v.Asked_spec.nodes + leaves_add c s r
(* [leaf_from] with the nodes from node [i] on: a node in front of [k] is passed over, and every way goes on to a node with a larger number. *)
let (way_told @ total) (c : et) (s : Chain_spec.scene) (l : Asked_spec.node list) (i : t) (k : t) (leaf : t) (p : Asked_spec.split) (r : Asked_spec.node list) :
    {ok : unit | (i < k || leaf_from c s l i k (Asked_spec.Leaf leaf :: r) = leaf) && (not (i < k) || leaf_from c s l i k (Asked_spec.Leaf leaf :: r) = leaf_from c s l (i + 1Z) k r) && (not (i < k) || leaf_from c s l i k (Asked_spec.Split p :: r) = leaf_from c s l (i + 1Z) k r)
      && (i < k || leaf_from c s l i k (Asked_spec.Split p :: r) = leaf_from c s l (i + 1Z) (if Plain_scene.above (told_month c) s p.Asked_spec.feature p.Asked_spec.limit then p.Asked_spec.beyond else p.Asked_spec.at_most) r)} =
  leaf_from_def c s l i k (Asked_spec.Leaf leaf :: r); leaf_from_def c s l i k (Asked_spec.Split p :: r)
let (tree_joins @ total) (c : et) (s : Chain_spec.scene) (v : Asked_spec.tree) (r : Asked_spec.tree list) : {ok : unit | leaves_add c s [] = 0Z && leaves_add c s (v :: r) = leaf_from c s v.Asked_spec.nodes 0Z 0Z v.Asked_spec.nodes + leaves_add c s r} =
  leaves_add_def c s []; leaves_add_def c s (v :: r)

(* {1 The value} *)

let[@def] is_fine (c : et) : bool = has_place c && name_of c = 0Z
let (fine_well @ total) (c : {c : et | is_fine c}) : {u : unit | Scene_laws.is_well (told_month c) && Range_spec.trees_in (trees_told c)} =
  is_fine_def c; name_is c; told_month_def c; trees_told_def c; Rule_laws.good_is c; Means_laws.is_good_def (Et_spec.chain_of c) (Sheet_spec.trees_of c.stored)
let (stored_there @ total) (m : Chain_spec.chain) (s : {s : Chain_spec.scene | scene_fine s}) : {u : unit | Feature_laws.is_stored (Plain_scene.seen_at m s)} =
  scene_fine_def s; Plain_scene.seen_at_def m s; Feature_laws.is_stored_def (Plain_scene.seen_at m s); band_same s.Chain_spec.n3; band_same s.Chain_spec.n4; band_same s.Chain_spec.n5; band_same s.Chain_spec.n6; band_same s.Chain_spec.n7
let (inside_full @ total) (m : {m : Chain_spec.chain | Scene_laws.is_well m}) (s : Chain_spec.scene) : {u : unit | let q = Scene_laws.full m s in Asked_spec.is_even q && Weather_laws.is_inside q (Plain_scene.seen_at m s)} =
  let q = Scene_laws.full m s in Scene_laws.full_part m s 0Z false false; Scene_laws.is_well_def m; Scene_laws.full_def m s; Scene_spec.square_def (); Plain_scene.seen_at_def m s; Weather_laws.is_inside_def q (Plain_scene.seen_at m s)
(* The leaf of the definition is that of [leaf_from]: at each split the two ask the same. *)
let rec (leaf_is @ total) (c : {c : et | is_fine c}) (s : {s : Chain_spec.scene | scene_fine s}) (f : {f : Forest_spec.feature_value list | Feature_laws.features_of (Scene_laws.full (told_month c) s) (Plain_scene.seen_at (told_month c) s) === Some f})
    (l : Asked_spec.node list) (n : t) (i : t) (k : t) (r : {r : Asked_spec.node list | Range_spec.nodes_in n i r}) :
    {u : unit | match Forest_spec.walk f i k r with Some v -> v = leaf_from c s l i k r | None -> leaf_from c s l i k r = 0Z} =
  Forest_spec.walk_def f i k r; leaf_from_def c s l i k r; Range_spec.nodes_in_def n i r;
  match r with
  | [] -> ()
  | v :: r ->
    if i < k then leaf_is c s f l n (i + 1Z) k r
    else (match v with
      | Asked_spec.Leaf _ -> ()
      | Asked_spec.Split p ->
        let m = told_month c in let q = Scene_laws.full m s in let a = Plain_scene.seen_at m s in Range_spec.node_in_def n i (Asked_spec.Split p); Range_spec.in__def 0Z p.Asked_spec.feature 25Z; fine_well c; stored_there m s; inside_full m s;
        Feature_laws.features_are q a p.Asked_spec.feature p.Asked_spec.limit; Scene_laws.above_is m s p.Asked_spec.feature p.Asked_spec.limit;
        leaf_is c s f l n (i + 1Z) (if Plain_scene.above m s p.Asked_spec.feature p.Asked_spec.limit then p.Asked_spec.beyond else p.Asked_spec.at_most) r)
let rec (sum_is @ total) (c : {c : et | is_fine c}) (s : {s : Chain_spec.scene | scene_fine s}) (f : {f : Forest_spec.feature_value list | Feature_laws.features_of (Scene_laws.full (told_month c) s) (Plain_scene.seen_at (told_month c) s) === Some f})
    (l : {l : Asked_spec.tree list | Range_spec.trees_in l}) (sum : t) : {u : unit | Forest_spec.over_trees f l sum = sum + leaves_add c s l} =
  Forest_spec.over_trees_def f l sum; leaves_add_def c s l; Range_spec.trees_in_def l;
  match l with
  | [] -> ()
  | v :: r -> let n = v.Asked_spec.nodes in leaf_is c s f n (Asked_spec.many n) 0Z 0Z n; sum_is c s f r (match Forest_spec.walk f 0Z 0Z n with Some v -> sum + v | None -> sum)
(* The value of a scene of a question that is not refused: none when one of its eight numbers is missing, when no image is of its day or when a quantity is missing, and else the sum of the leaves. *)
let (value_told @ total) (c : {c : et | is_fine c}) (s : {s : Chain_spec.scene | scene_fine s}) :
    {ok : unit | let gone (v : t option) : bool = (match v with None -> true | Some _ -> false) in
      value c s === (if gone s.Chain_spec.n1 || gone s.Chain_spec.n2 || gone s.Chain_spec.n3 || gone s.Chain_spec.n4 || gone s.Chain_spec.n5 || gone s.Chain_spec.n6 || gone s.Chain_spec.n7 || gone s.Chain_spec.n8
        || of_day s.Chain_spec.at (told_month c).Chain_spec.weathers = 0Z || 0Z < lost_among c s.Chain_spec.at 17Z then None else Some (leaves_add c s (trees_told c)))} =
  let m = told_month c in let trees = trees_told c in let q = Scene_laws.full m s in let p = Plain_scene.seen_at m s in value_def c s; told_month_def c; trees_told_def c; fine_well c; stored_there m s; inside_full m s;
  Scene_laws.value_is m trees s; Plain_scene.has_value_def m s; Plain_scene.seen_at_def m s; Plain_forest.some_unknown_def p;
  Plain_forest.is_unknown_def s.Chain_spec.n1; Plain_forest.is_unknown_def s.Chain_spec.n2; Plain_forest.is_unknown_def s.Chain_spec.n3; Plain_forest.is_unknown_def s.Chain_spec.n4; Plain_forest.is_unknown_def s.Chain_spec.n5; Plain_forest.is_unknown_def s.Chain_spec.n6;
  Plain_forest.is_unknown_def s.Chain_spec.n7; Plain_forest.is_unknown_def s.Chain_spec.n8; of_day_is s.Chain_spec.at m.Chain_spec.weathers; lost_is c s.Chain_spec.at 17Z;
  Scene_spec.value_of_def m trees s; Means_laws.scene_is m s; Scene_laws.full_day m s; Scene_laws.full_def m s; Scene_spec.square_def (); Feature_laws.features_of_def q p;
  match Forest_spec.bands_of p with
  | None -> ()
  | Some v -> (match Forest_spec.quantities_at m.Chain_spec.leave (Forest_spec.weights_of (Scene_spec.square ()) m.Chain_spec.to_right m.Chain_spec.upward) (Scene_spec.corners m s.Chain_spec.at) with None -> () | Some l -> sum_is c s (Forest_spec.nine v l) trees 0Z)

(* {1 The end of the reply}  Behind the numbers of the last window nothing stands. *)
let (nothing_behind @ total) (c : et) (v : t option) (r : t option list) : {u : unit | told c [] [] && not (told c [] (v :: r))} = told_def c [] []; told_def c [] (v :: r)

(* {1 The line and the trees} *)

(* What a node may be, the one at place [i] of [n]. That each node but the first is named once is not said here. *)
let (node_told @ total) (n : t) (i : t) (r : Asked_spec.node list) (leaf : t) (s : Asked_spec.split) :
    {ok : unit | Range_spec.nodes_in n i [] && Range_spec.nodes_in n i (Asked_spec.Leaf leaf :: r) === ((0Z - 1_000_000_000Z) <= leaf && leaf <= 1_000_000_000Z && Range_spec.nodes_in n (i + 1Z) r)
      && Range_spec.nodes_in n i (Asked_spec.Split s :: r) === (0Z <= s.Asked_spec.feature && s.Asked_spec.feature <= 25Z && (0Z - 1_000_000_000_000_000_000Z) <= s.Asked_spec.limit && s.Asked_spec.limit <= 1_000_000_000_000_000_000Z
        && i < s.Asked_spec.at_most && s.Asked_spec.at_most < n && i < s.Asked_spec.beyond && s.Asked_spec.beyond < n && Range_spec.nodes_in n (i + 1Z) r)} =
  let a = Asked_spec.Leaf leaf in let b = Asked_spec.Split s in Range_spec.nodes_in_def n i []; Range_spec.nodes_in_def n i (a :: r); Range_spec.nodes_in_def n i (b :: r); Range_spec.node_in_def n i a; Range_spec.node_in_def n i b;
  Range_spec.in__def (-1_000_000_000Z) leaf 1_000_000_000Z; Range_spec.in__def 0Z s.Asked_spec.feature 25Z; Range_spec.in__def (-1_000_000_000_000_000_000Z) s.Asked_spec.limit 1_000_000_000_000_000_000Z
(* The lists of an image stand on the line one after the other, the first one first, and each number of a list is one word. *)
let (lists_words @ total) (v : t option) (q : t option list) (r : t option list list) (l : Word_spec.word list) :
    {ok : unit | Day_asked.put_sheets [] l === l && Day_asked.put_sheets ([] :: r) l === Day_asked.put_sheets r l && Day_asked.put_sheets ((v :: q) :: r) l === Word_spec.Word v :: Day_asked.put_sheets (q :: r) l} =
  let b = Day_asked.put_sheets r l in Day_asked.put_sheets_def [] l; Day_asked.put_sheets_def ([] :: r) l; Day_asked.put_sheets_def ((v :: q) :: r) l; Day_asked.put_sheets_def (q :: r) l; Pet_asked.put_values_def [] b; Pet_asked.put_values_def (v :: q) b

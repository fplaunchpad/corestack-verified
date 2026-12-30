(* The value of a scene is that of the second statement.

   The laws of native/stored_forest on features and trees speak of its question, in which a cell has whole numbers of images. Here a corner is a mean of means, adds / known.
   [full] is a question of native/stored_forest with the same corners: it has as many images as are needed, all of the time of the scene. In [known] of them the cell has a
   number, [adds] in one and 0 in the others. It stands in proofs only, and is never made. *)
open Bigint
open Word_spec
open Asked_spec
open Forest_spec
open Chain_spec
open Scene_spec
open Reading_laws
open Plain_range
open Plain_forest
open Weather_laws
open Plain_scene
open Corner_laws

(* {1 A question with these corners} *)

let[@def] piece (i : t) (h : held) : t option = if h.count < i then None else if i = 1Z then Some h.total else Some 0Z
let[@def] rec pieces (i : t) (l : held_four list) : four list =
  match l with [] -> [] | h :: r -> { lower_left = piece i h.h1; lower_right = piece i h.h2; upper_left = piece i h.h3; upper_right = piece i h.h4 } :: pieces i r
let[@def] rec flat (time : t) (n : t) (l : held_four list) : image list = if n <= 0Z then [] else { taken = time; quantities = pieces n l } :: flat time (n - 1Z) l
[@@decreases if n <= 0Z then 0Z else n]
let[@def] up (v : t) : t = if v < 0Z then 0Z else v
let[@def] rec most (l : held_four list) : t = match l with [] -> 0Z | h :: r -> up h.h1.count + up h.h2.count + up h.h3.count + up h.h4.count + most r
let rec (most_up @ total) (l : held_four list) : {u : unit | 0Z <= most l} = most_def l; match l with [] -> () | h :: r -> up_def h.h1.count; up_def h.h2.count; up_def h.h3.count; up_def h.h4.count; most_up r
let rec (most_is @ total) (k : {k : t | 0Z <= k}) (is_right : bool) (is_upper : bool) (l : {l : held_four list | k < many l}) : {u : unit | let v = (cell_held is_right is_upper (held_at k l)).count in v <= most l && 0Z <= most l} =
  most_def l; held_at_def k l; many_none l; cell_held_def is_right is_upper (held_at k l);
  match l with [] -> () | h :: r -> many_step h r; up_def h.h1.count; up_def h.h2.count; up_def h.h3.count; up_def h.h4.count; most_up r; if k = 0Z then () else most_is (k - 1Z) is_right is_upper r
let rec (piece_is @ total) (i : t) (k : {k : t | 0Z <= k}) (is_right : bool) (is_upper : bool) (l : {l : held_four list | k < many l}) :
    {u : unit | many (pieces i l) = many l && cell_of_four is_right is_upper (quantity k (pieces i l)) === piece i (cell_held is_right is_upper (held_at k l))} =
  let z = pieces i l in pieces_def i l; held_at_def k l; quantity_def k z; many_none l; cell_held_def is_right is_upper (held_at k l); cell_of_four_def is_right is_upper (quantity k z);
  match l with [] -> () | h :: r -> many_step h r; many_none r; pieces_def i r; (match z with [] -> () | a :: b -> many_step a b; many_none b); if k = 0Z then (if many r = 0Z then () else piece_is i 0Z is_right is_upper r) else piece_is i (k - 1Z) is_right is_upper r
let rec (flat_is @ total) (time : t) (n : {n : t | 0Z <= n}) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) (l : {l : held_four list | many l = 17Z && 0Z <= (cell_held is_right is_upper (held_at k l)).count}) :
    {u : unit | let h = cell_held is_right is_upper (held_at k l) in let m = flat time n l in images_even m && total_in time k is_right is_upper m = (if 1Z <= n && 1Z <= h.count then h.total else 0Z)
      && known_in time k is_right is_upper m = (if h.count < n then h.count else n)} =
  let m = flat time n l in flat_def time n l; images_even_def m; total_in_def time k is_right is_upper m; known_in_def time k is_right is_upper m; in_day_def time time; off_def (-43_200_000Z) 0Z 43_199_999Z;
  if n = 0Z then () else begin piece_is n k is_right is_upper l; piece_def n (cell_held is_right is_upper (held_at k l)); flat_is time (n - 1Z) k is_right is_upper l end
[@@decreases n]
let[@def] full (c : chain) (s : scene) : question =
  let l = corners c s.at in { leave = c.leave; scale = c.scale; time = s.at; place = square (); zones = []; images = flat s.at (most l) l; forests = []; pixels = [] }
let[@def] is_well (c : chain) : bool = weathers_even (c.side * c.side) c.weathers && 1Z <= c.side && 0Z <= c.to_right && c.to_right <= 1_000_000_000Z && 0Z <= c.upward && c.upward <= 1_000_000_000Z
let (full_part @ total) (c : {c : chain | is_well c}) (s : scene) (k : {k : t | 0Z <= k && k < 17Z}) (is_right : bool) (is_upper : bool) :
    {u : unit | let q = full c s in let h = cell_held is_right is_upper (held_at k (corners c s.at)) in is_even q && part_in q (seen_at c s) k is_right is_upper === corner c s.at k is_right is_upper
      && total_in q.time k is_right is_upper q.images = h.total && known_in q.time k is_right is_upper q.images = h.count} =
  let q = full c s in let l = corners c s.at in let p = seen_at c s in full_def c s; is_well_def c; corner_is c s.at k is_right is_upper; most_is k is_right is_upper l; flat_is s.at (most l) k is_right is_upper l; is_even_def q; seen_at_def c s; square_def ();
  part_in_def q p k is_right is_upper; weight_in_def q.place p is_right is_upper; corner_def c s.at k is_right is_upper
let (full_parts @ total) (c : {c : chain | is_well c}) (s : scene) (k : {k : t | 0Z <= k && k < 17Z}) : {u : unit | parts_of (full c s) (seen_at c s) k === four_corners c s.at k} =
  parts_of_def (full c s) (seen_at c s) k; four_corners_def c s.at k; full_part c s k false false; full_part c s k true false; full_part c s k false true; full_part c s k true true
(* Its day is that of the scene. *)
let (full_held @ total) (c : {c : chain | is_well c}) (s : scene) (k : {k : t | 0Z <= k && k < 17Z}) : {u : unit | held_at k (day_of (full c s)) === held_at k (corners c s.at)} =
  let q = full c s in let a = held_at k (day_of q) in let b = held_at k (corners c s.at) in full_part c s k false false; full_part c s k true false; full_part c s k false true; full_part c s k true true;
  day_of_is q k false false; day_of_is q k true false; day_of_is q k false true; day_of_is q k true true; cell_held_def false false a; cell_held_def true false a; cell_held_def false true a; cell_held_def true true a;
  cell_held_def false false b; cell_held_def true false b; cell_held_def false true b; cell_held_def true true b
let rec (full_from @ total) (c : {c : chain | is_well c}) (s : scene) (k : {k : t | 0Z <= k && k <= 17Z}) : {u : unit | held_from k (day_of (full c s)) === held_from k (corners c s.at)} =
  let q = full c s in full_part c s 0Z false false; day_of_is q 0Z false false; is_well_def c; corner_is c s.at 0Z false false; held_on (day_of q) k; held_on (corners c s.at) k; if k = 17Z then () else begin full_held c s k; full_from c s (k + 1Z) end
[@@decreases 17Z - k]
let (full_day @ total) (c : {c : chain | is_well c}) (s : scene) : {u : unit | day_of (full c s) === corners c s.at} = full_from c s 0Z; held_from_def 0Z (day_of (full c s)); held_from_def 0Z (corners c s.at)

(* {1 The two statements about it} *)

let (above_is @ total) (c : {c : chain | is_well c}) (s : scene) (n : {n : t | 0Z <= n && n <= 25Z}) (limit : t) : {u : unit | is_above (full c s) (seen_at c s) n limit === above c s n limit} =
  above_def c s n limit; is_above_def (full c s) (seen_at c s) n limit; is_above_def (no_images c s) (seen_at c s) n limit; if 9Z <= n then full_parts c s (n - 9Z) else ()
let rec (missing_is @ total) (c : {c : chain | is_well c}) (s : scene) (n : {n : t | 0Z <= n && n <= 17Z}) : {u : unit | one_missing (full c s) (seen_at c s) n === some_missing c s.at n} =
  one_missing_def (full c s) (seen_at c s) n; some_missing_def c s.at n; full_def c s; if n = 0Z then () else begin full_parts c s (n - 1Z); missing_is c s (n - 1Z) end
[@@decreases n]
let (split_is @ total) (c : {c : chain | is_well c}) (s : scene) (l : {l : node list | Side_laws.is_tree l}) (k : {k : t | 0Z <= k}) (i : t) : {u : unit | not_wrong (full c s) (seen_at c s) l k i === fits_split c s l k i} =
  not_wrong_def (full c s) (seen_at c s) l k i; fits_split_def c s l k i; Side_laws.is_tree_def l; Side_laws.node_good (many l) 0Z l k;
  match node_at l k with Some (Split v) -> Range_spec.node_in_def (many l) k (Split v); Range_spec.in__def 0Z v.feature 25Z; above_is c s v.feature v.limit | _ -> ()
let rec (never_is @ total) (c : {c : chain | is_well c}) (s : scene) (l : {l : node list | Side_laws.is_tree l}) (n : t) (i : t) : {u : unit | never_wrong (full c s) (seen_at c s) l n i === fits_all c s l n i} =
  never_wrong_def (full c s) (seen_at c s) l n i; fits_all_def c s l n i; if n <= 0Z then () else begin split_is c s l (n - 1Z) i; never_is c s l (n - 1Z) i end
[@@decreases if n <= 0Z then 0Z else n]
let rec (leaves_are @ total) (c : {c : chain | is_well c}) (s : scene) (l : {l : node list | Side_laws.is_tree l}) (n : t) : {u : unit | leaf_sum (full c s) (seen_at c s) l n = leaf_adds c s l n} =
  let q = full c s in let p = seen_at c s in leaf_sum_def q p l n; leaf_adds_def c s l n; if n <= 0Z then () else begin is_leaf_of_def q p l (n - 1Z); number_of_def (node_at l (n - 1Z)); never_is c s l (amount_of l) (n - 1Z); leaves_are c s l (n - 1Z) end
[@@decreases if n <= 0Z then 0Z else n]
let rec (trees_are @ total) (c : {c : chain | is_well c}) (s : scene) (l : {l : tree list | Range_spec.trees_in l}) : {u : unit | trees_sum (full c s) (seen_at c s) l = trees_add c s l} =
  trees_sum_def (full c s) (seen_at c s) l; trees_add_def c s l; Range_spec.trees_in_def l;
  match l with [] -> () | v :: r -> let n = many v.nodes in Range_spec.in__def 1Z n 100_000Z; Side_laws.is_tree_def v.nodes; Range_laws.amount_is v.nodes; Named_laws.named_is n v.nodes; leaves_are c s v.nodes (amount_of v.nodes); trees_are c s r

(* {1 The value} *)

let (value_is @ total) (c : {c : chain | is_well c}) (trees : {l : tree list | Range_spec.trees_in l}) (s : {s : scene | Feature_laws.is_stored (seen_at c s)}) :
    {u : unit | match value_of c trees s with None -> not (has_value c s) | Some v -> has_value c s && v = trees_add c s trees} =
  let q = full c s in let p = seen_at c s in value_of_def c trees s; has_value_def c s; pixel_of_def c s; seen_at_def c s; is_well_def c; let _ : {u : unit | 0Z < c.side * c.side} = () in layers_are s.at 0Z 0Z false false (c.side * c.side) c.weathers;
  full_part c s 0Z false false; full_def c s; square_def (); is_inside_def q p; full_day c s; missing_is c s 17Z; Feature_laws.features_of_def q p; Feature_laws.features_are q p 0Z 0Z; Feature_laws.bands_are p;
  match bands_of p with
  | None -> ()
  | Some v -> (match quantities_at c.leave (weights_of (square ()) c.to_right c.upward) (corners c s.at) with None -> () | Some l -> Walk_laws.is_pixel_def q p; Walk_laws.trees_sum_is q p (nine v l) trees 0Z; trees_are c s trees)

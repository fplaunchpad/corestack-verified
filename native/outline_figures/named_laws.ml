(* Section 4: the answer of named_spec.ml is right by named_plain.ml, and no other is. The proofs about the order are made as those of largest_laws.ml in native/watershed_texts. *)
open Bigint
open Land_spec
open Named_spec
open Named_sorting
open Named_plain
open Plain

(* {1 Counts in a list of features, which do not change when it is put in order} *)

let[@def] rec before_count (k : t) (g : feature) (l : feature list) : t = match l with [] -> 0Z | f :: rest -> before_count k g rest + (if is_before k f g then 1Z else 0Z)
let[@def] equal_size (f : feature) (g : feature) : bool = not (larger f g) && not (larger g f)
(* Another one has the same area and comes later. *)
let[@def] rec some_same (g : feature) (l : feature list) : bool = match l with [] -> false | f :: rest -> (equal_size f g && g.place < f.place) || some_same g rest
let rec (how_many_up @ total) (l : feature list) : {u : unit | 0Z <= how_many l} = how_many_def l; match l with [] -> () | _ :: r -> how_many_up r

let rec (insert_counts @ total) (k : t) (f : feature) (l : {l : feature list | not (is_in f l)}) (g : feature) :
    {u : unit | let r = insert k f l in how_many r = 1Z + how_many l && before_count k g r = before_count k g (f :: l) && some_same g r === some_same g (f :: l)} =
  let r = insert k f l in insert_def k f l; is_in_def f l; how_many_def l; how_many_def r; before_count_def k g l; before_count_def k g r; before_count_def k g (f :: l); some_same_def g l; some_same_def g r; some_same_def g (f :: l);
  match l with
  | [] -> how_many_def []; before_count_def k g []; some_same_def g []
  | h :: rest -> insert_counts k f rest g; before_count_def k g (f :: rest); some_same_def g (f :: rest)
(* All stand at place [i] of the list or later. *)
let[@def] rec from_place (i : t) (l : feature list) : bool = match l with [] -> true | f :: rest -> i <= f.place && from_place i rest
let rec (not_there @ total) (f : feature) (i : {i : t | f.place < i}) (l : {l : feature list | from_place i l}) : {u : unit | not (is_in f l)} =
  from_place_def i l; is_in_def f l; match l with [] -> () | g :: rest -> same_def f g; not_there f i rest
let rec (later_place @ total) (i : t) (j : {j : t | j <= i}) (l : {l : feature list | from_place i l}) : {u : unit | from_place j l} =
  from_place_def i l; from_place_def j l; match l with [] -> () | _ :: rest -> later_place i j rest
let rec (large_from @ total) (least_ : t) (i : t) (c : Area_spec.fraction list) : {u : unit | from_place i (large least_ i c)} =
  let r = large least_ i c in large_def least_ i c; from_place_def i r; match c with [] -> () | _ :: rest -> large_from least_ (i + 1Z) rest; later_place (i + 1Z) i (large least_ (i + 1Z) rest)
let rec (order_counts @ total) (k : t) (least_ : t) (i : t) (c : Area_spec.fraction list) (g : feature) :
    {u : unit | let l = large least_ i c in let r = in_order k l in how_many r = how_many l && before_count k g r = before_count k g l && some_same g r === some_same g l} =
  let l = large least_ i c in large_def least_ i c; in_order_def k l; how_many_def l; before_count_def k g l; some_same_def g l;
  match c with
  | [] -> ()
  | x :: rest ->
    let more = large least_ (i + 1Z) rest in order_counts k least_ (i + 1Z) rest g;
    (match l with
     | f :: _ when 0Z < x.Area_spec.d && least_ * x.Area_spec.d <= x.Area_spec.n -> large_from least_ (i + 1Z) rest; not_there f (i + 1Z) more; order_told k more f; let s = in_order k more in insert_counts k f s g; before_count_def k g (f :: s); some_same_def g (f :: s)
     | _ -> ())

(* {1 No two have the same place} *)

let[@def] rec at_place (p : t) (l : feature list) : bool = match l with [] -> false | f :: rest -> f.place = p || at_place p rest
let[@def] rec apart (l : feature list) : bool = match l with [] -> true | f :: rest -> not (at_place f.place rest) && apart rest
let rec (none_at @ total) (p : t) (i : {i : t | p < i}) (l : {l : feature list | from_place i l}) : {u : unit | not (at_place p l)} = from_place_def i l; at_place_def p l; match l with [] -> () | _ :: rest -> none_at p i rest
let rec (in_at @ total) (f : feature) (l : feature list) : {u : unit | not (is_in f l) || at_place f.place l} = is_in_def f l; at_place_def f.place l; match l with [] -> () | g :: rest -> same_def f g; in_at f rest
let rec (insert_apart @ total) (k : t) (f : feature) (l : feature list) (p : t) :
    {u : unit | at_place p (insert k f l) === (f.place = p || at_place p l) && (at_place f.place l || not (apart l) || apart (insert k f l))} =
  let r = insert k f l in insert_def k f l; at_place_def p l; at_place_def p r; at_place_def f.place l; apart_def l; apart_def r; apart_def []; at_place_def p []; at_place_def f.place [];
  match l with [] -> () | g :: rest -> same_def f g; at_place_def p (f :: l); apart_def (f :: l); insert_apart k f rest p; insert_apart k f rest g.place
let rec (order_apart @ total) (k : t) (least_ : t) (i : t) (c : Area_spec.fraction list) (p : t) : {u : unit | let l = large least_ i c in at_place p (in_order k l) === at_place p l && apart (in_order k l)} =
  let l = large least_ i c in large_def least_ i c; in_order_def k l; at_place_def p l; apart_def []; at_place_def p [];
  match c with
  | [] -> ()
  | x :: rest ->
    let more = large least_ (i + 1Z) rest in order_apart k least_ (i + 1Z) rest p;
    (match l with
     | f :: _ when 0Z < x.Area_spec.d && least_ * x.Area_spec.d <= x.Area_spec.n -> large_from least_ (i + 1Z) rest; none_at f.place (i + 1Z) more; order_apart k least_ (i + 1Z) rest f.place; insert_apart k f (in_order k more) p
     | _ -> ())

(* {1 The list in its order} *)

let rec (none_before @ total) (k : t) (f : feature) (l : {l : feature list | rising k (f :: l)}) : {u : unit | before_count k f l = 0Z} =
  rising_def k (f :: l); before_count_def k f l; match l with [] -> () | g :: rest -> one_of k f g; rising_def k l; rising_def k (f :: rest); (match rest with [] -> () | h :: _ -> through k f g h); none_before k f rest
(* A later one with the same area: then the next one has it as well. *)
let rec (next_same @ total) (k : {k : t | k <> 1Z}) (f : feature) (l : {l : feature list | rising k (f :: l) && apart (f :: l)}) :
    {u : unit | some_same f l === (match l with [] -> false | g :: _ -> equal_size g f)} =
  rising_def k (f :: l); some_same_def f l; apart_def (f :: l);
  match l with
  | [] -> ()
  | g :: rest ->
    at_place_def f.place l; apart_def l; apart_def (f :: rest); is_before_def k f g; equal_size_def g f; rising_def k l; rising_def k (f :: rest);
    (match rest with [] -> some_same_def f [] | h :: _ -> through k f g h; is_before_def k g h; equal_size_def h f; larger_def f g; larger_def g f; larger_def g h; larger_def h g; sizes_through f g h); next_same k f rest

let[@def] rec nth (l : feature list) (n : t) : feature = match l with [] -> { amount = 0Z; over = 1Z; place = 0Z } | f :: rest -> if n <= 1Z then f else nth rest (n - 1Z)
let rec (nth_in @ total) (l : feature list) (n : {n : t | 1Z <= n && n <= how_many l}) : {u : unit | is_in (nth l n) l} =
  nth_def l n; how_many_def l; let f = nth l n in is_in_def f l; match l with [] -> () | g :: rest -> same_def f g; if n <= 1Z then () else nth_in rest (n - 1Z)
let rec (nth_counts @ total) (k : t) (l : {l : feature list | rising k l && apart l}) (n : {n : t | 1Z <= n && n <= how_many l}) :
    {u : unit | let f = nth l n in before_count k f l = n - 1Z && (k = 1Z || is_cut n l === some_same f l)} =
  nth_def l n; how_many_def l; rising_def k l; apart_def l; is_cut_def n l; let f = nth l n in before_count_def k f l; some_same_def f l;
  match l with
  | [] -> ()
  | g :: rest ->
    if n <= 1Z then begin one_of k f g; none_before k f rest; (if k <> 1Z then next_same k f rest else ()); (match rest with [] -> () | h :: _ -> equal_size_def h f) end
    else begin nth_counts k rest (n - 1Z); nth_in rest (n - 1Z); least k g rest f; is_before_def k g f; equal_size_def g f end
let rec (cut_short @ total) (l : feature list) (n : {n : t | n <= 0Z || how_many l <= n}) : {u : unit | not (is_cut n l)} =
  is_cut_def n l; how_many_def l; match l with [] -> () | _ :: rest -> how_many_def []; how_many_up rest; cut_short rest (n - 1Z); (match rest with [] -> () | _ :: more -> how_many_def rest; how_many_up more)
(* Of two of them the one in front has fewer in front of itself. *)
let rec (fewer_before @ total) (k : t) (r : feature) (q : {q : feature | is_before k r q}) (l : feature list) : {u : unit | before_count k r l <= before_count k q l && (not (is_in r l) || before_count k r l < before_count k q l)} =
  before_count_def k r l; before_count_def k q l; is_in_def r l;
  match l with [] -> () | f :: rest -> fewer_before k r q rest; same_def r f; one_of k r r; (if is_before k f r then through k f r q else ())

(* {1 The list and the polygons} *)

let (ground_is @ total) (q : named) (o : outline) : {u : unit | let f = ground_in q o in area_of (region_with q) o === f && 0Z < f.Area_spec.d && 0Z <= f.Area_spec.n} =
  ground_in_def q o; wide_def q; region_with_def q; area_of_def (region_with q) o; Areas_plain.hundredth_def (); Areas_spec.units_def ();
  let f = Wide_spec.area_in (region_with q) (Areas_spec.units ()) o in Areas_spec.fit_def f; Areas_plain.sound_def f
(* The polygon with the number [p], as a feature. *)
let[@def] feature_of (q : named) (o : outline) (p : t) : feature = let f = ground_in q o in ghost_ (ground_is q o); { amount = f.Area_spec.n; over = f.Area_spec.d; place = p }
let[@def] all_large (q : named) (i : t) (l : outline list) : feature list = large q.least i (areas_of (region_with q) l)
let (one_large @ total) (q : named) (i : t) (o : outline) (r : outline list) :
    {u : unit | all_large q i (o :: r) === (let more = all_large q (i + 1Z) r in if is_large q o then feature_of q o i :: more else more)} =
  all_large_def q i (o :: r); all_large_def q (i + 1Z) r; let g = region_with q in areas_of_def g (o :: r); large_def q.least i (areas_of g (o :: r)); ground_is q o; is_large_def q o; feature_of_def q o i
let (no_large @ total) (q : named) (i : t) : {u : unit | all_large q i [] === []} = all_large_def q i []; areas_of_def (region_with q) []; large_def q.least i []
let rec (large_are @ total) (q : named) (i : t) (l : outline list) : {u : unit | how_many (all_large q i l) = large_count q l} =
  large_count_def q l; how_many_def (all_large q i l); match l with [] -> no_large q i | o :: r -> one_large q i o r; large_are q (i + 1Z) r
(* Which features there are. *)
let rec (polygon_low @ total) (p : t) (l : outline list) : {u : unit | 1Z <= p || polygon_at p l === None} = polygon_at_def p l; match l with [] -> () | _ :: r -> polygon_low (p - 1Z) r
let rec (in_large @ total) (q : named) (i : t) (l : outline list) (f : feature) :
    {u : unit | is_in f (all_large q i l) === (i <= f.place && (match polygon_at (f.place - i + 1Z) l with None -> false | Some o -> is_large q o && f === feature_of q o f.place))} =
  is_in_def f (all_large q i l); polygon_at_def (f.place - i + 1Z) l;
  match l with
  | [] -> no_large q i; is_in_def f []
  | o :: r -> one_large q i o r; in_large q (i + 1Z) r f; polygon_low (f.place - i) r; feature_of_def q o i; feature_of_def q o f.place; same_is f (feature_of q o i); is_in_def f (feature_of q o i :: all_large q (i + 1Z) r)
(* How many are in front of the polygon [o] with the number [p], and whether an equal one is behind it. *)
let rec (counts_are @ total) (q : named) (i : t) (l : outline list) (p : t) (o : {o : outline | p < i || polygon_at (p - i + 1Z) l === Some o}) :
    {u : unit | let g = feature_of q o p in let f = ground_in q o in
      before_count q.order g (all_large q i l) = front_count q f p i l && some_same g (all_large q i l) === equal_behind q f p i l} =
  let g = feature_of q o p in let f = ground_in q o in feature_of_def q o p; front_count_def q f p i l; equal_behind_def q f p i l; polygon_at_def (p - i + 1Z) l;
  let here = all_large q i l in before_count_def q.order g here; some_same_def g here;
  match l with
  | [] -> no_large q i
  | x :: r ->
    let y = feature_of q x i in feature_of_def q x i; one_large q i x r; counts_are q (i + 1Z) r p o; let more = all_large q (i + 1Z) r in before_count_def q.order g (y :: more); some_same_def g (y :: more);
    let b = ground_in q x in in_front_def q b i f p; is_before_def q.order y g; larger_def y g; larger_def g y; equal_size_def y g

(* {1 One of the named ones} *)

let[@def] put_in_order (q : named) : feature list = in_order q.order (all_large q 1Z q.polygons)
let (nearest_is @ total) (p : t) (q : {q : t | 0Z < q}) (r : t) : {u : unit | is_nearest p q r === (r = near p q)} = near_def p q; Areas_laws.nearest_is p q r
let (nth_is @ total) (q : named) (j : {j : t | 1Z <= j && j <= how_many (put_in_order q)}) :
    {u : unit | let f = nth (put_in_order q) j in match polygon_at f.place q.polygons with
      | None -> false
      | Some o -> is_large q o && f === feature_of q o f.place && front_count q (ground_in q o) f.place 1Z q.polygons = j - 1Z && (q.order = 1Z || is_cut j (put_in_order q) === equal_behind q (ground_in q o) f.place 1Z q.polygons)} =
  let s = put_in_order q in let l = all_large q 1Z q.polygons in let k = q.order in let f = nth s j in put_in_order_def q; let c = areas_of (region_with q) q.polygons in all_large_def q 1Z q.polygons;
  order_told k l f; order_apart k q.least 1Z c 0Z; nth_in s j; nth_counts k s j; in_large q 1Z q.polygons f; order_counts k q.least 1Z c f; match polygon_at f.place q.polygons with None -> () | Some o -> counts_are q 1Z q.polygons f.place o
let (named_is @ total) (q : {q : named | 0Z < q.unit_}) (j : {j : t | 1Z <= j && j <= how_many (put_in_order q)}) (p : t) (v : t) (w : t) :
    {u : unit | let f = nth (put_in_order q) j in is_named q j p v w === (p = f.place && v = near f.amount f.over && w = near f.amount (f.over * q.unit_))} =
  let s = put_in_order q in let l = all_large q 1Z q.polygons in let k = q.order in let f = nth s j in nth_is q j; is_named_def q j p v w;
  match polygon_at p q.polygons with
  | None -> ()
  | Some o ->
    let g = feature_of q o p in let h = ground_in q o in feature_of_def q o p; ground_is q o; let _ : {u : unit | 0Z < h.Area_spec.d * q.unit_} = () in nearest_is h.Area_spec.n h.Area_spec.d v; nearest_is h.Area_spec.n (h.Area_spec.d * q.unit_) w;
    if is_large q o && front_count q h p 1Z q.polygons = j - 1Z then begin polygon_low p q.polygons;
      put_in_order_def q; let c = areas_of (region_with q) q.polygons in all_large_def q 1Z q.polygons; order_told k l f; order_told k l g; in_large q 1Z q.polygons f; in_large q 1Z q.polygons g; nth_in s j; counts_are q 1Z q.polygons p o; order_counts k q.least 1Z c g;
      order_apart k q.least 1Z c 0Z; nth_counts k s j; one_of k f g;
      if is_before k f g then fewer_before k f g s else if is_before k g f then fewer_before k g f s else () end
    else ()

(* {1 The answer} *)

let (flag_is @ total) (b : bool) : {u : unit | flag b = one_if b} = flag_def b; one_if_def b
let rec (places_are @ total) (q : named) (l : Area_spec.corner option list) (a : t option list) : {u : unit | places_told q l a === (a === places_out (region_with q) l)} =
  let g = region_with q in places_told_def q l a; places_out_def g l; wide_def q; region_with_def q;
  match l with
  | [] -> ()
  | p :: r ->
    let c = place_cell g p in place_cell_def g p; Cell_spec.put_def c (places_out g r); Cell_spec.missing_def 4Z; (match p with None -> () | Some x -> let b = Wide_spec.place_in g x in flag_is b; Cell_spec.known_def (one_if b));
    (match a with _ :: Some _ :: b -> places_are q r b | _ -> ())
let rec (ridges_are @ total) (q : named) (l : part list) (a : t option list) : {u : unit | let g = region_with q in ridges_told q l a === (a === ridges_out g l (places_out g q.places))} =
  let g = region_with q in ridges_told_def q l a; ridges_out_def g l (places_out g q.places); wide_def q; region_with_def q;
  match l with [] -> places_are q q.places a | w :: r -> flag_is (Wide_spec.line_in g w); (match a with Some _ :: b -> ridges_are q r b | _ -> ())
let[@def] behind (q : named) : t option list = let g = region_with q in areas_out (areas_of g q.polygons) (ridges_out g q.ridges (places_out g q.places))
let rec (areas_are @ total) (q : named) (l : outline list) (a : t option list) :
    {u : unit | let g = region_with q in areas_told q l a === (a === areas_out (areas_of g l) (ridges_out g q.ridges (places_out g q.places)))} =
  let g = region_with q in let rest = ridges_out g q.ridges (places_out g q.places) in areas_told_def q l a; areas_of_def g l; areas_out_def (areas_of g l) rest;
  match l with
  | [] -> ridges_are q q.ridges a
  | o :: r -> ground_is q o; let f = ground_in q o in Areas_spec.nearest_def f; (match a with Some v :: b -> Areas_laws.nearest_is f.Area_spec.n f.Area_spec.d v; areas_are q r b | _ -> ())
let[@def] rec dropped (n : t) (l : feature list) : feature list = if n <= 0Z then l else match l with [] -> [] | _ :: r -> dropped (n - 1Z) r
let rec (dropped_step @ total) (n : {n : t | 0Z <= n}) (l : feature list) :
    {u : unit | if n < how_many l then dropped n l === nth l (n + 1Z) :: dropped (n + 1Z) l else dropped n l === []} =
  dropped_def n l; dropped_def (n + 1Z) l; how_many_def l; how_many_up l; nth_def l (n + 1Z); match l with [] -> () | _ :: r -> how_many_up r; dropped_def 0Z r; if n = 0Z then () else dropped_step (n - 1Z) r
let[@def] place_before (q : named) (j : t) : t = if j <= 1Z then 0Z else (nth (put_in_order q) (j - 1Z)).place
let (cut_is @ total) (q : {q : named | 0Z <= q.top}) (j : {j : t | j = smaller q.top (how_many (put_in_order q)) + 1Z}) :
    {u : unit | is_cut_at q (place_before q j) === (q.order <> 1Z && is_cut q.top (put_in_order q))} =
  let s = put_in_order q in smaller_def q.top (how_many s); how_many_up s; let last = place_before q j in place_before_def q j; is_cut_at_def q last; polygon_low 0Z q.polygons;
  if j = 1Z then begin cut_short s q.top end
  else begin nth_is q (j - 1Z); if q.top = j - 1Z then () else begin cut_short s q.top; cut_short s (j - 1Z) end end
let rec (from_are @ total) (q : {q : named | 0Z < q.unit_ && 0Z <= q.top && 0Z <= q.order && q.order <= 1Z}) (cut : t) (j : t) (k : {k : t | 1Z <= j && j <= k + 1Z && k = smaller q.top (how_many (put_in_order q))}) (a : t option list) :
    {u : unit | let s = put_in_order q in named_from q cut j k (place_before q j) a === (cut = one_if (q.order = 0Z && is_cut q.top s) && a === first_out (q.top - j + 1Z) q.unit_ (dropped (j - 1Z) s) (behind q))} =
  let s = put_in_order q in let rest = dropped (j - 1Z) s in named_from_def q cut j k (place_before q j) a; first_out_def (q.top - j + 1Z) q.unit_ rest (behind q); smaller_def q.top (how_many s); dropped_step (j - 1Z) s;
  if k < j then begin cut_is q j; flag_is (is_cut_at q (place_before q j)); areas_are q q.polygons a; behind_def q end
  else match a with
    | Some p :: Some v :: Some w :: b -> named_is q j p v w; place_before_def q (j + 1Z); if is_named q j p v w then from_are q cut (j + 1Z) k b else ()
    | _ -> ()
[@@decreases if k < j then 0Z else k - j + 1Z]
let (named_are @ total) (q : {q : named | not (named_words_bad q)}) (a : t option list) : {u : unit | named_told q a === (a === named_answer q)} =
  named_words_bad_def q; outside_def 0Z q.top 1_000_000Z; outside_def 0Z q.order 1Z; outside_def 1Z q.unit_ 1_000_000_000Z; let g = region_with q in let areas = areas_of g q.polygons in let s = put_in_order q in
  named_told_def q a; named_answer_def q; put_in_order_def q; all_large_def q 1Z q.polygons; told_def q g areas s; behind_def q; large_are q 1Z q.polygons; order_counts q.order q.least 1Z areas { amount = 0Z; over = 1Z; place = 0Z };
  smaller_def q.top (how_many s); how_many_up s; dropped_def 0Z s; place_before_def q 1Z;
  match a with Some _ :: Some cut :: Some k :: b -> if k = smaller q.top (how_many s) then from_are q cut 1Z k b else () | _ -> ()

(* {1 Refusals} *)

let rec (ridges_things @ total) (l : part list) : {u : unit | ridges_in l = many l && things_of_ridges l = ridges_size l && some_ridge_far l === not (ridges_fit l)} =
  ridges_in_def l; many_def l; things_of_ridges_def l; ridges_size_def l; some_ridge_far_def l; ridges_fit_def l; match l with [] -> () | w :: r -> ridges_things r; Land_laws.part_things w; Land_laws.part_is w
let (corner_near @ total) (m : {m : t | 0Z <= m}) (c : Area_spec.corner) :
    {u : unit | corner_wide m c === not (180_000_000_000_000_000Z - m < c.Area_spec.x || c.Area_spec.x < m - 180_000_000_000_000_000Z || 60_000_000_000_000_000Z - m < c.Area_spec.y || c.Area_spec.y < m - 60_000_000_000_000_000Z)} =
  let a = { Area_spec.x = c.Area_spec.x - m; y = c.Area_spec.y - m } in let b = { Area_spec.x = c.Area_spec.x + m; y = c.Area_spec.y + m } in corner_wide_def m c; Land_laws.far_is a; Land_laws.far_is b; Land_plain.is_far_def a; Land_plain.is_far_def b
let rec (ring_near @ total) (m : {m : t | 0Z <= m}) (r : ring) : {u : unit | ring_wide m r === not (some_near_border m r)} = ring_wide_def m r; some_near_border_def m r; match r with [] -> () | c :: s -> corner_near m c; ring_near m s
let rec (part_near @ total) (m : {m : t | 0Z <= m}) (p : part) : {u : unit | part_wide m p === not (part_near_border m p)} = part_wide_def m p; part_near_border_def m p; match p with [] -> () | r :: s -> ring_near m r; part_near m s
let rec (land_near @ total) (m : {m : t | 0Z <= m}) (o : outline) : {u : unit | land_wide m o === not (land_near_border m o)} = land_wide_def m o; land_near_border_def m o; match o with [] -> () | p :: s -> part_near m p; land_near m s
let (named_refusal_is @ total) (q : named) :
    {u : unit | named_refusal q = (if named_words_bad q then 11Z else if named_too_much q then 12Z else if named_out_of_range q then 13Z else 0Z)} =
  named_refusal_def q; named_words_bad_def q; named_too_much_def q; named_out_of_range_def q; Land_laws.range_is 0Z q.margin 10_000_000_000_000Z; Land_laws.range_is 1Z q.round 64Z; Land_laws.range_is 0Z q.order 1Z;
  Land_laws.range_is 1Z q.least 100_000_000_000_000_000Z; Land_laws.range_is 0Z q.top 1_000_000Z; Land_laws.range_is 1Z q.unit_ 1_000_000_000Z; Towns_laws.watersheds_are q.polygons; Towns_laws.places_are q.places; Towns_laws.things_are q.polygons;
  Towns_laws.region_fits_is q.polygons; ridges_things q.ridges; Land_laws.land_things q.region; outside_def 0Z q.margin 10_000_000_000_000Z; if q.margin < 0Z then () else land_near q.margin q.region

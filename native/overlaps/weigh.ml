(* Sums of area times a number: yields (section 7), a raster (11) and land cover (12), said on the list of polygons and on
   the values of the maps. *)
open Bigint
open Area_spec
open Figures_spec
open Laws
open Order

(* {1 Fractions} *)

(* [a] is at most [b]. *)
let[@def] below (a : fraction) (b : fraction) : bool = a.n * b.d <= b.n * a.d

let (plus_area @ total) (a : area) (b : area) : {u : unit | 0Z <= (plus a b).n && 0Z < (plus a b).d} =
  plus_def a b; sign a.n b.d; sign b.n a.d; above_0 a.d b.d

let (skip_below @ total) (y : area) (a : area) (b : {b : area | below a b}) : {u : unit | below a (plus y b)} =
  below_def a b; plus_def y b; below_def a (plus y b); grow (a.n * b.d) (b.n * a.d) y.d; sign y.n b.d; sign (y.n * b.d) a.d;
  let _ : {u : unit | (y.n * b.d + b.n * y.d) * a.d = y.n * b.d * a.d + b.n * a.d * y.d && a.n * (y.d * b.d) = a.n * b.d * y.d} = () in ()

let (add_below @ total) (x : area) (y : {y : area | below x y}) (a : area) (b : {b : area | below a b}) : {u : unit | below (plus x a) (plus y b)} =
  below_def x y; below_def a b; plus_def x a; plus_def y b; below_def (plus x a) (plus y b);
  if x.n = 0Z then begin if y.n = 0Z then () else skip_below y a b end
  else if y.n = 0Z then begin above_0 x.n y.d end
  else if a.n = 0Z then begin if b.n = 0Z then () else begin below_def x (plus b y); skip_below b x y; plus_def b y end end
  else if b.n = 0Z then above_0 a.n b.d else begin
  above_0 a.d b.d; above_0 x.d y.d; grow (x.n * y.d) (y.n * x.d) (a.d * b.d); grow (a.n * b.d) (b.n * a.d) (x.d * y.d);
  let _ : {u : unit | (x.n * a.d + a.n * x.d) * (y.d * b.d) = x.n * y.d * (a.d * b.d) + a.n * b.d * (x.d * y.d)} = () in
  let _ : {u : unit | (y.n * b.d + b.n * y.d) * (x.d * a.d) = y.n * x.d * (a.d * b.d) + b.n * a.d * (x.d * y.d)} = () in () end

(* [v] times an area. *)
let[@def] times_of (v : t) (a : fraction) : fraction = { n = a.n * v; d = a.d }
let (times_area @ total) (v : {v : t | 0Z <= v}) (a : area) : {u : unit | 0Z <= (times_of v a).n && 0Z < (times_of v a).d} = times_of_def v a; sign a.n v

let (times_plus @ total) (v : {v : t | 0Z <= v}) (a : area) (b : area) :
    {u : unit | below (times_of v (plus a b)) (plus (times_of v a) (times_of v b)) && below (plus (times_of v a) (times_of v b)) (times_of v (plus a b))} =
  let l = times_of v (plus a b) in let r = plus (times_of v a) (times_of v b) in
  times_of_def v a; times_of_def v b; times_of_def v (plus a b); plus_def a b; plus_def (times_of v a) (times_of v b); below_def l r; below_def r l;
  if v = 0Z then () else if a.n = 0Z then () else if b.n = 0Z then ()
  else begin above_0 a.n v; above_0 b.n v; let _ : {u : unit | (a.n * v) * b.d + (b.n * v) * a.d = (a.n * b.d + b.n * a.d) * v} = () in () end

let (times_more @ total) (v : t) (w : {w : t | v <= w}) (a : area) : {u : unit | below (times_of v a) (times_of w a)} =
  times_of_def v a; times_of_def w a; below_def (times_of v a) (times_of w a); grow v w (a.n * a.d); sign a.n a.d;
  let _ : {u : unit | a.n * v * a.d = v * (a.n * a.d) && a.n * w * a.d = w * (a.n * a.d)} = () in ()

let (below_through @ total) (a : area) (b : {b : area | below a b}) (c : {c : area | below b c}) : {u : unit | below a c} =
  below_def a b; below_def b c; below_def a c; through a b c

(* {1 Keys that are positions} *)

let[@def] rec comes (k : t) (layer : polygon list) : bool = match layer with [] -> false | p :: later -> p.key = k || comes k later
let[@def] rec all_come (l : t list) (layer : polygon list) : bool = match l with [] -> true | k :: later -> comes k layer && all_come later layer
let[@def] rec mets_come (l : met list) (layer : polygon list) : bool = match l with [] -> true | m :: later -> comes m.of_key layer && mets_come later layer

let rec (more_come @ total) (p : polygon) (l : t list) (layer : {layer : polygon list | all_come l layer}) : {u : unit | all_come l (p :: layer)} =
  all_come_def l layer; all_come_def l (p :: layer); match l with [] -> () | k :: later -> comes_def k (p :: layer); more_come p later layer
let rec (with_key_comes @ total) (k : t) (l : t list) (layer : {layer : polygon list | comes k layer && all_come l layer}) : {u : unit | all_come (with_key k l) layer} =
  with_key_def k l; all_come_def l layer; all_come_def (with_key k l) layer; all_come_def [] layer;
  match l with [] -> () | j :: later -> if k < j then () else if k = j then () else with_key_comes k later layer
let rec (keys_come @ total) (layer : polygon list) : {u : unit | all_come (keys layer) layer} =
  keys_def layer; all_come_def (keys layer) layer;
  match layer with [] -> () | p :: later -> keys_come later; more_come p (keys later) later; comes_def p.key layer; with_key_comes p.key (keys later) layer
let rec (amounts_come @ total) (s : surface) (u : t) (w : corner list list list) (layer : polygon list) (l : t list) (from : {f : polygon list | all_come l f}) :
    {u' : unit | mets_come (amounts s u w layer l) from} =
  all_come_def l from; amounts_def s u w layer l; mets_come_def (amounts s u w layer l) from;
  match l with [] -> () | _ :: later -> amounts_come s u w layer later from
let rec (around_comes @ total) (b : box) (layer : polygon list) (k : {k : t | comes k (around b layer)}) : {u : unit | comes k layer} =
  around_def b layer; comes_def k (around b layer); comes_def k layer;
  match layer with
  | [] -> ()
  | p :: later -> if p.key <= 0Z || apart b (shape_box p.parts Nothing) then around_comes b later k else if p.key = k then () else around_comes b later k
let rec (around_all @ total) (b : box) (layer : polygon list) (l : {l : met list | mets_come l (around b layer)}) : {u : unit | mets_come l layer} =
  mets_come_def l (around b layer); mets_come_def l layer; match l with [] -> () | m :: later -> around_comes b layer m.of_key; around_all b layer later

let (measure_comes @ total) (s : surface) (u : t) (w : corner list list list) (layer : polygon list) : {u' : unit | mets_come (measure s u w layer).each layer} =
  measure_def s u w layer; let b = shape_box w Nothing in let near = around b layer in
  keys_come near; amounts_come s u w near (keys near) near; around_all b layer (amounts s u w near (keys near))

let[@def] rec count (layer : polygon list) : t = match layer with [] -> 0Z | _ :: later -> 1Z + count later

(* The keys of [l] are positions from [k] on in the list, of polygons whose number is at least [from]. *)
let[@def] rec placed (from : t) (k : t) (layer : polygon list) (l : met list) : bool =
  match l with
  | [] -> true
  | m :: later -> k <= m.of_key && m.of_key < k + count layer && from <= number_at (m.of_key - k + 1Z) layer && placed from k layer later

let rec (count_not @ total) (layer : polygon list) : {u : unit | 0Z <= count layer} = count_def layer; match layer with [] -> () | _ :: later -> count_not later

let rec (position_is @ total) (from : t) (k : {k : t | 0Z < k}) (layer : polygon list) (j : {j : t | 0Z < j && comes j (by_position from k layer)}) :
    {u : unit | k <= j && j < k + count layer && from <= number_at (j - k + 1Z) layer} =
  by_position_def from k layer; comes_def j (by_position from k layer); count_def layer; number_at_def (j - k + 1Z) layer;
  match layer with
  | [] -> ()
  | p :: later -> if j = k && k <= j && not (p.key < from) then count_not later else position_is from (k + 1Z) later j

let rec (all_placed @ total) (from : t) (k : {k : t | 0Z < k}) (layer : polygon list) (cover : fraction) (last : {l : t | 0Z <= l})
    (l : {l : met list | each_sound cover last l && mets_come l (by_position from k layer)}) : {u : unit | placed from k layer l} =
  each_sound_def cover last l; mets_come_def l (by_position from k layer); placed_def from k layer l;
  match l with [] -> () | m :: later -> position_is from k layer m.of_key; all_placed from k layer cover m.of_key later

(* {1 Yield} *)

(* Along the list of polygons, position by position: area times yield of those that are met. *)
let[@def] rec by_place (k : t) (layer : polygon list) (l : met list) : fraction =
  match layer with
  | [] -> { n = 0Z; d = 1Z }
  | p :: later ->
    (match l with
     | [] -> { n = 0Z; d = 1Z }
     | m :: more -> if m.of_key = k then plus { n = m.amount.n * p.key; d = m.amount.d } (by_place (k + 1Z) later more) else by_place (k + 1Z) later l)

(* Keys that grow from above [j] on grow from above a lower one too. *)
let (above @ total) (k : t) (j : {j : t | k <= j}) (cover : fraction) (l : {l : met list | each_sound cover j l}) : {u : unit | each_sound cover k l} =
  each_sound_def cover j l; each_sound_def cover k l

let[@def] rec weighted_from (k : t) (layer : polygon list) (l : met list) : fraction =
  match l with [] -> zero () | m :: later -> plus { n = m.amount.n * number_at (m.of_key - k + 1Z) layer; d = m.amount.d } (weighted_from k layer later)

let rec (from_one @ total) (layer : polygon list) (l : met list) : {u : unit | let a = weighted layer l in let b = weighted_from 1Z layer l in a.n = b.n && a.d = b.d} =
  weighted_def layer l; weighted_from_def 1Z layer l;
  match l with
  | [] -> ()
  | m :: later -> from_one layer later; let x = { n = m.amount.n * number_at m.of_key layer; d = m.amount.d } in plus_def x (weighted layer later); plus_def x (weighted_from 1Z layer later)

let rec (step_place @ total) (k : t) (p : polygon) (layer : polygon list) (cover : fraction) (l : {l : met list | each_sound cover k l && placed 0Z k (p :: layer) l}) :
    {u : unit | placed 0Z (k + 1Z) layer l && (let a = weighted_from k (p :: layer) l in let b = weighted_from (k + 1Z) layer l in a.n = b.n && a.d = b.d)} =
  each_sound_def cover k l; placed_def 0Z k (p :: layer) l; placed_def 0Z (k + 1Z) layer l; count_def (p :: layer);
  weighted_from_def k (p :: layer) l; weighted_from_def (k + 1Z) layer l;
  match l with
  | [] -> ()
  | m :: later ->
    number_at_def (m.of_key - k + 1Z) (p :: layer); above k m.of_key cover later; step_place k p layer cover later;
    let x = { n = m.amount.n * number_at (m.of_key - k) layer; d = m.amount.d } in
    plus_def x (weighted_from k (p :: layer) later); plus_def x (weighted_from (k + 1Z) layer later)

let rec (place_right @ total) (k : t) (layer : polygon list) (cover : fraction) (l : {l : met list | each_sound cover (k - 1Z) l && placed 0Z k layer l}) :
    {u : unit | let a = by_place k layer l in let b = weighted_from k layer l in a.n = b.n && a.d = b.d} =
  by_place_def k layer l; weighted_from_def k layer l; each_sound_def cover (k - 1Z) l; placed_def 0Z k layer l; zero_def (); count_def layer;
  match layer with
  | [] -> ()
  | p :: later ->
    match l with
    | [] -> ()
    | m :: more ->
      if m.of_key = k then begin
        number_at_def (m.of_key - k + 1Z) layer; step_place k p later cover more; place_right (k + 1Z) later cover more;
        let x = { n = m.amount.n * p.key; d = m.amount.d } in plus_def x (by_place (k + 1Z) later more); plus_def x (weighted_from k layer more)
      end else begin each_sound_def cover k l; step_place k p later cover l; place_right (k + 1Z) later cover l end

(* The least and the greatest yield in the list; without any, 10,000 and 0. *)
let[@def] rec lowest (layer : polygon list) : t = match layer with [] -> 10_000Z | p :: later -> let r = lowest later in if 0Z <= p.key && p.key < r then p.key else r
let[@def] rec highest (layer : polygon list) : t = match layer with [] -> 0Z | p :: later -> let r = highest later in if r < p.key then p.key else r

let rec (number_between @ total) (layer : polygon list) (j : {j : t | 1Z <= j && 0Z <= number_at j layer}) :
    {u : unit | lowest layer <= number_at j layer && number_at j layer <= highest layer} =
  number_at_def j layer; lowest_def layer; highest_def layer; match layer with [] -> () | _ :: later -> if j <= 1Z then () else number_between later (j - 1Z)
let rec (ends_sign @ total) (layer : polygon list) : {u : unit | 0Z <= lowest layer && 0Z <= highest layer} =
  lowest_def layer; highest_def layer; match layer with [] -> () | _ :: later -> ends_sign later

(* A sum of area times number is between the least and the greatest number times the area. *)
let (times_between @ total) (low : {v : t | 0Z <= v}) (v : {v : t | low <= v}) (high : {h : t | v <= h}) (a : area) (s : area) (t : {t : area | below (times_of low t) s && below s (times_of high t)}) :
    {u : unit | below (times_of low (plus a t)) (plus (times_of v a) s) && below (plus (times_of v a) s) (times_of high (plus a t))} =
  times_area low a; times_area v a; times_area high a; times_area low t; times_area high t; plus_area a t; times_area low (plus a t); times_area high (plus a t);
  times_plus low a t; times_plus high a t; times_more low v a; times_more v high a;
  add_below (times_of low a) (times_of v a) (times_of low t) s; add_below (times_of v a) (times_of high a) s (times_of high t);
  plus_area (times_of low a) (times_of low t); plus_area (times_of high a) (times_of high t); plus_area (times_of v a) s;
  below_through (times_of low (plus a t)) (plus (times_of low a) (times_of low t)) (plus (times_of v a) s);
  below_through (plus (times_of v a) s) (plus (times_of high a) (times_of high t)) (times_of high (plus a t))

let rec (weighted_between @ total) (layer : polygon list) (l : {l : met list | sized l && placed 0Z 1Z layer l}) :
    {u : unit | let a = weighted layer l in 0Z <= a.n && 0Z < a.d && 0Z <= (total l).n && 0Z < (total l).d && below (times_of (lowest layer) (total l)) a && below a (times_of (highest layer) (total l))} =
  weighted_def layer l; total_def l; sized_def l; placed_def 0Z 1Z layer l; zero_def (); ends_sign layer;
  match l with
  | [] ->
    let z = zero () in times_of_def (lowest layer) z; times_of_def (highest layer) z; below_def (times_of (lowest layer) z) z; below_def z (times_of (highest layer) z)
  | m :: later ->
    weighted_between layer later; number_between layer m.of_key; let v = number_at m.of_key layer in
    times_of_def v m.amount; times_area v m.amount; plus_area (times_of v m.amount) (weighted layer later); plus_area m.amount (total later);
    times_between (lowest layer) v (highest layer) m.amount (weighted layer later) (total later)

(* [q] is [unit] times [sum] over [of_area]. *)
let[@def] is_mean (q : t) (unit : t) (sum : fraction) (of_area : fraction) : bool = rounds_to q (unit * (sum.n * of_area.d)) (sum.d * of_area.n)
let (mean_says @ total) (unit : t) (sum : area) (a : whole) : {u : unit | is_mean (nearest (ratio unit sum a)) unit sum a} =
  let f = ratio unit sum a in ratio_def unit sum a; above_0 sum.d a.n; nearest_says f; is_mean_def (nearest f) unit sum a

let (mean_between @ total) (q : t) (unit : {v : t | 0Z < v}) (sum : area) (a : {a : whole | is_mean q unit sum a}) (low : t)
    (high : {h : t | below (times_of low a) sum && below sum (times_of h a)}) : {u : unit | unit * low <= q && q <= unit * high} =
  is_mean_def q unit sum a; times_of_def low a; times_of_def high a; below_def (times_of low a) sum; below_def sum (times_of high a); above_0 sum.d a.n;
  grow (a.n * low * sum.d) (sum.n * a.d) unit; grow (sum.n * a.d) (a.n * high * sum.d) unit;
  let _ : {u : unit | unit * low * (sum.d * a.n) = a.n * low * sum.d * unit && unit * high * (sum.d * a.n) = a.n * high * sum.d * unit} = () in
  stays q (unit * (sum.n * a.d)) (sum.d * a.n) (unit * low) (unit * high)

let[@def] yield_says (known : fraction) (layer : polygon list) (m : measure) (f : figures) : bool =
  match f with
  | Yield_is r ->
    let sum = by_place 1Z layer m.each in
    is_mean r.over_whole 100Z sum m.whole && 0Z <= r.over_whole
    && is_share r.known_share m.cover m.whole && 0Z <= r.known_share && r.known_share <= 1_000_000Z
    && is_rest r.double_too (total m.each) m.cover m.whole && 0Z <= r.double_too
    && (match r.over_known with
        | None -> not (at_least known m.cover m.whole) || m.cover.n = 0Z
        | Some q ->
          at_least known m.cover m.whole && 0Z < m.cover.n && is_mean q 100Z sum (total m.each) && 100Z * lowest layer <= q && q <= 100Z * highest layer)
  | _ -> false

(* The same numbers above and below. *)
let (mean_same @ total) (q : t) (unit : t) (a : fraction) (b : {b : fraction | a.n = b.n && a.d = b.d}) (c : {c : fraction | is_mean q unit a c}) : {u : unit | is_mean q unit b c} =
  is_mean_def q unit a c; is_mean_def q unit b c

let (yield_right @ total) (known : fraction) (layer : polygon list) (m : {m : measure | sound m && 0Z < m.whole.n && mets_come m.each (by_position 0Z 1Z layer)}) :
    {u : unit | yield_says known layer m (yield_of known layer m)} =
  sound_parts m; sound_keys m.cover 0Z m.each 0Z; all_placed 0Z 1Z layer m.cover 0Z m.each;
  let sum = weighted layer m.each in let w = m.whole in let t = total m.each in
  weighted_between layer m.each; place_right 1Z layer m.cover m.each; from_one layer m.each; total_sign w m.each; at_most_def m.cover t;
  yield_of_def known layer m; yield_says_def known layer m (yield_of known layer m);
  mean_says 100Z sum w; mean_same (nearest (ratio 100Z sum w)) 100Z sum (by_place 1Z layer m.each) w;
  is_mean_def (nearest (ratio 100Z sum w)) 100Z sum w; above_0 sum.d w.n; sign sum.n w.d;
  rounds_to_def (nearest (ratio 100Z sum w)) (100Z * (sum.n * w.d)) (sum.d * w.n);
  (if nearest (ratio 100Z sum w) < 0Z then grow (2Z * nearest (ratio 100Z sum w) + 1Z) (-1Z) (sum.d * w.n) else ());
  share_says m.cover w; share_range (share m.cover w) m.cover w; rest_says t m.cover w; reach_is known m.cover w;
  if reaches known m.cover w && 0Z < m.cover.n then begin
    above_0 m.cover.n t.d; let q = nearest (ratio 100Z sum t) in
    (if t.n = 0Z then () else ());
    mean_says 100Z sum t; mean_between q 100Z sum t (lowest layer) (highest layer); mean_same q 100Z sum (by_place 1Z layer m.each) t
  end else ()

(* The figures of one watershed are those of plain.ml, section by section. [one] and [two] are its cells, [x] and [y] the same as places of the line [l],
   and the figures stand in the answer [a] from place [o] on. *)
open Bigint
open Cell_spec
open Rule_spec
open Question_spec
open Plain
open Place_laws
open Cell_laws
open Row_laws

let (cell_at @ total) (v : view) (l : {l : cell list | is_row v 0Z l && not (v.f < 0Z)}) (i : {i : t | 0Z <= i && i < places l}) : {u : unit | (at l i).why = why v i && ((at l i).why <> 0Z || num (at l i) = seen v i)} =
  at_told v 0Z l i; number_is v i (at l i)
let (alone_is @ total) (c : cell) : {u : unit | let f = alone c in f.reason = c.why && f.v = (if c.why = 0Z then num c else gone ())} =
  alone_def c; figure_def [ c ] (num c); first_missing_def [ c ]; first_missing_def []; none_def c.why; known_def (num c)

(* {1 Section 3} *)

let (worse_told @ total) (l : word list) (x : {x : view | x.f = 2Z}) (y : {y : view | y.f = 4Z}) (one : {r : cell list | is_row x 0Z r && places r = 2Z}) (two : {r : cell list | is_row y 0Z r && places r = 4Z}) (a : t list)
    (o : {o : t | outs a o (worse (number_at l 1Z) (number_at l 2Z) one two)}) : {u : unit | worse_says l x y a o} =
  let second = number_at l 1Z in let limit = number_at l 2Z in
  worse_def second limit one two; worse_says_def l x y a o; let f = worse_area one two in let g = low_yield second limit one two in
  put_told a o f (put g []); put_told a (o + 2Z) g [];
  worse_area_def one two; low_yield_def second limit one two;
  cell_at x one 0Z; cell_at x one 1Z; cell_at y two 0Z; cell_at y two 1Z; cell_at y two 2Z; cell_at y two 3Z;
  let fb = at one 0Z in let fs = at one 1Z in let ds = at two 0Z in let td = at two 1Z in let ts = at two 2Z in let all = at two 3Z in
  let cells = [ fb; fs; ds; td; ts ] in figure_def cells (sum cells); sum_def cells; sum_def [ fs; ds; td; ts ]; let few = [ ds; td; ts ] in
  first_missing_def cells; first_missing_def [ fs; ds; td; ts ]; first_missing_def few; first_missing_def [ td; ts ]; first_missing_def [ ts ]; first_missing_def [];
  sum_def few; sum_def [ td; ts ]; sum_def [ ts ]; sum_def [ all ]; sum_def []; first_missing_def [ all ]; first_missing_def [ fb; fs; all ]; first_missing_def [ fs; all ];
  let other = if second = 1Z then few else [ all ] in let v = one_if (num fb + num fs > limit && sum other > limit) in
  figure_def (fb :: fs :: other) v; one_if_def (num fb + num fs > limit && sum other > limit);
  none_def (first_missing cells); none_def (first_missing (fb :: fs :: other)); known_def (sum cells); known_def v;
  first_why_def x 0Z 2Z; first_why_def x 1Z 2Z; first_why_def x 2Z 2Z; first_why_def y 0Z 3Z; first_why_def y 1Z 3Z; first_why_def y 2Z 3Z; first_why_def y 3Z 3Z;
  let lost = seen x 0Z + seen x 1Z in let fewer = seen y 0Z + seen y 1Z + seen y 2Z in
  figure_is a o (or_else (first_why x 0Z 2Z) (first_why y 0Z 3Z)) (fewer + lost) f;
  figure_is a (o + 2Z) (or_else (first_why x 0Z 2Z) (if second = 1Z then first_why y 0Z 3Z else why y 3Z)) (if lost <= limit || (if second = 1Z then fewer else seen y 3Z) <= limit then 0Z else 1Z) g

(* {1 Section 4} *)

let (trees_told @ total) (l : word list) (x : {x : view | x.f = 1Z}) (y : {y : view | y.f = 2Z}) (one : {r : cell list | is_row x 0Z r && places r = 1Z}) (two : {r : cell list | is_row y 0Z r && places r = 2Z}) (a : t list)
    (o : {o : t | outs a o (trees (number_at l 1Z) one two)}) : {u : unit | trees_say l x y a o} =
  let part = number_at l 1Z in trees_def part one two; trees_say_def l x y a o; cell_at x one 0Z; cell_at y two 0Z; cell_at y two 1Z;
  let up = at one 0Z in let down = at two 0Z in let farm = at two 1Z in let r = nearest (part * num down) 100Z in let f = figure [ down ] r in
  put_told a o (alone up) (put (alone down) (put (alone farm) (put f []))); put_told a (o + 2Z) (alone down) (put (alone farm) (put f [])); put_told a (o + 4Z) (alone farm) (put f []); put_told a (o + 6Z) f [];
  alone_is up; alone_is down; alone_is farm; figure_def [ down ] r; first_missing_def [ down ]; first_missing_def []; none_def down.why; known_def r;
  figure_is a o (why x 0Z) (seen x 0Z) (alone up); figure_is a (o + 2Z) (why y 0Z) (seen y 0Z) (alone down); figure_is a (o + 4Z) (why y 1Z) (seen y 1Z) (alone farm); quotient_is a (o + 6Z) (why y 0Z) (part * seen y 0Z) 100Z f

(* {1 Section 6} *)

let rec (knowns_up @ total) (l : cell list) : {u : unit | 0Z <= knowns l} = knowns_def l; one_if_def true; one_if_def false; match l with [] -> () | _ :: r -> knowns_up r
(* When no cell is known and there is one, the first is missing. *)
let (none_known @ total) (l : {l : cell list | knowns l = 0Z}) : {u : unit | places l = 0Z || first_missing l <> 0Z} = knowns_def l; places_def l; first_missing_def l; one_if_def true; match l with [] -> () | _ :: r -> knowns_up r
let (product @ total) (a : {a : t | 0Z < a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z < a * b} = ()

let (shares_told @ total) (l : word list) (x : {x : view | x.f = 1Z + number_at l 5Z && 0Z <= number_at l 5Z}) (y : {y : view | y.f = 1Z}) (one : {r : cell list | is_row x 0Z r && places r = x.f && all_up r}) (two : {r : cell list | is_row y 0Z r && places r = 1Z}) (a : t list)
    (o : {o : t | outs a o (shares (number_at l 1Z) one two)}) : {u : unit | shares_say l x y a o} =
  let gaps = number_at l 1Z in let n = number_at l 5Z in shares_def gaps one two; shares_say_def l x y a o; cell_at x one 0Z; cell_at y two 0Z; up_at one 0Z;
  let area = at one 0Z in let years = years_of one in let c = at two 0Z in years_of_def one; is_row_def x 0Z one; places_def one;
  known_is x 1Z years; gap_is x gaps 1Z years; count_up x 1Z (n + 1Z);
  let k = knowns years in let total = known_sum years in let r = nearest (10_000Z * total) (k * num area) in let s = nearest (10_000Z * num c) (num area) in
  let f = mean_share gaps area years in let g = cropped_share area c in
  put_told a o f (k :: places years :: put g []); outs_def a (o + 2Z) (k :: places years :: put g []); outs_def a (o + 3Z) (places years :: put g []); put_told a (o + 4Z) g [];
  mean_share_def gaps area years; none_def area.why; none_def 5Z; let gap = gap_reason gaps years in none_def gap; known_def r; gap_reason_def gaps years; one_if_def true;
  (* Without a known year there is a reason, so the divisor is above 0. *)
  (if gap = 0Z && k = 0Z then none_known years else ());
  let _ : {u : unit | gap <> 0Z || num area = 0Z || area.why <> 0Z || 0Z < k * num area} = (if gap = 0Z && num area <> 0Z && area.why = 0Z then product k (num area) else ()) in
  quotient_is a o (if why x 0Z <> 0Z then why x 0Z else if seen x 0Z = 0Z then 5Z else why_years x gaps 1Z (n + 1Z)) (10_000Z * known_total x 1Z (n + 1Z)) (known_count x 1Z (n + 1Z) * seen x 0Z) f;
  cropped_share_def area c; figure_if_def [ area; c ] (num area <> 0Z) s; first_missing_def [ area; c ]; first_missing_def [ c ]; first_missing_def []; none_def (first_missing [ area; c ]); known_def s; none_def 5Z;
  quotient_is a (o + 4Z) (or_else (why x 0Z) (or_else (why y 0Z) (if seen x 0Z = 0Z then 5Z else 0Z))) (10_000Z * seen y 0Z) (seen x 0Z) g

(* {1 Lists: sections 7, 10 and 12} *)

let rec (again_is @ total) (l : word list) (y : t) (i : t) (e : {e : t list | nums l i e}) : {u : unit | comes_again l y i (i + length e) === is_in y e} =
  nums_def l i e; length_def e; Refusal_laws.length_up e; comes_again_def l y i (i + length e); is_in_def y e; match e with [] -> () | _ :: r -> Refusal_laws.length_up r; again_is l y (i + 1Z) r
let rec (different_is @ total) (l : word list) (w : t) (i : t) (e : {e : t list | nums l i e}) : {u : unit | last_ones l w i (i + length e) = different w e} =
  nums_def l i e; length_def e; Refusal_laws.length_up e; last_ones_def l w i (i + length e); different_def w e; one_if_def true; one_if_def false;
  match e with [] -> () | v :: r -> Refusal_laws.length_up r; again_is l v (i + 1Z) r; one_if_def (v <> w && not (is_in v r)); different_is l w (i + 1Z) r
let rec (total_is @ total) (l : word list) (i : t) (e : {e : t list | nums l i e}) : {u : unit | added l i (i + length e) = total e} =
  nums_def l i e; length_def e; Refusal_laws.length_up e; added_def l i (i + length e); total_def e; match e with [] -> () | _ :: r -> Refusal_laws.length_up r; total_is l (i + 1Z) r
let rec (labels_are @ total) (l : word list) (k : t) (i : t) (e : {e : t list | nums l i e}) : {u : unit | within l i (i + length e) k k = labels k e} =
  nums_def l i e; length_def e; Refusal_laws.length_up e; within_def l i (i + length e) k k; labels_def k e; match e with [] -> () | v :: r -> Refusal_laws.length_up r; one_if_def (v = k); labels_are l k (i + 1Z) r
let rec (other_labels_are @ total) (l : word list) (i : t) (e : {e : t list | nums l i e}) : {u : unit | length e - within l i (i + length e) 0Z 3Z = other_labels e} =
  nums_def l i e; length_def e; Refusal_laws.length_up e; within_def l i (i + length e) 0Z 3Z; other_labels_def e;
  match e with [] -> () | v :: r -> Refusal_laws.length_up r; one_if_def (v <> 0Z && v <> 1Z && v <> 2Z && v <> 3Z); other_labels_are l (i + 1Z) r

let (upstream_told @ total) (l : word list) (x : {x : view | x.f = -1Z && x.l === l}) (y : {y : view | y.f = 1Z}) (one : {r : cell list | is_row x 0Z r && places r = 1Z}) (two : {r : cell list | is_row y 0Z r && places r = 1Z}) (a : t list)
    (o : {o : t | outs a o (water_and_fire (number_at l 1Z) x.key one two)}) : {u : unit | upstream_says l x y a o} =
  let quiet = number_at l 1Z in water_and_fire_def quiet x.key one two; upstream_says_def l x y a o; at_told x 0Z one 0Z; cell_at y two 0Z;
  let c = at one 0Z in let d = at two 0Z in let e = entries c in list_is x c; let f = upstream x.key c in let g = fires quiet d in
  put_told a o f (put g []); put_told a (o + 2Z) g []; upstream_def x.key c; none_def c.why; none_def 4Z; known_def (different x.key e); why_list_def x;
  (if c.why = 0Z then begin Refusal_laws.gone_is l (first_entry x) e; different_is l x.key (first_entry x) e end else ());
  figure_is a o (why_list x) (last_ones l x.key (first_entry x) (end_entry x)) f;
  fires_def quiet d; alone_is d; known_def 0Z;
  if quiet = 1Z && d.why = 4Z then figure_is a (o + 2Z) 0Z 0Z g else figure_is a (o + 2Z) (why y 0Z) (seen y 0Z) g

let (streams_told @ total) (l : word list) (x : {x : view | x.f = -1Z && x.l === l}) (one : {r : cell list | is_row x 0Z r && places r = 1Z}) (a : t list) (o : {o : t | outs a o (streams one)}) : {u : unit | streams_say l x a o} =
  streams_def one; streams_say_def l x a o; at_told x 0Z one 0Z; let c = at one 0Z in let e = entries c in list_is x c;
  let f = if c.why <> 0Z then none c.why else if is_in (m ()) e then none 4Z else known (total e) in
  put_told a o f []; none_def c.why; none_def 4Z; known_def (total e); why_list_def x;
  (if c.why = 0Z then begin Refusal_laws.gone_is l (first_entry x) e; total_is l (first_entry x) e end else ());
  figure_is a o (why_list x) (added l (first_entry x) (end_entry x)) f

let (weeks_told @ total) (l : word list) (x : {x : view | x.f = -1Z && x.l === l}) (one : {r : cell list | is_row x 0Z r && places r = 1Z}) (a : t list) (o : {o : t | outs a o (weeks one)}) : {u : unit | weeks_say l x a o} =
  weeks_def one; weeks_say_def l x a o; at_told x 0Z one 0Z; let c = at one 0Z in let e = entries c in list_is x c;
  let season = (match e with [] -> false | _ -> true) in let i = first_entry x in let stop = end_entry x in
  let reason = or_else (why x 0Z) (if stop <= i then 5Z else 0Z) in
  let f (v : t) : {f : figure | f === figure_if [ c ] season v} = figure_if [ c ] season v in
  let p4 = put (f (other_labels e)) [] in let p3 = put (f (labels 3Z e)) p4 in let p2 = put (f (labels 2Z e)) p3 in let p1 = put (f (labels 1Z e)) p2 in
  put_told a o (f (labels 0Z e)) p1; put_told a (o + 2Z) (f (labels 1Z e)) p2; put_told a (o + 4Z) (f (labels 2Z e)) p3; put_told a (o + 6Z) (f (labels 3Z e)) p4; put_told a (o + 8Z) (f (other_labels e)) [];
  (if c.why = 0Z then begin labels_are l 0Z i e; labels_are l 1Z i e; labels_are l 2Z i e; labels_are l 3Z i e; other_labels_are l i e; length_def e; (match e with [] -> () | _ :: r -> Refusal_laws.length_up r) end else ());
  let one (v : t) : {u : unit | let g = f v in g.reason = reason && g.v = (if reason = 0Z then v else gone ())} =
    figure_if_def [ c ] season v; first_missing_def [ c ]; first_missing_def []; none_def c.why; none_def 5Z; known_def v; ignore (f v : figure) in
  one (labels 0Z e); one (labels 1Z e); one (labels 2Z e); one (labels 3Z e); one (other_labels e);
  figure_is a o reason (within l i stop 0Z 0Z) (f (labels 0Z e)); figure_is a (o + 2Z) reason (within l i stop 1Z 1Z) (f (labels 1Z e)); figure_is a (o + 4Z) reason (within l i stop 2Z 2Z) (f (labels 2Z e));
  figure_is a (o + 6Z) reason (within l i stop 3Z 3Z) (f (labels 3Z e)); figure_is a (o + 8Z) reason (stop - i - within l i stop 0Z 3Z) (f (other_labels e))

(* {1 Section 9} *)

let (loss_told @ total) (l : word list) (x : {x : view | x.f = 3Z}) (y : {y : view | y.f = 2Z}) (one : {r : cell list | is_row x 0Z r && places r = 3Z && all_up r}) (two : {r : cell list | is_row y 0Z r && places r = 2Z}) (a : t list)
    (o : {o : t | outs a o (tree_shares (number_at l 1Z) one two)}) : {u : unit | loss_says l x y a o} =
  let gaps = number_at l 1Z in tree_shares_def gaps one two; loss_says_def l x y a o; cell_at y two 0Z; cell_at y two 1Z; known_is x 0Z one; gap_is x gaps 0Z one; sum_up one; knowns_up one;
  let d = at two 0Z in let g = at two 1Z in let k = knowns one in let all = known_sum one in let gap = gap_reason gaps one in
  let f = mean_trees gaps one in let loss = against_mean gaps one d in let gain = against_mean gaps one g in
  let rest = put loss (put gain []) in
  put_told a o f (k :: places one :: rest); outs_def a (o + 2Z) (k :: places one :: rest); outs_def a (o + 3Z) (places one :: rest); put_told a (o + 4Z) loss (put gain []); put_told a (o + 6Z) gain [];
  mean_trees_def gaps one; none_def gap; known_def (nearest all k); gap_reason_def gaps one; (if k = 0Z then none_known one else ());
  quotient_is a o (why_years x gaps 0Z 3Z) all k f;
  let one_share (c : cell) (j : {j : t | c.why = why y j && (c.why <> 0Z || num c = seen y j)}) (o : {o : t | let f = against_mean gaps one c in out a o = f.v && out a (o + 1Z) = f.reason}) :
      {u : unit | is_quotient a o (or_else (why_years x gaps 0Z 3Z) (or_else (why y j) (if known_total x 0Z 3Z = 0Z then 5Z else 0Z))) (10_000Z * (known_count x 0Z 3Z * seen y j)) (known_total x 0Z 3Z)} =
    let r = nearest (10_000Z * k * num c) all in
    against_mean_def gaps one c; none_def gap; figure_if_def [ c ] (all <> 0Z) r; first_missing_def [ c ]; first_missing_def []; none_def c.why; none_def 5Z; known_def r;
    quotient_is a o (or_else (why_years x gaps 0Z 3Z) (or_else (why y j) (if known_total x 0Z 3Z = 0Z then 5Z else 0Z))) (10_000Z * (known_count x 0Z 3Z * seen y j)) (known_total x 0Z 3Z) (against_mean gaps one c) in
  one_share d 0Z (o + 4Z); one_share g 1Z (o + 6Z)

(* {1 Section 8} *)

(* All cells are known. *)
let[@def] rec all_known (l : cell list) : bool = match l with [] -> true | c :: r -> c.why = 0Z && all_known r
let rec (none_missing @ total) (l : cell list) : {u : unit | (first_missing l = 0Z) === all_known l} = first_missing_def l; all_known_def l; match l with [] -> () | _ :: r -> none_missing r
let rec (known_at @ total) (l : {l : cell list | all_known l}) (i : {i : t | 0Z <= i && i < places l}) : {u : unit | (at l i).why = 0Z} = all_known_def l; places_def l; at_def l i; match l with [] -> () | _ :: r -> if i = 0Z then () else known_at r (i - 1Z)
let rec (falls_is @ total) (x : {x : view | not (x.f < 0Z)}) (i : t) (l : {l : cell list | is_row x i l && all_known l && i + places l = 11Z}) : {u : unit | falls l === some_fall x (i + 1Z)} =
  is_row_def x i l; all_known_def l; places_def l; falls_def l; some_fall_def x (i + 1Z); some_fall_def x (i + 2Z);
  match l with [] -> () | c :: r -> number_is x i c; is_row_def x (i + 1Z) r; places_def r; all_known_def r; (match r with [] -> () | d :: more -> places_up more; number_is x (i + 1Z) d; falls_is x (i + 1Z) r)
let rec (lows_up @ total) (edge : t) (t : t) (l : cell list) : {u : unit | 0Z <= lows edge t l && lows edge t l <= places l} = lows_def edge t l; places_def l; one_if_def true; one_if_def false; match l with [] -> () | c :: r -> one_if_def (is_low edge t c); lows_up edge t r
(* When the values do not fall, the low ones are the first. *)
let rec (no_lows @ total) (edge : t) (t : t) (l : {l : cell list | not (falls l) && (match l with [] -> true | c :: _ -> not (is_low edge t c))}) : {u : unit | lows edge t l = 0Z} =
  lows_def edge t l; falls_def l; one_if_def false; match l with [] -> () | c :: r -> is_low_def edge t c; (match r with [] -> lows_def edge t r | d :: _ -> is_low_def edge t d; no_lows edge t r)
let rec (low_first @ total) (edge : t) (t : t) (l : {l : cell list | not (falls l)}) (i : {i : t | 0Z <= i && i < places l}) : {u : unit | is_low edge t (at l i) === (i < lows edge t l)} =
  lows_def edge t l; falls_def l; places_def l; at_def l i; one_if_def true; one_if_def false;
  match l with [] -> () | c :: r ->
    one_if_def (is_low edge t c); falls_def r; lows_up edge t r; is_low_def edge t c;
    (if is_low edge t c then () else no_lows edge t l);
    if i = 0Z then () else low_first edge t r (i - 1Z)
let rec (last_low_is @ total) (x : {x : view | not (x.f < 0Z)}) (edge : {e : t | e = 0Z || e = 1Z}) (t : t) (l : {l : cell list | is_row x 0Z l && all_known l && not (falls l)}) (i : {i : t | 0Z <= i && i <= places l}) :
    {u : unit | last_low x edge t i = (if i <= lows edge t l then i else lows edge t l)} =
  last_low_def x edge t i; lows_up edge t l;
  if i = 0Z then () else begin cell_at x l (i - 1Z); known_at l (i - 1Z); low_first edge t l (i - 1Z); is_low_def edge t (at l (i - 1Z)); last_low_is x edge t l (i - 1Z) end
[@@decreases if 0Z <= i then i else 0Z]
let rec (last_missing @ total) (l : cell list) (c : cell) : {u : unit | first_missing (with_last l c) = or_else (first_missing l) c.why} =
  with_last_def l c; first_missing_def l; first_missing_def (with_last l c); first_missing_def []; match l with [] -> () | _ :: r -> last_missing r c

let (weighed @ total) (p : t) (q : t) (v : t) (w : t) (t : t) : {u : unit | p * (w - v) + (q - p) * (t - v) = p * (w - t) + q * (t - v)} = ()
let (nutrient_told @ total) (l : word list) (x : {x : view | x.f = 11Z}) (y : {y : view | y.f = 1Z}) (one : {r : cell list | is_row x 0Z r && places r = 11Z}) (two : {r : cell list | is_row y 0Z r && places r = 1Z}) (a : t list)
    (o : {o : t | (number_at l 1Z = 0Z || number_at l 1Z = 1Z) && outs a o (nutrient (number_at l 1Z) (number_at l 2Z) one two)}) : {u : unit | nutrient_says l x y a o} =
  let edge = number_at l 1Z in let t = number_at l 2Z in nutrient_def edge t one two; nutrient_says_def l x y a o; cell_at y two 0Z;
  let z = share_low edge t one in let j = lows edge t one in let c = at two 0Z in let rises = not (falls one) in let more = with_last one c in
  let r1 = nearest (100Z * z.up) z.down in let r4 = nearest (z.up * num c) (100Z * z.down) in
  let f1 = figure_if one rises r1 in let f2 = figure_if one rises (percent_of j) in let f3 = figure_if one rises (percent_of (j + 1Z)) in let f4 = figure_if more rises r4 in
  put_told a o f1 (put f2 (put f3 (put f4 []))); put_told a (o + 2Z) f2 (put f3 (put f4 [])); put_told a (o + 4Z) f3 (put f4 []); put_told a (o + 6Z) f4 [];
  figure_if_def one rises r1; figure_if_def one rises (percent_of j); figure_if_def one rises (percent_of (j + 1Z)); figure_if_def more rises r4;
  let missing = first_missing one in first_is x 0Z one; last_missing one c; none_missing one; none_def missing; none_def (first_missing more); none_def 5Z; known_def r1; known_def (percent_of j); known_def (percent_of (j + 1Z)); known_def r4;
  let i = last_low x edge t 11Z in let falls_ = (if some_fall x 1Z then 5Z else 0Z) in let reason = or_else missing falls_ in
  let whole = if i = 0Z || i = 11Z then 1Z else seen x i - seen x (i - 1Z) in
  let parts = if i = 0Z then 0Z else if i = 11Z then 100Z else stair i * (seen x i - t) + stair (i + 1Z) * (t - seen x (i - 1Z)) in
  (if missing = 0Z then begin
    falls_is x 0Z one;
    if rises then begin
      last_low_is x edge t one 11Z; lows_up edge t one; percent_of_def j; percent_of_def (j + 1Z); stair_def j; stair_def (j + 1Z); share_low_def edge t one;
      if j = 0Z || j = 11Z then () else begin
        cell_at x one (j - 1Z); cell_at x one j; known_at one (j - 1Z); known_at one j; low_first edge t one (j - 1Z); low_first edge t one j; is_low_def edge t (at one (j - 1Z)); is_low_def edge t (at one j);
        weighed (percent_of j) (percent_of (j + 1Z)) (seen x (j - 1Z)) (seen x j) t end end else () end else ());
  let _ : {u : unit | reason <> 0Z || (i = j && z.up = parts && z.down = whole && 0Z < whole && stair i = percent_of j && stair (i + 1Z) = percent_of (j + 1Z))} = () in
  quotient_is a o reason (100Z * parts) whole f1; figure_is a (o + 2Z) reason (stair i) f2; figure_is a (o + 4Z) reason (stair (i + 1Z)) f3;
  quotient_is a (o + 6Z) (or_else missing (or_else (why y 0Z) falls_)) (parts * seen y 0Z) (100Z * whole) f4

(* {1 Section 11}  The years stand from place 6 + q on, and year [i] has the area in field [i + 1]. *)

let[@def] years_at (l : word list) : t = 6Z + number_at l 4Z
let[@def] fine (latest : t) (e : t) (y : t) : bool = if latest = 1Z then y <= e else y = e
let rec (turn_from @ total) (l : word list) (y : t) (i : t) (n : t) : {u : unit | let r = turn_of l y i n in r = -1Z || (i <= r && r < n)} = turn_of_def l y i n; if i < n then turn_from l y (i + 1Z) n else ()
[@@decreases if i < n then n - i else 0Z]
let rec (not_there @ total) (l : word list) (y : t) (i : t) (ys : {ys : word list | stand l (years_at l + i) ys && not (has y ys) && not (some_odd ys)}) : {u : unit | turn_of l y i (i + words ys) = -1Z} =
  years_at_def l; stand_def l (years_at l + i) ys; words_def ys; amount_up ys; has_def y ys; some_odd_def ys; turn_of_def l y i (i + words ys);
  match ys with [] -> () | w :: r -> amount_up r; number_def w; is_odd_def w; not_there l y (i + 1Z) r

(* What the definition takes is the area of its year, and no other year that is fine is later. *)
let rec (taken_is @ total) (l : word list) (x : {x : view | not (x.f < 0Z)}) (latest : t) (e : t) (i : {i : t | 0Z <= i})
    (ys : {ys : word list | stand l (years_at l + i) ys && not (twice ys) && not (some_odd ys)}) (areas : {r : cell list | is_row x (i + 1Z) r && places r = words ys}) :
    {u : unit | match taken latest e (numbers ys) areas with
      | No_year -> true
      | Year (z, v) -> let k = turn_of l z i (i + words ys) in fine latest e z && i <= k && why x (k + 1Z) = 0Z && v = seen x (k + 1Z)} =
  years_at_def l; stand_def l (years_at l + i) ys; words_def ys; amount_up ys; twice_def ys; some_odd_def ys; numbers_def ys; is_row_def x (i + 1Z) areas; places_def areas; taken_def latest e (numbers ys) areas;
  match ys, areas with
  | w :: r, c :: rest ->
    amount_up r; number_def w; is_odd_def w; let y = number w in fine_def latest e y; number_is x (i + 1Z) c; taken_is l x latest e (i + 1Z) r rest;
    turn_of_def l y i (i + words ys); (match w with Some v -> not_there l v (i + 1Z) r | None -> ());
    (match taken latest e (numbers r) rest with No_year -> () | Year (z, _) -> turn_of_def l z i (i + words ys))
  | _ -> ()
let rec (taken_top @ total) (l : word list) (x : {x : view | not (x.f < 0Z)}) (latest : t) (e : t) (i : {i : t | 0Z <= i})
    (ys : {ys : word list | stand l (years_at l + i) ys}) (areas : {r : cell list | is_row x (i + 1Z) r && places r = words ys})
    (y : {y : t | let k = turn_of l y i (i + words ys) in fine latest e y && 0Z <= k && why x (k + 1Z) = 0Z}) :
    {u : unit | match taken latest e (numbers ys) areas with No_year -> false | Year (z, _) -> y <= z} =
  years_at_def l; stand_def l (years_at l + i) ys; words_def ys; amount_up ys; numbers_def ys; is_row_def x (i + 1Z) areas; places_def areas; taken_def latest e (numbers ys) areas; turn_of_def l y i (i + words ys);
  match ys, areas with
  | w :: r, c :: rest ->
    amount_up r; fine_def latest e (number w); number_is x (i + 1Z) c; if number w = y then () else taken_top l x latest e (i + 1Z) r rest y
  | _ -> ()

(* Going back year by year finds the year [z], when no later one has an area. *)
let rec (back_to @ total) (l : word list) (x : view) (y : t) (low : t) (z : {z : t | z <= y && low <= z && has_area l x z})
    (top : (u : {u : t | z < u && u <= y}) -> {v : unit | not (has_area l x u)}) : {u : unit | year_back l x y low = z} =
  year_back_def l x y low; if y = z then () else begin top y; back_to l x (y - 1Z) low z (fun u -> top u) end
[@@decreases if low <= y then y - low + 1Z else 0Z]
let rec (back_none @ total) (l : word list) (x : view) (y : t) (low : t) (top : (u : {u : t | low <= u && u <= y}) -> {v : unit | not (has_area l x u)}) : {u : unit | year_back l x y low = 0Z} =
  year_back_def l x y low; if y < low then () else begin top y; back_none l x (y - 1Z) low (fun u -> top u) end
[@@decreases if low <= y then y - low + 1Z else 0Z]

(* A year that is found is one of the list, so it is not before 2000. *)
let rec (year_low @ total) (l : word list) (y : t) (i : t) (ys : {ys : word list | stand l (years_at l + i) ys && all_from_to 2000Z 2100Z (numbers ys)}) : {u : unit | turn_of l y i (i + words ys) = -1Z || 2000Z <= y} =
  years_at_def l; stand_def l (years_at l + i) ys; words_def ys; amount_up ys; numbers_def ys; all_from_to_def 2000Z 2100Z (numbers ys); turn_of_def l y i (i + words ys);
  match ys with [] -> () | w :: r -> amount_up r; from_to_def 2000Z (number w) 2100Z; year_low l y (i + 1Z) r

let (ever_told @ total) (l : word list) (x : {x : view | x.f = 1Z + number_at l 5Z && 0Z <= number_at l 5Z}) (one : {r : cell list | is_row x 0Z r && places r = x.f})
    (ys : {ys : word list | stand l (6Z + number_at l 4Z) ys && words ys = number_at l 5Z && not (twice ys) && not (some_odd ys) && all_from_to 2000Z 2100Z (numbers ys) && 2000Z <= number_at l 2Z}) (a : t list)
    (o : {o : t | outs a o (ever_cropped (number_at l 1Z) (number_at l 2Z) (numbers ys) one)}) : {u : unit | ever_says l x a o} =
  let latest = number_at l 1Z in let e = number_at l 2Z in let n = number_at l 5Z in ever_cropped_def latest e (numbers ys) one; ever_says_def l x a o; cell_at x one 0Z; years_at_def l;
  let areas = years_of one in years_of_def one; is_row_def x 0Z one; places_def one; let s = at one 0Z in let low = if latest = 1Z then 2000Z else e in
  taken_is l x latest e 0Z ys areas;
  match taken latest e (numbers ys) areas with
  | Year (z, v) ->
    let k = turn_of l z 0Z n in fine_def latest e z; has_area_def l x z; year_low l z 0Z ys;
    let top (u : {u : t | z < u && u <= e}) : {v : unit | not (has_area l x u)} = has_area_def l x u; fine_def latest e u; turn_from l u 0Z n; if has_area l x u then taken_top l x latest e 0Z ys areas u else () in
    back_to l x e low z top;
    put_told a o (known v) [ z ]; known_def v; outs_def a (o + 2Z) [ z ]; figure_is a o 0Z (seen x (k + 1Z)) (known v)
  | No_year ->
    let top (u : {u : t | low <= u && u <= e}) : {v : unit | not (has_area l x u)} = has_area_def l x u; fine_def latest e u; if has_area l x u then taken_top l x latest e 0Z ys areas u else () in
    back_none l x e low top;
    let r = 10_000Z * num s in let f = figure [ s ] r in let mark = [ (if s.why = 0Z then 0Z else m ()) ] in
    put_told a o f mark; outs_def a (o + 2Z) mark; figure_def [ s ] r; first_missing_def [ s ]; first_missing_def []; none_def s.why; known_def r; figure_is a o (why x 0Z) (10_000Z * seen x 0Z) f

(* Steps 2 to 7 of spec.ml are those of plain_years.ml. *)
open Spec
open Questions
open Plain
open Plain_years
open Agree_z

type ready = {p : pixel | fault p = 0 && has_length p.index p.years && has_length p.tree p.n_tree && has_length p.green p.n_green}

let (ranges @ total) (p : ready) :
    {u : unit | 1 <= p.years && p.years <= 60 && p.n_tree = p.years && p.n_green = p.years + 1 && 0 <= p.way && p.way <= 3 && edge_good p.way p.edge && (p.spread = 0 || p.spread = 1)
      && 1 <= p.start && p.start <= p.stop && p.stop <= p.years && 1 <= p.last && p.last <= p.years && 0 <= p.reach && p.reach <= 10 && (p.fill = 0 || p.fill = 1)
      && (p.latest = 0 || p.latest = 1) && (p.always = 0 || p.always = 1) && 1 <= p.least && p.least <= 60 && index_good p.way p.index && within 0 1 p.tree && within 0 1_000_000 p.green} =
  fault_def p; flag_def p.spread; flag_def p.fill; flag_def p.latest; flag_def p.always

type year_of = {t : int | 1 <= t && t <= 1000}

(* {1 Step 2} *)

let rec (no_tree @ total) (l : int list) (s : int) (a : int) (b : {b : int | b < a}) : {u : unit | not (tree_in l s a b)} =
  tree_in_def l s a b; match l with [] -> () | _ :: later -> no_tree later (s + 1) a b

(* Years before the list begins do not count. *)
let rec (from_there @ total) (l : int list) (n : {n : few | has_length l n}) (s : {s : int | 1 <= s && s <= 1000 - n}) (a : {a : int | a <= s}) (c : {c : int | c <= s}) (b : int) : {u : unit | tree_in l s a b = tree_in l s c b} =
  has_length_def l n; tree_in_def l s a b; tree_in_def l s c b; match l with [] -> () | _ :: later -> from_there later (n - 1) (s + 1) a c b

let rec (split @ total) (l : int list) (n : {n : few | has_length l n}) (s : {s : int | 1 <= s && s <= 1000 - n}) (a : int) (m : {m : int | a <= m + 1 && m <= 1000}) (b : {b : int | m <= b}) :
    {u : unit | tree_in l s a b = (tree_in l s a m || tree_in l s (m + 1) b)} =
  has_length_def l n; tree_in_def l s a b; tree_in_def l s a m; tree_in_def l s (m + 1) b; match l with [] -> () | _ :: later -> split later (n - 1) (s + 1) a m b

let rec (one_year @ total) (l : int list) (n : {n : few | has_length l n}) (s : {s : int | 1 <= s && s <= 1000 - n}) (m : year_of) : {u : unit | tree_in l s m m = (s <= m && value l (m - s + 1) = 1)} =
  has_length_def l n; tree_in_def l s m m; value_def l (m - s + 1); match l with [] -> () | _ :: later -> one_year later (n - 1) (s + 1) m

type window = {d : int | 0 <= d && d <= 10}

let rec (before_is @ total) (l : int list) (n : {n : few | has_length l n}) (t : {t : int | 1 <= t && t <= 100}) (d : window) : {u : unit | before l t d = tree_in l 1 (t - d) (t - 1)} =
  before_def l t d;
  if d = 0 then no_tree l 1 (t - d) (t - 1)
  else begin
    before_is l n t (d - 1);
    if 1 <= t - d then begin split l n 1 (t - d) (t - d) (t - 1); one_year l n 1 (t - d) end else from_there l n 1 (t - d) (t - d + 1) (t - 1)
  end
[@@decreases let d : int = d in d]

let rec (after_is @ total) (l : int list) (n : {n : few | has_length l n}) (last : {e : int | e <= 100}) (t : {t : int | 1 <= t && t <= last}) (d : window) :
    {u : unit | after l last t d = tree_in l 1 (t + 1) (if t + d < last then t + d else last)} =
  after_def l last t d;
  if d = 0 then no_tree l 1 (t + 1) t
  else begin
    after_is l n last t (d - 1);
    if t + d <= last then begin split l n 1 (t + 1) (t + d - 1) (t + d); one_year l n 1 (t + d) end else ()
  end
[@@decreases let d : int = d in d]

let (forest_is @ total) (p : ready) (t : {t : int | 1 <= t && t <= p.last}) : {u : unit | forest p t = wood p t} =
  ranges p; forest_def p t; wood_def p t; same_value p.tree t; before_is p.tree p.years t p.reach; after_is p.tree p.years p.last t p.reach;
  let late = if t + p.reach < p.last then t + p.reach else p.last in
  split p.tree p.years 1 (t - p.reach) (t - 1) late; split p.tree p.years 1 t t late; one_year p.tree p.years 1 t

let rec (forests_at @ total) (p : ready) (from : {f : int | 1 <= f && f <= p.last + 1}) (t : {t : int | 1 <= t && t <= 1000}) :
    {u : unit | year (forests p from) t = (if from + t - 1 <= p.last then (if wood p (from + t - 1) then 1 else 0) else gone)} =
  ranges p; forests_def p from; year_def (forests p from) t;
  if from <= p.last then begin if t = 1 then forest_is p from else forests_at p (from + 1) (t - 1) end else ()
[@@decreases let f : int = from in let n : int = p.last in if f <= n then n - f + 1 else 0]

(* {1 Step 3} *)

let[@def] woods (p : pixel) = forests p 1

let (wood_at @ total) (p : ready) (t : {t : int | 1 <= t && t <= 1000}) : {u : unit | (year (woods p) t = 1) = (t <= p.last && wood p t)} =
  woods_def p; gone_is (); ranges p; forests_at p 1 t

(* [back] stops at a year without forest or before the first. *)
let rec (back_is @ total) (p : ready) (e : {e : int | 0 <= e && e <= p.last}) (t : int) :
    {u : unit | let b = back (woods p) e in 1 <= b && b <= e + 1 && (b = 1 || not (wood p (b - 1))) && (t < b || e < t || wood p t)} =
  ranges p; back_def (woods p) e; if 1 <= e then begin wood_at p e; back_is p (e - 1) t end else ()
[@@decreases let e : int = e in e]

let rec (last_is @ total) (p : ready) (e : {e : int | 0 <= e && e <= p.last}) (t : int) :
    {u : unit | let b = last_forest (woods p) e in 0 <= b && b <= e && (b = 0 || wood p b) && (t <= b || e < t || not (wood p t))} =
  ranges p; last_forest_def (woods p) e; if 1 <= e then begin wood_at p e; last_is p (e - 1) t end else ()
[@@decreases let e : int = e in e]

let rec (bare_from @ total) (p : ready) (b : {b : int | b = last_forest (woods p) p.last}) (t : {t : int | b < t && 1 <= t && t <= p.last + 1}) : {u : unit | bare p t} =
  ranges p; bare_def p t; last_is p p.last t; if t <= p.last then bare_from p b (t + 1) else ()
[@@decreases let t : int = t in let n : int = p.last in if t <= n then n - t + 1 else 0]

let rec (not_bare @ total) (p : ready) (t : {t : int | 1 <= t}) (q : {q : int | t <= q && q <= p.last && wood p q}) : {u : unit | not (bare p t)} =
  ranges p; bare_def p t; if t = q then () else not_bare p (t + 1) q
[@@decreases let t : int = t in let q : int = q in q - t]

(* A year in the period, *)
let rec (stays @ total) (p : ready) (e : {e : int | 1 <= e && e <= p.last && (e = p.last || (p.latest = 1 && e = last_forest (woods p) p.last))}) (t : {t : int | back (woods p) e <= t && t <= e + 1}) :
    {u : unit | unbroken p t} =
  ranges p; back_is p e t; unbroken_def p t;
  if t <= e then stays p e (t + 1) else if t <= p.last then begin last_is p p.last t; bare_from p e t end else ()
[@@decreases let t : int = t in let e : int = e in e - t + 1]

(* and a year that is not: a break follows with forest behind it, or a break at the end. *)
let rec (breaks @ total) (p : ready) (q : {q : int | 1 <= q && q <= p.last && not (wood p q)}) (r : {r : int | p.latest = 0 || (q < r && r <= p.last && wood p r)}) (t : {t : int | 1 <= t && t <= q}) :
    {u : unit | not (unbroken p t)} =
  ranges p; unbroken_def p t; if wood p t then breaks p q r (t + 1) else if p.latest = 1 then not_bare p t r else ()
[@@decreases let t : int = t in let q : int = q in q - t]

let (period_is @ total) (p : ready) (t : int) : {u : unit | let r = period p (woods p) in inside r t = held p t && ((r.first = 0 && r.until = 0) || (1 <= r.first && r.first <= r.until && r.until <= p.last))} =
  ranges p;
  let f = woods p in let r = period p f in
  period_def p f; inside_def r t; held_def p t;
  let e = if p.latest = 0 then p.last else last_forest f p.last in
  last_is p p.last t; last_is p p.last e; if 1 <= e then wood_at p e else ();
  if 1 <= e && wood p e then begin
    back_is p e t; back_is p e e;
    if 1 <= t && t <= p.last && wood p t then begin
      if r.first <= t && t <= e then stays p e t
      else if t < r.first then breaks p (r.first - 1) e t
      else ()
    end else ()
  end
  else if 1 <= t && t <= p.last && wood p t && p.latest = 0 then breaks p p.last p.last t
  else ()

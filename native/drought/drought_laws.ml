(* Facts about the definitions in [Drought_spec]. *)
open Drought_spec

let (at_least_mono @ total) (k : int) (a : int) (b : int) (c : int)
    (a' : {x : int | a <= x}) (b' : {x : int | b <= x}) (c' : {x : int | c <= x}) :
    {u : unit | at_least k a b c <= at_least k a' b' c' && 0 <= at_least k a b c && at_least k a' b' c' <= 3} =
  at_least_def k a b c; at_least_def k a' b' c';
  one_if_def (k <= a); one_if_def (k <= b); one_if_def (k <= c);
  one_if_def (k <= a'); one_if_def (k <= b'); one_if_def (k <= c'); ()

(* Worse indicators never give a milder class. *)
let (class_mono @ total) (t : bool) (a : int) (b : int) (c : int)
    (a' : {x : int | a <= x}) (b' : {x : int | b <= x}) (c' : {x : int | c <= x}) :
    {u : unit | class_of t a b c <= class_of t a' b' c'} =
  class_of_def t a b c; class_of_def t a' b' c';
  at_least_mono 1 a b c a' b' c'; at_least_mono 2 a b c a' b' c'; ()

let (class_range @ total) (t : bool) (a : int) (b : int) (c : int) :
    {u : unit | 0 <= class_of t a b c && class_of t a b c <= 3
      && (class_of t a b c = 0) = (t = false)} =
  class_of_def t a b c; ()

(* Greener, moister and more sown land never have a worse level. *)
let (vci_order @ total) (x : {x : int | 0 <= x}) (y : {y : int | x <= y}) :
    {u : unit | vci_level y <= vci_level x} = vci_level_def x; vci_level_def y; ()
let (mai_order @ total) (x : {x : int | 0 <= x}) (y : {y : int | x <= y}) :
    {u : unit | mai_level y <= mai_level x} = mai_level_def x; mai_level_def y; ()

type area = {a : int | 0 <= a && a <= 100_000_000_000_000_000}
let (sown_order @ total) (a : area) (b : {b : area | a <= b}) (usual : area) :
    {u : unit | sown_level b usual <= sown_level a usual} =
  sown_level_def a usual; sown_level_def b usual; ()

(* A missing indicator can only make the class milder than it would be with the value. *)
let (missing_is_milder @ total) (t : bool) (v : int) (m : int) (s : int) (vci : int) (mai : int) :
    {u : unit | class_of t (vci_level (-1)) m s <= class_of t (vci_level vci) m s
      && class_of t v (mai_level (-1)) s <= class_of t v (mai_level mai) s} =
  vci_level_def (-1); vci_level_def vci; mai_level_def (-1); mai_level_def mai;
  class_mono t (vci_level (-1)) m s (vci_level vci) m s;
  class_mono t v (mai_level (-1)) s v (mai_level mai) s

let (window_range @ total) (x : season) (w : int) : {u : unit | 0 <= window x w && window x w <= 3} =
  window_def x w;
  class_range (x.onset <= w && trigger x.rain x.normal x.spi w)
    (vci_level (at x.vci 10_000 w)) (mai_level (at x.mai 100_000 w)) (sown_level x.sown x.usual)

(* No drought before the rains set in, or in a season without an onset. *)
let (none_before_onset @ total) (x : season) (w : {w : int | x.onset < 0 || w < x.onset}) :
    {u : unit | window x w = 0} =
  window_def x w;
  class_range (x.onset <= w && trigger x.rain x.normal x.spi w)
    (vci_level (at x.vci 10_000 w)) (mai_level (at x.mai 100_000 w)) (sown_level x.sown x.usual)

(* A week is labelled at least as badly as every window that holds it. *)
let (window_le_label @ total) (x : season) (n : weeks) (w : weeks)
    (s : {s : int | 0 <= s && s <= n - 4 && s <= w && w <= s + 3}) :
    {u : unit | window x s <= label x n w} =
  label_def x n w;
  let a : {a : int | a = in_season x n (w - 3)} = in_season x n (w - 3) in
  let b : {a : int | a = in_season x n (w - 2)} = in_season x n (w - 2) in
  let c : {a : int | a = in_season x n (w - 1)} = in_season x n (w - 1) in
  let d : {a : int | a = in_season x n w} = in_season x n w in
  larger_def a b; larger_def (larger a b) c; larger_def (larger (larger a b) c) d;
  in_season_def x n (w - 3); in_season_def x n (w - 2); in_season_def x n (w - 1); in_season_def x n w;
  if s = w - 3 then () else if s = w - 2 then () else if s = w - 1 then () else ()

(* And no worse than the worst of them. *)
let (label_is_one @ total) (x : season) (n : weeks) (w : weeks) :
    {u : unit | label x n w = in_season x n (w - 3) || label x n w = in_season x n (w - 2)
      || label x n w = in_season x n (w - 1) || label x n w = in_season x n w} =
  label_def x n w;
  let a : {a : int | a = in_season x n (w - 3)} = in_season x n (w - 3) in
  let b : {a : int | a = in_season x n (w - 2)} = in_season x n (w - 2) in
  let c : {a : int | a = in_season x n (w - 1)} = in_season x n (w - 1) in
  let d : {a : int | a = in_season x n w} = in_season x n w in
  larger_def a b; larger_def (larger a b) c; larger_def (larger (larger a b) c) d; ()

(* One label for each week. *)
let[@def] rec count (l : int list) = match l with [] -> 0 | _ :: rest -> 1 + count rest

let rec (labels_count @ total) (x : season) (n : weeks) (w : {w : weeks | w <= n}) :
    {u : unit | count (labels x n w) = n - w} =
  labels_def x n w; count_def (labels x n w);
  if w < n then labels_count x n (w + 1) else ()
[@@decreases let w : int = w in let n : int = n in if w < n then n - w else 0]

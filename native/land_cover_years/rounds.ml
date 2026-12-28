(* Step 2 repeated until it changes nothing, and why that ends. *)
open Years_spec

(* The places where a year has another kind than the year before. *)
let[@def] changes (s : six) =
  (if s.k1 <> s.k2 then 1 else 0) + (if s.k2 <> s.k3 then 1 else 0) + (if s.k3 <> s.k4 then 1 else 0)
  + (if s.k4 <> s.k5 then 1 else 0) + (if s.k5 <> s.k6 then 1 else 0)

(* What a table can allow, in one place. *)
let (may_means @ total) (t : int iarray) (a : int) (b : int) :
    {u : unit | not (may t a b) || (a <> b && a <> 0 && b <> 0)} =
  may_def t a b; rank_def a; rank_def b

let (fewer @ total) (r : rule) (s : six) :
    {u : unit | round r s === s || changes (round r s) < changes s} =
  round_def r s; with_pair_def r s; with_long_run_def s 2 5; with_long_run_def s 2 4; with_long_run_def s 3 5;
  each_single_def r.table s; changes_def s; changes_def (round r s);
  let two (s : six) : {u : unit | if_two r s === s || changes (if_two r s) < changes s} =
    if_two_def r s; changes_def s; changes_def (if_two r s);
    let m (t : {t : int | 2 <= t && t <= 4}) : {u : unit | not (only_two r.table s t) || changes (majority r s t) < changes s} =
      let a = at s (t - 1) in let b = at s t in
      may_means r.table a b; may_means r.table b a; majority_def r s t; every_other_def s a b; every_other_def s b a; changes_def (majority r s t); changes_def s in
    m 2; m 3; m 4 in
  two s;
  let a = fill s 5 5 (at s 4) in let b = fill s 2 2 (at s 1) in
  two a; two b; changes_def a; changes_def b

let[@def transparent] equal (s : six) (u : six) =
  s.k1 = u.k1 && s.k2 = u.k2 && s.k3 = u.k3 && s.k4 = u.k4 && s.k5 = u.k5 && s.k6 = u.k6

let[@def] rec rounds (r : rule) (s : six) =
  let next = round r s in
  ghost_ (fewer r s; changes_def s; changes_def next);
  if equal next s then s else rounds r next
[@@decreases changes s]

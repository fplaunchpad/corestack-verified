(* The two wordings of step 2 are the same. *)
open Years_spec

let (same_table @ total) (table : int iarray) (a : int) (b : int) : {u : unit | may table a b = Plain.turns table b a} =
  may_def table a b; Plain.turns_def table b a; rank_def a; rank_def b; Plain.line_def a; Plain.column_def b;
  Values.item_def table (7 * rank a + rank b)

let (once @ total) (r : {r : rule | r.later = 0 || r.later = 1}) (s : six) : {u : unit | Plain.told r.table r.later r.same s === round r s} =
  let t = r.table in let { k1 = a; k2 = b; k3 = c; k4 = d; k5 = e; k6 = f } = s in
  let ok (a : int) (b : int) : {u : unit | may t a b = Plain.turns t b a && (not (may t a b) || a <> b)} = same_table t a b; Rounds.may_means t a b in
  ok a b; ok b a; ok b c; ok c b; ok c d; ok d c; ok d e; ok e d; ok a c; ok b d; ok c e;
  Plain.told_def t r.later r.same s; round_def r s; with_pair_def r s;
  with_long_run_def s 2 5; with_long_run_def s 2 4; with_long_run_def s 3 5; each_single_def t s;
  let two (s : six) : {u : unit | if_two r s === (
      if only_two t s 2 then majority r s 2 else if only_two t s 3 then majority r s 3 else if only_two t s 4 then majority r s 4 else s)} = if_two_def r s in
  let win (s : six) (i : {i : int | i = 2 || i = 3 || i = 4}) (p : int) (q : int) :
      {u : unit | let x = at s (i - 1) in let y = at s i in
        not (only_two t s i && at s (i + 1) = x && at s (i + 2) = y
          && p = (if i = 2 then s.k5 else s.k1) && q = (if i = 4 then s.k2 else s.k6))
        || majority r s i === (if Plain.x_wins r.later x y p q then every_other s y x else every_other s x y)} =
    let x = at s (i - 1) in let y = at s i in Rounds.may_means t x y;
    majority_def r s i; count_def s x; count_def s y; () in
  let s5 = fill s 5 5 d in let s2 = fill s 2 2 a in
  two s; two s5; two s2;
  win s 2 e f; win s 3 a f; win s 4 a b; win s5 2 d f; win s2 4 a a;
  every_other_def s a b; every_other_def s b a; every_other_def s b c; every_other_def s c b; every_other_def s c d; every_other_def s d c;
  every_other_def s5 a b; every_other_def s5 b a; every_other_def s2 c d; every_other_def s2 d c

(* [i] rounds, one after another. *)
let[@def] rec repeat (r : rule) (s : six) (i : int) = if i <= 0 then s else repeat r (round r s) (i - 1)
[@@decreases let i : int = i in if 0 < i then i else 0]

let rec (stays @ total) (r : rule) (s : {s : six | round r s === s}) (i : int) : {u : unit | repeat r s i === s} =
  repeat_def r s i; if i <= 0 then () else stays r s (i - 1)
[@@decreases let i : int = i in if 0 < i then i else 0]

(* As many rounds as there are changes are enough. *)
let rec (enough @ total) (r : rule) (s : six) (i : {i : int | Rounds.changes s <= i}) : {u : unit | Rounds.rounds r s === repeat r s i} =
  let next = round r s in
  Rounds.rounds_def r s; Rounds.fewer r s; Rounds.changes_def s; Rounds.changes_def next; repeat_def r s i;
  if Rounds.equal next s then stays r s i else enough r next (i - 1)
[@@decreases Rounds.changes s]

let (step_2 @ total) (r : {r : rule | (r.later = 0 || r.later = 1) && (r.again = 0 || r.again = 1)}) (s : six) :
    {u : unit | Plain.told_all r s === (if r.again = 1 then Rounds.rounds r s else round r s)} =
  Plain.told_all_def r s; once r s;
  if r.again = 1 then begin
    let s1 = round r s in let s2 = round r s1 in let s3 = round r s2 in let s4 = round r s3 in let s5 = round r s4 in
    once r s1; once r s2; once r s3; once r s4; Rounds.changes_def s; enough r s 5;
    repeat_def r s 5; repeat_def r s1 4; repeat_def r s2 3; repeat_def r s3 2; repeat_def r s4 1; repeat_def r s5 0
  end else ()

(* {1 Lists, classes} *)

let rec (nth_is @ total) (l : int list) (t : {t : int | 1 <= t}) : {u : unit | Plain.nth l (t - 1) = year l t} =
  Plain.nth_def l (t - 1); year_def l t; match l with [] -> () | _ :: later -> if t = 1 then () else nth_is later (t - 1)

let rec (length_is @ total) (l : {l : int list | size l <= 40}) : {u : unit | Plain.has_length l (size l)} =
  size_def l; Plain.has_length_def l (size l); Lists.size_range l; match l with [] -> () | _ :: later -> Lists.size_range later; length_is later

let (group_is @ total) (c : {c : int | is_class c}) : {u : unit | Plain.group c = kind c} =
  Plain.group_def c; kind_def c; is_class_def c; is_water_def c; is_crop_def c

let rec (has_size @ total) (l : int list) (n : {n : int | n <= 40 && Plain.has_length l n}) : {u : unit | size l = n && 0 <= n} =
  size_def l; Plain.has_length_def l n; match l with [] -> () | _ :: later -> has_size later (n - 1)

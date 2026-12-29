(* Section 15: what rows_spec.ml works out of a list of entries is what rows_plain.ml says of places, and the answer is right and the only one. *)
open Bigint
open Word_spec
open Cell_spec
open Rows_spec
open Plain
open Rows_plain
open Place_laws

(* {1 Entries}  The entries [e] are those of the row [r] from entry [j] on. *)

let[@def] is_entry (l : word list) (r : row) (j : t) (e : pair) : bool @ ghost = ghost_ (is_at l (x_at r j) e.x && (if r.y < 0Z then e.y === known 1Z else is_at l (y_at r j) e.y))
let[@def] rec stands (l : word list) (r : row) (j : t) (e : pair list) : bool @ ghost = ghost_ (match e with [] -> r.n < j | h :: more -> j <= r.n && is_entry l r j h && stands l r (j + 1Z) more)
let (entry_is @ total) (l : word list) (r : row) (j : t) (e : {e : pair | is_entry l r j e}) :
    {u : unit | gap_of e = lacks l r j && (gap_of e <> 0Z || (num e.x = worth l r j && num e.y = weight l r j))} =
  is_entry_def l r j e; gap_of_def e; lacks_def l r j; worth_def l r j; weight_def l r j; num_is l (x_at r j) e.x; known_def 1Z; num_def e.y; or_else_def (why l (x_at r j)) (if r.y < 0Z then 0Z else why l (y_at r j)); if r.y < 0Z then () else num_is l (y_at r j) e.y

let rec (sums_are @ total) (l : word list) (r : row) (j : t) (e : {e : pair list | stands l r j e}) :
    {u : unit | used_pairs e = used_from l r j && first_gap_of e = lack_from l r j && product_sum e = products l r j && x_sum e = worths l r j && y_sum e = weights l r j && 0Z <= used_pairs e
      && (first_gap_of e <> 0Z || used_pairs e = (if r.n < j then 0Z else r.n - j + 1Z))} =
  stands_def l r j e; used_pairs_def e; first_gap_of_def e; product_sum_def e; x_sum_def e; y_sum_def e; used_from_def l r j; lack_from_def l r j; products_def l r j; worths_def l r j; weights_def l r j;
  one_if_def true; one_if_def false; match e with [] -> () | h :: more -> entry_is l r j h; sums_are l r (j + 1Z) more; or_else_def (lacks l r j) (lack_from l r (j + 1Z))
let (why_is @ total) (l : word list) (r : row) (gaps : t) (e : {e : pair list | stands l r 1Z e}) :
    {u : unit | why_pairs gaps e = row_why l r gaps && (why_pairs gaps e <> 0Z || 1Z <= used_pairs e)} = sums_are l r 1Z e; stands_def l r 1Z e; why_pairs_def gaps e; row_why_def l r gaps

(* {1 The mean of x / y} *)

let (split_off @ total) (k : t) (a : {a : t | 0Z < a}) (d : t) : {u : unit | (k * (a * d)) / a = k * d} = let _ : {u : unit | k * (a * d) = a * (k * d)} = () in let _ : {u : unit | (a * (k * d)) / a = k * d} = () in ()
let (gather @ total) (k : t) (a : t) (b : t) (d : t) (u : t) : {w : unit | (k * a) * u + b * (k * d) = k * (b * d + a * u) && (k * a) * d = k * (a * d)} = ()
let rec (quotients_are @ total) (l : word list) (r : row) (k : t) (j : t) (e : {e : pair list | stands l r j e}) :
    {u : unit | let q = quotients e in q.m = quotient_count l r j && 0Z <= q.m && q.below = shared l r j && 1Z <= q.below && quotient_total l r (k * q.below) j = k * q.above} =
  stands_def l r j e; quotients_def e; quotient_count_def l r j; shared_def l r j; quotient_total_def l r (k * (quotients e).below) j; has_quotient_def l r j;
  match e with
  | [] -> ()
  | h :: more ->
    entry_is l r j h;
    if has_quotient l r j then begin
      let y = weight l r j in let q = quotients more in quotients_are l r (k * y) (j + 1Z) more; split_off k y q.below; gather k y (worth l r j) q.below q.above end
    else quotients_are l r k (j + 1Z) more

(* {1 Values and levels}  [v] are the numbers of the used entries from entry [j] on. *)

let[@def] rec are_seen (l : word list) (r : row) (turn : t) (j : t) (v : t list) : bool @ ghost = ghost_ (
  if r.n < j then v === [] else if lacks l r j = 0Z then (match v with [] -> false | w :: more -> w = seen l r turn j && are_seen l r turn (j + 1Z) more) else are_seen l r turn (j + 1Z) v)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let rec (values_are @ total) (l : word list) (r : row) (j : t) (e : {e : pair list | stands l r j e}) : {u : unit | are_seen l r 1Z j (values e)} =
  stands_def l r j e; values_def e; are_seen_def l r 1Z j (values e); seen_def l r 1Z j; match e with [] -> () | h :: more -> entry_is l r j h; values_are l r (j + 1Z) more
let rec (levels_are @ total) (l : word list) (r : row) (j : {j : t | 1Z <= j}) (e : {e : pair list | stands l r j e && first_gap_of e = 0Z}) : {u : unit | are_seen l r 2Z j (running (level l r (j - 1Z)) (values e))} =
  let v = values e in let before = level l r (j - 1Z) in stands_def l r j e; values_def e; first_gap_of_def e; running_def before v; are_seen_def l r 2Z j (running before v); seen_def l r 2Z j; level_def l r j;
  match e with [] -> () | h :: more -> entry_is l r j h; levels_are l r (j + 1Z) more

let rec (length_is @ total) (l : word list) (r : row) (turn : t) (j : t) (v : {v : t list | are_seen l r turn j v}) : {u : unit | length v = used_from l r j && 0Z <= length v} =
  are_seen_def l r turn j v; length_def v; used_from_def l r j; if r.n < j then () else if lacks l r j = 0Z then (match v with [] -> () | _ :: more -> length_is l r turn (j + 1Z) more) else length_is l r turn (j + 1Z) v
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let rec (same_is @ total) (l : word list) (r : row) (turn : t) (x : t) (j : t) (v : {v : t list | are_seen l r turn j v}) : {u : unit | same_as x v = sharing l r turn x j && 0Z <= same_as x v} =
  are_seen_def l r turn j v; same_as_def x v; sharing_def l r turn x j; flag_def true; flag_def false; one_if_def true; one_if_def false;
  if r.n < j then () else if lacks l r j = 0Z then (match v with [] -> () | _ :: more -> same_is l r turn x (j + 1Z) more) else same_is l r turn x (j + 1Z) v
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let rec (lead_is @ total) (l : word list) (r : row) (turn : t) (x : t) (j : t) (v : {v : t list | are_seen l r turn j v}) : {u : unit | lead x v = higher l r turn x j - lower l r turn x j} =
  are_seen_def l r turn j v; lead_def x v; higher_def l r turn x j; lower_def l r turn x j; flag_def true; flag_def false;
  if r.n < j then () else if lacks l r j = 0Z then (match v with [] -> () | _ :: more -> lead_is l r turn x (j + 1Z) more) else lead_is l r turn x (j + 1Z) v
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let rec (leads_are @ total) (l : word list) (r : row) (turn : t) (j : t) (v : {v : t list | are_seen l r turn j v}) : {u : unit | leads v = rises l r turn j - falls l r turn j} =
  are_seen_def l r turn j v; leads_def v; rises_def l r turn j; falls_def l r turn j;
  if r.n < j then () else if lacks l r j = 0Z then (match v with [] -> () | w :: more -> lead_is l r turn w (j + 1Z) more; leads_are l r turn (j + 1Z) more) else leads_are l r turn (j + 1Z) v
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let rec (ties_are @ total) (l : word list) (r : row) (turn : t) (all : {all : t list | are_seen l r turn 1Z all}) (j : t) (v : {v : t list | are_seen l r turn j v}) : {u : unit | ties all v = tied l r turn j} =
  are_seen_def l r turn j v; ties_def all v; tied_def l r turn j;
  if r.n < j then () else if lacks l r j = 0Z then (match v with [] -> () | w :: more -> same_is l r turn w 1Z all; tie_def (same_as w all); ties_are l r turn all (j + 1Z) more) else ties_are l r turn all (j + 1Z) v
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let (clear_is @ total) (d : t) (v : t) (crit : t) : {u : unit | (18Z * (d - 1Z) * (d - 1Z) * 100_000_000Z <= crit * v) === not (is_clear d v crit)} =
  is_clear_def d v crit; let _ : {u : unit | 18Z * (d - 1Z) * (d - 1Z) * 100_000_000Z = 1_800_000_000Z * ((d - 1Z) * (d - 1Z))} = () in ()
let (trend_is @ total) (l : word list) (r : row) (turn : t) (crit : t) (v : {v : t list | are_seen l r turn 1Z v}) : {u : unit | trend_sign crit v = trend l r turn crit && length v = used_from l r 1Z} =
  trend_sign_def crit v; trend_def l r turn crit; length_is l r turn 1Z v; leads_are l r turn 1Z v; ties_are l r turn v 1Z v; let k = length v in spread_def k;
  let s = leads v in let size = if s < 0Z then 0Z - s else s in clear_is size (spread k - ties v v) crit
let rec (running_long @ total) (b : t) (v : t list) : {u : unit | length (running b v) = length v} = running_def b v; length_def v; length_def (running b v); match v with [] -> () | w :: more -> running_long (b + w) more

(* {1 The most frequent value} *)

let[@def] is_behind (l : word list) (r : row) (v : t) (w : t) : bool = let mine = sharing l r 1Z v 1Z in let other = sharing l r 1Z w 1Z in other < mine || (other = mine && v <= w)
let rec (still_before @ total) (l : word list) (r : row) (u_ : t) (v : {v : t | is_behind l r v u_}) (j : {j : t | none_before l r u_ j}) : {u : unit | none_before l r v j} =
  none_before_def l r u_ j; none_before_def l r v j; is_behind_def l r v u_; if r.n < j then () else still_before l r u_ v (j + 1Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let rec (nothing_seen @ total) (l : word list) (r : row) (v : t) (j : {j : t | are_seen l r 1Z j []}) : {u : unit | none_before l r v j} =
  are_seen_def l r 1Z j []; none_before_def l r v j; if r.n < j then () else nothing_seen l r v (j + 1Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let rec (alike_up @ total) (l : word list) (r : row) (v : t) (j : t) : {u : unit | 0Z <= sharing l r 1Z v j} = sharing_def l r 1Z v j; flag_def true; flag_def false; if r.n < j then () else alike_up l r v (j + 1Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let rec (counted_here @ total) (l : word list) (r : row) (i : t) (j : {j : t | i <= j && j <= r.n && lacks l r j = 0Z}) : {u : unit | 1Z <= sharing l r 1Z (worth l r j) i} =
  let v = worth l r j in sharing_def l r 1Z v i; flag_def true; flag_def false; seen_def l r 1Z j; alike_up l r v (i + 1Z); if i = j then () else counted_here l r (i + 1Z) j
[@@decreases if j < i then 0Z else j - i]
let rec (leader_is @ total) (l : word list) (r : row) (all : {all : t list | are_seen l r 1Z 1Z all}) (j : {j : t | 1Z <= j}) (v : {v : t list | are_seen l r 1Z j v}) :
    {u : unit | let b = leader all v in match v with [] -> b.many = 0Z | _ :: _ -> b.many = sharing l r 1Z b.value 1Z && 1Z <= b.many && none_before l r b.value j} =
  are_seen_def l r 1Z j v; leader_def all v; let b = leader all v in none_before_def l r b.value j;
  if r.n < j then () else if lacks l r j = 0Z then
    (match v with [] -> () | w :: more ->
      seen_def l r 1Z j; same_is l r 1Z w 1Z all; counted_here l r 1Z j; leader_is l r all (j + 1Z) more; let c = leader all more in is_behind_def l r w c.value; is_behind_def l r c.value w;
      match more with [] -> nothing_seen l r w (j + 1Z) | _ :: _ -> if b.value = c.value then () else still_before l r c.value w (j + 1Z))
  else (match v with [] -> leader_def all [] | _ :: _ -> leader_is l r all (j + 1Z) v)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
(* Of two values that have no other in front, each is behind the other, so they are one. *)
let rec (met_before @ total) (l : word list) (r : row) (v : t) (w : t) (j : {j : t | none_before l r v j && 1Z <= sharing l r 1Z w j}) : {u : unit | is_behind l r v w} =
  none_before_def l r v j; sharing_def l r 1Z w j; seen_def l r 1Z j; flag_def true; flag_def false; is_behind_def l r v w; if r.n < j then () else if lacks l r j = 0Z && worth l r j = w then () else met_before l r v w (j + 1Z)
[@@decreases if r.n < j then 0Z else r.n - j + 1Z]
let (one_frequent @ total) (l : word list) (r : row) (v : {v : t | is_frequent l r v}) (w : {w : t | is_frequent l r w}) : {u : unit | v = w} =
  is_frequent_def l r v; is_frequent_def l r w; met_before l r v w 1Z; met_before l r w v 1Z; is_behind_def l r v w; is_behind_def l r w v

(* {1 The figure of a row} *)

let (answered_is @ total) (why : t) (b : bool) (top : t) (under : t) : {u : unit | let f = answered why b top under in f.top = top && f.under = under && f.lack = or_else why (no_answer_if (not b)) && (f.lack <> 0Z || (why = 0Z && b))} =
  answered_def why b top under; no_answer_if_def (not b); or_else_def why (no_answer_if (not b))
(* What each figure says of the places, when the entries are those of the row [r]. *)
let (total_is @ total) (l : word list) (r : row) (gaps : t) (e : {e : pair list | stands l r 1Z e}) : {u : unit | let f = total_of gaps e in f.lack = row_why l r gaps && f.top = products l r 1Z && f.under = 1Z} =
  why_is l r gaps e; sums_are l r 1Z e; total_of_def gaps e; answered_is (why_pairs gaps e) true (product_sum e) 1Z; no_answer_if_def (not true); or_else_def (why_pairs gaps e) 0Z
let (mean_is @ total) (l : word list) (r : row) (gaps : t) (e : {e : pair list | stands l r 1Z e}) :
    {u : unit | let f = mean_of gaps e in f.lack = or_else (row_why l r gaps) (no_answer_if (weights l r 1Z <= 0Z)) && f.top = products l r 1Z && f.under = weights l r 1Z && (f.lack <> 0Z || 0Z < f.under)} =
  why_is l r gaps e; sums_are l r 1Z e; mean_of_def gaps e; answered_is (why_pairs gaps e) (0Z < y_sum e) (product_sum e) (y_sum e)
let (ratio_is @ total) (l : word list) (r : row) (gaps : t) (e : {e : pair list | stands l r 1Z e}) :
    {u : unit | let f = ratio_of gaps e in f.lack = or_else (row_why l r gaps) (no_answer_if (weights l r 1Z <= 0Z)) && f.top = worths l r 1Z && f.under = weights l r 1Z && (f.lack <> 0Z || 0Z < f.under)} =
  why_is l r gaps e; sums_are l r 1Z e; ratio_of_def gaps e; answered_is (why_pairs gaps e) (0Z < y_sum e) (x_sum e) (y_sum e)
let (ratios_is @ total) (l : word list) (r : row) (gaps : t) (e : {e : pair list | stands l r 1Z e}) :
    {u : unit | let f = ratios_of gaps e in f.lack = or_else (row_why l r gaps) (no_answer_if (quotient_count l r 1Z = 0Z)) && f.top = quotient_total l r (shared l r 1Z) 1Z && f.under = quotient_count l r 1Z * shared l r 1Z
      && (f.lack <> 0Z || 0Z < f.under)} =
  why_is l r gaps e; quotients_are l r 1Z 1Z e; ratios_of_def gaps e; let q = quotients e in answered_is (why_pairs gaps e) (0Z < q.m) q.above (q.m * q.below)
let (frequent_is @ total) (l : word list) (r : row) (gaps : t) (e : {e : pair list | stands l r 1Z e}) :
    {u : unit | let f = frequent_of gaps e in f.lack = row_why l r gaps && f.under = 1Z && (f.lack <> 0Z || is_frequent l r f.top)} =
  why_is l r gaps e; frequent_of_def gaps e; let v = values e in values_are l r 1Z e; leader_is l r v 1Z v; length_is l r 1Z 1Z v; length_def v; sums_are l r 1Z e; answered_is (why_pairs gaps e) true (leader v v).value 1Z;
  no_answer_if_def (not true); or_else_def (why_pairs gaps e) 0Z; is_frequent_def l r (leader v v).value
let (turns_is @ total) (l : word list) (r : row) (turn : t) (gaps : t) (crit : t) (e : {e : pair list | stands l r 1Z e}) :
    {u : unit | let f = trend_of turn gaps crit e in f.lack = trend_why l r turn gaps && f.under = 1Z && (f.lack <> 0Z || f.top = trend l r (if turn = 2Z then 2Z else 1Z) crit)} =
  why_is l r gaps e; why_is l r 0Z e; trend_of_def turn gaps crit e; let v = values e in values_are l r 1Z e; trend_is l r 1Z crit v; trend_why_def l r turn gaps; sums_are l r 1Z e; level_def l r 0Z; why_pairs_def 0Z e;
  if turn = 2Z then begin
    answered_is (why_pairs 0Z e) (5Z <= length v) (trend_sign crit (running 0Z v)) 1Z;
    if first_gap_of e = 0Z then begin levels_are l r 1Z e; trend_is l r 2Z crit (running 0Z v); running_long 0Z v end else () end
  else answered_is (why_pairs gaps e) (5Z <= length v) (trend_sign crit v) 1Z
let (row_is @ total) (l : word list) (r : row) (how : {how : t | 1Z <= how && how <= 7Z}) (gaps : t) (crit : t) (e : {e : pair list | stands l r 1Z e}) :
    {u : unit | let f = row_figure how gaps crit e in f.lack = row_reason l r how gaps && f.under = row_under l r how && (f.lack <> 0Z || (0Z < f.under && (if how = 5Z then is_frequent l r f.top else f.top = row_top l r how crit)))} =
  row_figure_def how gaps crit e; row_reason_def l r how gaps; row_under_def l r how; row_top_def l r how crit; no_answer_if_def false; or_else_def (row_why l r gaps) 0Z;
  if how = 1Z then total_is l r gaps e else if how = 2Z then mean_is l r gaps e else if how = 3Z then ratio_is l r gaps e else if how = 4Z then ratios_is l r gaps e else if how = 5Z then frequent_is l r gaps e else turns_is l r (how - 5Z) gaps crit e

(* {1 The answer} *)

let (rounded_told @ total) (a : t option list) (o : t) (scale : t) (f : {f : exact | (f.lack <> 0Z || 0Z < f.under) && (let c = rounded scale f in out a o === c.v && out a (o + 1Z) === Some c.why)}) :
    {u : unit | is_quotient a o f.lack (f.top * scale) f.under} = rounded_def scale f; quotient_told a o f.lack (f.top * scale) f.under
let (exact_told @ total) (a : t option list) (o : {o : t | 0Z <= o}) (f : exact) (more : {r : t option list | tail a o === put_exact f r}) : {u : unit | is_fraction a o f.lack f.top f.under && tail a (o + 3Z) === more} =
  put_exact_def f more; is_fraction_def a o f.lack f.top f.under; tail_step a o; tail_step a (o + 1Z); tail_step a (o + 2Z); gives_def a (o + 2Z) f.lack; gives_def a o f.top; gives_def a (o + 1Z) f.under; is_none_def a o; is_none_def a (o + 1Z)

let rec (single_are @ total) (l : word list) (r : {r : row | r.x_step = 2Z && r.y < 0Z}) (j : t) (c : {c : cell list | stand l (x_at r j) c && count c = r.n - j + 1Z}) : {u : unit | stands l r j (single c)} =
  single_def c; stands_def l r j (single c); stand_def l (x_at r j) c; count_def c; count_up c; x_at_def r j; x_at_def r (j + 1Z);
  match c with [] -> () | x :: more -> count_up more; is_entry_def l r j { x; y = known 1Z }; single_are l r (j + 1Z) more
let rec (by_two_are @ total) (l : word list) (r : {r : row | r.x_step = 4Z && r.y_step = 4Z && 0Z <= r.y && r.y = r.x + 2Z}) (j : t) (c : {c : cell list | stand l (x_at r j) c && count c = 2Z * (r.n - j + 1Z)}) : {u : unit | stands l r j (by_two c)} =
  by_two_def c; stands_def l r j (by_two c); let p = x_at r j in stand_def l p c; count_def c; count_up c; x_at_def r j; x_at_def r (j + 1Z); y_at_def r j;
  match c with [] -> () | x :: more -> count_def more; count_up more; stand_def l (p + 2Z) more; (match more with [] -> () | y :: more -> count_up more; is_entry_def l r j { x; y }; by_two_are l r (j + 1Z) more)

type asked = { l : word list; c : t; n : t }
let[@def] is_asked (q : asked) : bool @ ghost = ghost_ (
  let l = q.l in q.c = number_at l 1Z && (q.c = 1Z || q.c = 2Z) && q.n = number_at l 7Z && 0Z <= q.n && 1Z <= number_at l 2Z && number_at l 2Z <= 7Z)
let[@def transparent] row_start (q : asked) (i : t) : t = 8Z + 2Z * (q.c * q.n) * (i - 1Z)
let (row_told @ total) (q : {q : asked | is_asked q}) (i : {i : t | 1Z <= i}) (c : {c : cell list | stand q.l (row_start q i) c && count c = q.c * q.n}) (a : t option list) (o : {o : t | o = 6Z * i - 5Z})
    (more : {r : t option list | let l = q.l in let e = entries q.c c in let f = row_figure (number_at l 2Z) (number_at l 3Z) (number_at l 5Z) e in tail a o === put (rounded (number_at l 4Z) f) (put_exact f (Some (used_pairs e) :: r))}) :
    {u : unit | row_says q.l a (Rows_plain.line_row q.l i) o && tail a (o + 6Z) === more && o + 6Z <= size a} =
  is_asked_def q; let l = q.l in let r = Rows_plain.line_row l i in line_row_def l i; entry_step_def l; entries_def q.c c; x_at_def r 1Z;
  let _ : {u : unit | r.x = row_start q i} = () in
  let e = entries q.c c in (if q.c = 2Z then by_two_are l r 1Z c else single_are l r 1Z c);
  let how = number_at l 2Z in let gaps = number_at l 3Z in let crit = number_at l 5Z in let scale = number_at l 4Z in let f = row_figure how gaps crit e in row_is l r how gaps crit e; sums_are l r 1Z e;
  let k = used_pairs e in put_told a o (rounded scale f) (put_exact f (Some k :: more)); rounded_told a o scale f; exact_told a (o + 2Z) f (Some k :: more); one_told a (o + 5Z) k more; reaches a (o + 5Z) k; row_says_def l a r o;
  is_fraction_def a (o + 2Z) f.lack f.top f.under; value_def a (o + 2Z); gives_def a (o + 2Z) f.top; is_fraction_def a (o + 2Z) f.lack (row_top l r how crit) f.under; is_fraction_def a (o + 2Z) f.lack (value a (o + 2Z)) f.under;
  is_quotient_def a o f.lack (f.top * scale) f.under; is_quotient_def a o f.lack (row_top l r how crit * scale) f.under; is_quotient_def a o f.lack (value a (o + 2Z) * scale) f.under
let (one_row_less @ total) (m : {m : t | 0Z <= m}) (rows : {n : t | 0Z < n}) : {u : unit | m * rows = m + m * (rows - 1Z) && 0Z <= m * (rows - 1Z)} = ()
let rec (all_rows_told @ total) (q : {q : asked | is_asked q}) (rows : {n : t | 0Z <= n}) (i : {i : t | 1Z <= i && i + rows = number_at q.l 6Z + 1Z}) (c : {c : cell list | stand q.l (row_start q i) c && count c = q.c * q.n * rows})
    (a : {a : t option list | let l = q.l in 6Z * i - 5Z <= size a && tail a (6Z * i - 5Z) === row_figures q.c (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) q.n rows c}) :
    {u : unit | rows_say q.l a i && size a = 6Z * (i + rows) - 5Z} =
  let l = q.l in is_asked_def q; row_figures_def q.c (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) q.n rows c; rows_say_def l a i; tail_size a (6Z * i - 5Z);
  if rows = 0Z then () else begin
    let m = q.c * q.n in one_row_less m rows; parted l (row_start q i) c m; let later = cells_behind m c in
    let more = row_figures q.c (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) q.n (rows - 1Z) later in
    row_told q i (first_cells m c) a (6Z * i - 5Z) more; let _ : {u : unit | row_start q (i + 1Z) = row_start q i + 2Z * m} = () in all_rows_told q (rows - 1Z) (i + 1Z) later a end
[@@decreases rows]

let rec (negative_is @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n && amount l = p + 4Z * n}) : {u : unit | some_below (rest_at l p) === some_negative l (p + 2Z) (amount l)} =
  let r = rest_at l p in some_below_def r; some_negative_def l (p + 2Z) (amount l); step l p; step l (p + 1Z); step l (p + 2Z); step l (p + 3Z); word_is l (p + 2Z);
  match r with _ :: _ :: y :: _ :: _ -> number_def y; negative_is l (p + 4Z) (n - 1Z) | _ -> ()
[@@decreases n]
let (rows_told @ total) (l : word list) : {u : unit | let a = rows_reply l in settled (rows_question l) (rows_argument l) (rows_size l) (rows_range l) (rows_says l a) a} =
  let a = rows_reply l in settled_def (rows_question l) (rows_argument l) (rows_size l) (rows_range l) (rows_says l a) a;
  rows_reply_def l; rows_question_def l; rows_argument_def l; rows_size_def l; rows_range_def l; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z;
  match l with
  | _ :: _ :: how :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 1Z; word_is l 6Z; word_is l 7Z; amount_rest l 8Z; amount_up rest;
    argument_is l 2Z 1Z 4Z; argument_is l 2Z 1Z 7Z; argument_is l 3Z 0Z 1Z; argument_is l 4Z 1Z 1_000_000Z; argument_is l 5Z 0Z 1_000_000_000Z; most_def (number how); outside_def 1Z (number_at l 6Z) 1_000_000Z;
    if rows_question l then begin
      let c = number_at l 1Z in let n = number_at l 7Z in let rows = number_at l 6Z in let cells = cells_of rest in let all = c * n * rows in
      let _ : {u : unit | 0Z <= c * n} = () in let _ : {u : unit | 0Z <= all} = () in
      cells_are l 8Z all (-100_000_000_000_000Z) 100_000_000_000_000Z; (if c = 2Z then begin let _ : {u : unit | all = 2Z * (n * rows)} = () in negative_is l 8Z (n * rows) end else ());
      if rows_argument l || rows_size l || rows_range l then () else begin
        let q = { l; c; n } in is_asked_def q; rows_says_def l a; size_def a; size_up (tail a 1Z); all_rows_told q rows 1Z cells a end
    end else ()
  | _ -> ()

(* {1 No other answer} *)

let (fraction_more @ total) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before a b o}) (reason : t) (top : t) (under : {u : t | is_fraction a o reason top u && is_fraction b o reason top u}) :
    {u : unit | same_before a b (o + 3Z)} =
  is_fraction_def a o reason top under; is_fraction_def b o reason top under; gives_def a (o + 2Z) reason; gives_def b (o + 2Z) reason; gives_def a o top; gives_def b o top; gives_def a (o + 1Z) under; gives_def b (o + 1Z) under;
  is_none_def a o; is_none_def b o; is_none_def a (o + 1Z); is_none_def b (o + 1Z); same_before_def a b (o + 1Z); same_before_def a b (o + 2Z); same_before_def a b (o + 3Z)
let (row_more @ total) (l : word list) (r : row) (a : t option list) (b : t option list) (o : {o : t | 0Z <= o && same_before a b o && row_says l a r o && row_says l b r o}) : {u : unit | same_before a b (o + 6Z)} =
  row_says_def l a r o; row_says_def l b r o; let how = number_at l 2Z in let reason = row_reason l r how (number_at l 3Z) in let under = row_under l r how in
  let ta = value a (o + 2Z) in let tb = value b (o + 2Z) in
  (if how = 5Z then (if reason = 0Z then one_frequent l r ta tb else begin
      is_quotient_def a o reason (ta * number_at l 4Z) under; is_quotient_def b o reason (tb * number_at l 4Z) under; is_quotient_def b o reason (ta * number_at l 4Z) under;
      is_fraction_def a (o + 2Z) reason ta under; is_fraction_def b (o + 2Z) reason tb under; is_fraction_def b (o + 2Z) reason ta under end) else ());
  let top = if how = 5Z then ta else row_top l r how (number_at l 5Z) in
  quotient_more a b o reason (top * number_at l 4Z) under; fraction_more a b (o + 2Z) reason top under; one_more a b (o + 5Z) (used_from l r 1Z)
let rec (rows_more @ total) (l : word list) (a : t option list) (b : t option list) (i : {i : t | 1Z <= i && i <= number_at l 6Z + 1Z && same_before a b (6Z * i - 5Z) && rows_say l a i && rows_say l b i}) : {u : unit | same_before a b (6Z * number_at l 6Z + 1Z)} =
  rows_say_def l a i; rows_say_def l b i; if number_at l 6Z < i then () else begin row_more l (Rows_plain.line_row l i) a b (6Z * i - 5Z); rows_more l a b (i + 1Z) end
[@@decreases if number_at l 6Z < i then 0Z else number_at l 6Z - i + 1Z]
let (rows_one @ total) (l : {l : word list | rows_question l}) (a : {a : t option list | gives a 0Z 0Z && rows_says l a}) (b : {b : t option list | gives b 0Z 0Z && rows_says l b}) : {u : unit | a === b} =
  rows_question_def l; rows_says_def l a; rows_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; rows_more l a b 1Z; same_list a b

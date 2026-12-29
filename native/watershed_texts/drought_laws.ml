(* Section 9: the answer of drought_spec.ml is right by drought_plain.ml, and no other is. *)
open Bigint
open Word_spec
open Cell_spec
open Drought_spec
open Plain
open Drought_plain
open Place_laws

(* {1 The years} *)

let (year_is @ total) (l : word list) (p : t) (m : {m : cell | is_at l p m}) (s : {s : cell | is_at l (p + 2Z) s}) : {u : unit | group_of (number_at l 1Z) (number_at l 2Z) m s = group_at l p} =
  num_is l p m; num_is l (p + 2Z) s; group_of_def (number_at l 1Z) (number_at l 2Z) m s; group_at_def l p; is_drought_def l p;
  satisfies_def 5Z (number_at l p + number_at l (p + 2Z)) (number_at l 1Z); satisfies_def 3Z (number_at l p + number_at l (p + 2Z)) (number_at l 1Z)
let (gap_is @ total) (l : word list) (set : {s : t | 1Z <= s && s <= 3Z}) (p : t) (a : {a : cell | is_at l (p + 4Z) a}) (b : {b : cell | is_at l (p + 6Z) b}) :
    {u : unit | gap_in set { a; b } = lack l set p && (set = 2Z || lack l set p <> 0Z || num a = number_at l (p + 4Z)) && (set = 1Z || lack l set p <> 0Z || num b = number_at l (p + 6Z))} =
  num_is l (p + 4Z) a; num_is l (p + 6Z) b; gap_in_def set { a; b }; lack_def l set p; or_else_def (why l (p + 4Z)) (why l (p + 6Z))
let (four @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c}) :
    {u : unit | match c with m :: s :: a :: b :: r -> is_at l p m && is_at l (p + 2Z) s && is_at l (p + 4Z) a && is_at l (p + 6Z) b && stand l (p + 8Z) r && count c = 4Z + count r
      | [] -> count c = 0Z | [ _ ] -> count c = 1Z | [ _; _ ] -> count c = 2Z | [ _; _; _ ] -> count c = 3Z} =
  stand_def l p c; count_def c; match c with [] -> () | _ :: r -> stand_def l (p + 2Z) r; count_def r; (match r with [] -> () | _ :: r -> stand_def l (p + 4Z) r; count_def r; (match r with [] -> () | _ :: r -> stand_def l (p + 6Z) r; count_def r; (match r with [] -> () | _ :: r -> count_up r)))

let[@def transparent] of_group (l : word list) (g : t) (c : cell list) : year list = group (number_at l 1Z) (number_at l 2Z) g c
let rec (weeks_are @ total) (l : word list) (p : t) (c : {c : cell list | stand l p c && count c mod 4Z = 0Z}) : {u : unit | missing_weeks c = first_week l p (p + 2Z * count c)} =
  let stop = p + 2Z * count c in four l p c; count_up c; missing_weeks_def c; first_week_def l p stop;
  match c with m :: s :: _ :: _ :: r -> count_up r; num_is l p m; num_is l (p + 2Z) s; weeks_are l (p + 8Z) r; let more = first_week l (p + 8Z) stop in or_else_def (why l (p + 2Z)) more; or_else_def (why l p) (or_else (why l (p + 2Z)) more) | _ -> ()
let rec (years_up @ total) (l : year list) : {u : unit | 0Z <= years l && (years l = 0Z) === (l === [])} = years_def l; match l with [] -> () | _ :: r -> years_up r
let rec (group_is @ total) (l : word list) (g : t) (set : {s : t | 1Z <= s && s <= 3Z}) (p : t) (c : {c : cell list | stand l p c && count c mod 4Z = 0Z}) :
    {u : unit | let y = of_group l g c in let stop = p + 2Z * count c in years y = year_count l g p stop && used set y = used_count l g set p stop && first_gap set y = first_lack l g set p stop
      && (set = 2Z || sum_a set y = total l g set 4Z p stop) && (set = 1Z || sum_b set y = total l g set 6Z p stop)
      && 0Z <= used set y && used set y <= years y && (first_gap set y <> 0Z || used set y = years y)} =
  let stop = p + 2Z * count c in four l p c; count_up c; let y = of_group l g c in group_def (number_at l 1Z) (number_at l 2Z) g c;
  years_def y; used_def set y; first_gap_def set y; sum_a_def set y; sum_b_def set y; year_count_def l g p stop; used_count_def l g set p stop; first_lack_def l g set p stop; total_def l g set 4Z p stop; total_def l g set 6Z p stop;
  one_if_def true; one_if_def false; uses_def l g set p;
  match c with
  | m :: s :: a :: b :: r ->
    count_up r; year_is l p m s; gap_is l set p a b; group_is l g set (p + 8Z) r; let more = first_lack l g set (p + 8Z) stop in or_else_def (if group_at l p = g then lack l set p else 0Z) more
  | _ -> ()

(* {1 The mean of b / a} *)

let (split_off @ total) (k : t) (a : {a : t | 0Z < a}) (d : t) : {u : unit | (k * (a * d)) / a = k * d} = let _ : {u : unit | k * (a * d) = a * (k * d)} = () in let _ : {u : unit | (a * (k * d)) / a = k * d} = () in ()
let (gather @ total) (k : t) (a : t) (b : t) (d : t) (u : t) : {w : unit | (k * a) * u + b * (k * d) = k * (b * d + a * u) && (k * a) * d = k * (a * d)} = ()
let rec (parts_are @ total) (l : word list) (g : t) (k : t) (p : t) (c : {c : cell list | stand l p c && count c mod 4Z = 0Z}) :
    {u : unit | let r = ratios (of_group l g c) in let stop = p + 2Z * count c in r.n = part_count l g p stop && 0Z <= r.n && r.down = shared_divisor l g p stop && 1Z <= r.down && part_total l g (k * r.down) p stop = k * r.up} =
  let stop = p + 2Z * count c in four l p c; count_up c; let y = of_group l g c in group_def (number_at l 1Z) (number_at l 2Z) g c;
  ratios_def y; part_count_def l g p stop; shared_divisor_def l g p stop; part_total_def l g (k * (ratios y).down) p stop; has_part_def l g p; uses_def l g 3Z p;
  match c with
  | m :: s :: a :: b :: r ->
    count_up r; year_is l p m s; gap_is l 3Z p a b;
    if has_part l g p then begin
      let x = number_at l (p + 4Z) in let more = ratios (of_group l g r) in parts_are l g (k * x) (p + 8Z) r; split_off k x more.down; gather k x (number_at l (p + 6Z)) more.down more.up end
    else parts_are l g k (p + 8Z) r
  | _ -> ()

(* {1 The figures of a group} *)

type asked = { l : word list; c : cell list }
let[@def] is_asked (x : asked) : bool @ ghost = ghost_ (
  let l = x.l in stand l 8Z x.c && count x.c mod 4Z = 0Z && amount l = 8Z + 2Z * count x.c && 0Z <= number_at l 3Z && number_at l 3Z <= 1Z)
let (reason_is @ total) (x : {x : asked | is_asked x}) (g : t) (set : {s : t | 1Z <= s && s <= 3Z}) :
    {u : unit | let y = of_group x.l g x.c in let r = group_reason (number_at x.l 3Z) (missing_weeks x.c) set y in r = reason_of x.l g set && (r <> 0Z || 1Z <= used set y)} =
  is_asked_def x; let l = x.l in let c = x.c in let y = of_group l g c in weeks_are l 8Z c; group_is l g set 8Z c; group_reason_def (number_at l 3Z) (missing_weeks c) set y; reason_of_def l g set; years_up y
let (answer_told @ total) (r : t) (b : bool) (v : t) : {u : unit | with_answer r b v === over (or_else r (no_answer_if (not b))) v} = with_answer_def r b v; no_answer_if_def (not b); or_else_def r (no_answer_if (not b))
let (sign_told @ total) (v : t) : {u : unit | sign v = sign_of v} = sign_def v; sign_of_def v
let (order_told @ total) (u : t) (v : t) : {w : unit | order u v = sign_of (u - v)} = order_def u v; sign_of_def (u - v)
let (with_told @ total) (a : t option list) (o : {o : t | 0Z <= o}) (f : cell) (n : t) (more : {r : t option list | tail a o === put_with f n r}) :
    {u : unit | tail a (o + 3Z) === more && gives a (o + 2Z) n && out a o === f.v && out a (o + 1Z) === Some f.why} = put_with_def f n more; put_told a o f (Some n :: more); one_told a (o + 2Z) n more

let (over_same @ total) (r : t) (v : t) (w : {w : t | r <> 0Z || v = w}) : {u : unit | over r v === over r w} = over_def r v; over_def r w; missing_def r
let (group_told @ total) (x : {x : asked | is_asked x}) (g : t) (f : {f : figures | f === figures_of (number_at x.l 3Z) (missing_weeks x.c) (number_at x.l 5Z) (of_group x.l g x.c)}) (a : t option list) (o : {o : t | 0Z <= o})
    (more : {r : t option list | tail a o === put_group (of_group x.l g x.c) f r}) :
    {u : unit | group_figures_say x.l a g o && tail a (o + 16Z) === more && f.mean_a.why = reason_of x.l g 1Z && f.pairs = reason_of x.l g 3Z && f.drop.why = drop_reason x.l g} =
  is_asked_def x; let l = x.l in let c = x.c in let y = of_group l g c in let gaps = number_at l 3Z in let first = missing_weeks c in let ratio = number_at l 5Z in let stop = amount l in
  figures_of_def gaps first ratio y; put_group_def y f more; group_figures_say_def l a g o; part_says_def l a g (o + 10Z); drop_reason_def l g; fall_def l g;
  group_is l g 1Z 8Z c; group_is l g 2Z 8Z c; group_is l g 3Z 8Z c; parts_are l g 1Z 8Z c; reason_is x g 1Z; reason_is x g 2Z; reason_is x g 3Z;
  let k1 = used 1Z y in let k2 = used 2Z y in let k3 = used 3Z y in
  let r4 = put_with f.drop k3 more in let r3 = put_with f.part k3 r4 in let r2 = put_with f.mean_b k2 r3 in let r1 = put_with f.sign_a k1 r2 in let r0 = put_with f.mean_a k1 r1 in
  one_told a o (years y) r0; with_told a (o + 1Z) f.mean_a k1 r1; with_told a (o + 4Z) f.sign_a k1 r2; with_told a (o + 7Z) f.mean_b k2 r3; with_told a (o + 10Z) f.part k3 r4; with_told a (o + 13Z) f.drop k3 more;
  let ra = reason_of l g 1Z in let rb = reason_of l g 2Z in let r = reason_of l g 3Z in
  quotient_told a (o + 1Z) ra (sum_a 1Z y) k1; sign_told (sum_a 1Z y); over_told a (o + 4Z) ra (sign_of (sum_a 1Z y)); quotient_told a (o + 7Z) rb (sum_b 2Z y) k2;
  over_def ra (nearest (sum_a 1Z y) k1); missing_def ra; known_def (nearest (sum_a 1Z y) k1);
  let sa = sum_a 3Z y in let sb = sum_b 3Z y in let q = ratios y in
  answer_told r (0Z < sa) (nearest (1_000_000Z * sb) sa); answer_told r (0Z < sa) (nearest (1_000_000Z * (sa - sb)) sa); answer_told r (0Z < q.n) (nearest (1_000_000Z * q.up) (q.n * q.down));
  let d = or_else r (no_answer_if (sa <= 0Z)) in or_else_def r (no_answer_if (sa <= 0Z)); no_answer_if_def (sa <= 0Z); no_answer_if_def (not (0Z < sa)); no_answer_if_def (q.n = 0Z); no_answer_if_def (not (0Z < q.n)); or_else_def r (no_answer_if (q.n = 0Z));
  let _ : {u : unit | q.n = 0Z || 0Z < q.n * q.down} = () in
  quotient_told a (o + 13Z) d ((sa - sb) * 1_000_000Z) sa; over_def d (nearest (1_000_000Z * (sa - sb)) sa); missing_def d; known_def (nearest (1_000_000Z * (sa - sb)) sa);
  ignore (stop : t); if ratio = 0Z then quotient_told a (o + 10Z) d (sb * 1_000_000Z) sa else quotient_told a (o + 10Z) (or_else r (no_answer_if (q.n = 0Z))) (q.up * 1_000_000Z) (q.n * q.down)

let (first_told @ total) (r : t) (s : t) : {u : unit | first_of r s = or_else r s} = first_of_def r s; or_else_def r s
let (harder_told @ total) (a : t option list) (o : t) (r : t) (s : t) (u : t) (v : t) (f : {f : cell | f === over (first_of r s) (order u v) && out a o === f.v && out a (o + 1Z) === Some f.why}) :
    {w : unit | is_figure a o (or_else r s) (sign_of (u - v))} = first_told r s; order_told u v; over_told a o (or_else r s) (sign_of (u - v))
(* Whether the difference is larger than the limit: the two statements multiply the numbers of years in another order. *)
let (strong_told @ total) (a : t option list) (o : t) (r : t) (limit : t) (nd : t) (no : t) (by : t) (f : {f : cell | f === over r (one_if (limit * (no * nd) < by)) && out a o === f.v && out a (o + 1Z) === Some f.why}) :
    {w : unit | is_figure a o r (flag (limit * (nd * no) < by))} = let _ : {u : unit | limit * (no * nd) = limit * (nd * no)} = () in flag_is (limit * (no * nd) < by); over_told a o r (flag (limit * (nd * no) < by))
(* The first three figures beside each other, from the numbers of years, the sums and the difference alone. *)
let (three_told @ total) (a : t option list) (o : {o : t | 0Z <= o}) (r : t) (limit : t) (nd : t) (no : {n : t | r <> 0Z || (1Z <= nd && 1Z <= n)}) (so : t) (by : t)
    (more : {m : t option list | tail a o === put (over r (nearest by (no * nd))) (put (over r (one_if (limit * (no * nd) < by))) (put (with_answer r (0Z < so) (nearest (1_000_000Z * by) (nd * so))) m))}) :
    {u : unit | is_quotient a o r by (nd * no) && is_figure a (o + 2Z) r (flag (limit * (nd * no) < by)) && is_quotient a (o + 4Z) (or_else r (no_answer_if (so <= 0Z))) (by * 1_000_000Z) (so * nd) && tail a (o + 6Z) === more} =
  let p = or_else r (no_answer_if (so <= 0Z)) in or_else_def r (no_answer_if (so <= 0Z)); no_answer_if_def (so <= 0Z); no_answer_if_def (not (0Z < so)); answer_told r (0Z < so) (nearest (1_000_000Z * by) (nd * so));
  let _ : {u : unit | r <> 0Z || (0Z < nd * no && (so <= 0Z || 0Z < so * nd))} = () in
  let g1 = over r (nearest by (no * nd)) in let g2 = over r (one_if (limit * (no * nd) < by)) in let g3 = with_answer r (0Z < so) (nearest (1_000_000Z * by) (nd * so)) in
  let r2 = put g3 more in let r1 = put g2 r2 in put_told a o g1 r1; put_told a (o + 2Z) g2 r2; put_told a (o + 4Z) g3 more;
  quotient_told a o r by (nd * no); strong_told a (o + 2Z) r limit nd no by g2; quotient_told a (o + 4Z) p (by * 1_000_000Z) (so * nd)
(* The last figure: which group has the larger fall, as a share or as an amount. *)
let[@def] harder_cell (on : t) (d : year list) (e : year list) (f : figures) (g : figures) : cell =
  let fd = sum_a 3Z d - sum_b 3Z d in let fo = sum_a 3Z e - sum_b 3Z e in
  if on = 0Z then over (first_of f.drop.why g.drop.why) (order (fd * sum_a 3Z e) (fo * sum_a 3Z d)) else over (first_of f.pairs g.pairs) (order (fd * used 3Z e) (fo * used 3Z d))
let (last_told @ total) (x : {x : asked | is_asked x}) (f : {f : figures | f.pairs = reason_of x.l 0Z 3Z && f.drop.why = drop_reason x.l 0Z}) (g : {g : figures | g.pairs = reason_of x.l 1Z 3Z && g.drop.why = drop_reason x.l 1Z})
    (a : t option list) (o : {o : t | let c = harder_cell (number_at x.l 6Z) (of_group x.l 0Z x.c) (of_group x.l 1Z x.c) f g in out a o === c.v && out a (o + 1Z) === Some c.why}) :
    {u : unit | let l = x.l in let stop = amount l in
      if number_at l 6Z = 0Z then is_figure a o (or_else (drop_reason l 0Z) (drop_reason l 1Z)) (sign_of (fall l 0Z * total l 1Z 3Z 4Z 8Z stop - fall l 1Z * total l 0Z 3Z 4Z 8Z stop))
      else is_figure a o (or_else (reason_of l 0Z 3Z) (reason_of l 1Z 3Z)) (sign_of (fall l 0Z * used_count l 1Z 3Z 8Z stop - fall l 1Z * used_count l 0Z 3Z 8Z stop))} =
  is_asked_def x; let l = x.l in let c = x.c in let d = of_group l 0Z c in let e = of_group l 1Z c in let on = number_at l 6Z in
  harder_cell_def on d e f g; fall_def l 0Z; fall_def l 1Z; group_is l 0Z 3Z 8Z c; group_is l 1Z 3Z 8Z c; let last = harder_cell on d e f g in
  if on = 0Z then harder_told a o f.drop.why g.drop.why (fall l 0Z * sum_a 3Z e) (fall l 1Z * sum_a 3Z d) last else harder_told a o f.pairs g.pairs (fall l 0Z * used 3Z e) (fall l 1Z * used 3Z d) last
let (beside_told @ total) (x : {x : asked | is_asked x}) (f : figures) (g : figures) (a : t option list) (o : {o : t | 0Z <= o})
    (ok : {u : unit | f.mean_a.why = reason_of x.l 0Z 1Z && f.pairs = reason_of x.l 0Z 3Z && f.drop.why = drop_reason x.l 0Z && g.mean_a.why = reason_of x.l 1Z 1Z && g.pairs = reason_of x.l 1Z 3Z && g.drop.why = drop_reason x.l 1Z
      && tail a o === put_beside (number_at x.l 4Z) (number_at x.l 6Z) (of_group x.l 0Z x.c) (of_group x.l 1Z x.c) f g}) : {u : unit | beside_say x.l a o && size a = o + 8Z} =
  is_asked_def x; let l = x.l in let c = x.c in let d = of_group l 0Z c in let e = of_group l 1Z c in let limit = number_at l 4Z in let on = number_at l 6Z in
  put_beside_def limit on d e f g; harder_cell_def on d e f g; beside_say_def l a o; ahead_by_def l;
  group_is l 0Z 1Z 8Z c; group_is l 1Z 1Z 8Z c; reason_is x 0Z 1Z; reason_is x 1Z 1Z; first_told f.mean_a.why g.mean_a.why;
  let r = or_else (reason_of l 0Z 1Z) (reason_of l 1Z 1Z) in or_else_def (reason_of l 0Z 1Z) (reason_of l 1Z 1Z);
  let last = harder_cell on d e f g in three_told a o r limit (used 1Z d) (used 1Z e) (sum_a 1Z e) (ahead_by l) (put last []);
  put_told a (o + 6Z) last []; tail_size a (o + 6Z); put_def last []; size_def (tail a (o + 6Z)); size_def [ Some last.why ]; size_def []; last_told x f g a (o + 6Z)

let (all_told @ total) (x : {x : asked | is_asked x}) (a : {a : t option list | let l = x.l in tail a 1Z === drought_figures (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) x.c}) : {u : unit | drought_says x.l a} =
  let l = x.l in let c = x.c in is_asked_def x; drought_says_def l a; drought_figures_def (number_at l 1Z) (number_at l 2Z) (number_at l 3Z) (number_at l 4Z) (number_at l 5Z) (number_at l 6Z) c;
  let d = of_group l 0Z c in let o = of_group l 1Z c in let f = figures_of (number_at l 3Z) (missing_weeks c) (number_at l 5Z) d in let g = figures_of (number_at l 3Z) (missing_weeks c) (number_at l 5Z) o in
  let r2 = put_beside (number_at l 4Z) (number_at l 6Z) d o f g in let r1 = put_group o g r2 in let r0 = put_group d f r1 in
  group_is l 2Z 1Z 8Z c; one_told a 1Z (years (of_group l 2Z c)) r0; group_told x 0Z f a 2Z r1; group_told x 1Z g a 18Z r2; beside_told x f g a 34Z ()

(* {1 The answer} *)

let rec (range_is @ total) (l : word list) (p : {p : t | 0Z <= p && p <= amount l}) (n : {n : t | 0Z <= n && amount l = p + 8Z * n}) :
    {u : unit | let c = cells_of (rest_at l p) in count c = 4Z * n && are_years c === not (drought_range l p (amount l)) && (not (are_years c) || stand l p c)} =
  let r = rest_at l p in step l p; step l (p + 1Z); step l (p + 2Z); step l (p + 3Z); step l (p + 4Z); step l (p + 5Z); step l (p + 6Z); step l (p + 7Z); cells_of_def r; let c = cells_of r in are_years_def c; count_def c; drought_range_def l p (amount l); stand_def l p c;
  match r with
  | m :: m' :: s :: s' :: a :: a' :: b :: b' :: more ->
    range_is l (p + 8Z) (n - 1Z); cells_of_def (s :: s' :: a :: a' :: b :: b' :: more); cells_of_def (a :: a' :: b :: b' :: more); cells_of_def (b :: b' :: more);
    let k = cells_of more in let kb = cell_of b b' in let ka = cell_of a a' in let ks = cell_of s s' in let km = cell_of m m' in
    count_def (ks :: ka :: kb :: k); count_def (ka :: kb :: k); count_def (kb :: k); stand_def l (p + 2Z) (ks :: ka :: kb :: k); stand_def l (p + 4Z) (ka :: kb :: k); stand_def l (p + 6Z) (kb :: k);
    ignore (km : cell); bad_year_def l p; cell_is l p 0Z 100Z; cell_is l (p + 2Z) 0Z 100Z; cell_is l (p + 4Z) (-100_000_000_000_000Z) 100_000_000_000_000Z; cell_is l (p + 6Z) (-100_000_000_000_000Z) 100_000_000_000_000Z
  | _ -> ()
[@@decreases n]
let (drought_told @ total) (l : word list) : {u : unit | let a = drought_reply l in settled (drought_question l) (drought_argument l) (drought_size l) (drought_range l 8Z (amount l)) (drought_says l a) a} =
  let a = drought_reply l in settled_def (drought_question l) (drought_argument l) (drought_size l) (drought_range l 8Z (amount l)) (drought_says l a) a;
  drought_reply_def l; drought_question_def l; drought_argument_def l; drought_size_def l; answer_is a; size_def [];
  amount_up l; rest_at_def l 0Z; step l 0Z; step l 1Z; step l 2Z; step l 3Z; step l 4Z; step l 5Z; step l 6Z; step l 7Z;
  match l with
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest ->
    word_is l 7Z; amount_rest l 8Z; amount_up rest; argument_is l 1Z 0Z 100Z; argument_is l 2Z 0Z 1Z; argument_is l 3Z 0Z 1Z; argument_is l 4Z 0Z 100_000_000_000_000Z; argument_is l 5Z 0Z 1Z; argument_is l 6Z 0Z 1Z;
    if drought_question l then begin
      let c = cells_of rest in range_is l 8Z (number_at l 7Z);
      if drought_argument l || drought_size l || drought_range l 8Z (amount l) then () else begin let x = { l; c } in is_asked_def x; all_told x a end
    end else ()
  | _ -> ()

(* {1 No other answer} *)

let (group_more @ total) (l : word list) (a : t option list) (b : t option list) (g : t) (o : {o : t | 0Z <= o && same_before a b o && group_figures_say l a g o && group_figures_say l b g o}) : {u : unit | same_before a b (o + 16Z)} =
  let stop = amount l in let ka = used_count l g 1Z 8Z stop in let kb = used_count l g 2Z 8Z stop in let kab = used_count l g 3Z 8Z stop in let all = total l g 1Z 4Z 8Z stop in
  group_figures_say_def l a g o; group_figures_say_def l b g o; part_says_def l a g (o + 10Z); part_says_def l b g (o + 10Z);
  one_more a b o (year_count l g 8Z stop); quotient_more a b (o + 1Z) (reason_of l g 1Z) all ka; one_more a b (o + 3Z) ka; figure_more a b (o + 4Z) (reason_of l g 1Z) (sign_of all); one_more a b (o + 6Z) ka;
  quotient_more a b (o + 7Z) (reason_of l g 2Z) (total l g 2Z 6Z 8Z stop) kb; one_more a b (o + 9Z) kb;
  let water = total l g 3Z 4Z 8Z stop in let shared = shared_divisor l g 8Z stop in let n = part_count l g 8Z stop in
  (if number_at l 5Z = 0Z then quotient_more a b (o + 10Z) (or_else (reason_of l g 3Z) (no_answer_if (water <= 0Z))) (total l g 3Z 6Z 8Z stop * 1_000_000Z) water
   else quotient_more a b (o + 10Z) (or_else (reason_of l g 3Z) (no_answer_if (n = 0Z))) (part_total l g shared 8Z stop * 1_000_000Z) (n * shared));
  one_more a b (o + 12Z) kab; quotient_more a b (o + 13Z) (drop_reason l g) (fall l g * 1_000_000Z) water; one_more a b (o + 15Z) kab
let (drought_one @ total) (l : word list) (a : {a : t option list | gives a 0Z 0Z && drought_says l a}) (b : {b : t option list | gives b 0Z 0Z && drought_says l b}) : {u : unit | a === b} =
  let stop = amount l in drought_says_def l a; drought_says_def l b; same_before_def a b 0Z; one_more a b 0Z 0Z; one_more a b 1Z (year_count l 2Z 8Z stop); group_more l a b 0Z 2Z; group_more l a b 1Z 18Z;
  beside_say_def l a 34Z; beside_say_def l b 34Z;
  let nd = used_count l 0Z 1Z 8Z stop in let no = used_count l 1Z 1Z 8Z stop in let all = total l 1Z 1Z 4Z 8Z stop in let r = or_else (reason_of l 0Z 1Z) (reason_of l 1Z 1Z) in
  quotient_more a b 34Z r (ahead_by l) (nd * no); figure_more a b 36Z r (flag (number_at l 4Z * (nd * no) < ahead_by l)); quotient_more a b 38Z (or_else r (no_answer_if (all <= 0Z))) (ahead_by l * 1_000_000Z) (all * nd);
  (if number_at l 6Z = 0Z then figure_more a b 40Z (or_else (drop_reason l 0Z) (drop_reason l 1Z)) (sign_of (fall l 0Z * total l 1Z 3Z 4Z 8Z stop - fall l 1Z * total l 0Z 3Z 4Z 8Z stop))
   else figure_more a b 40Z (or_else (reason_of l 0Z 3Z) (reason_of l 1Z 3Z)) (sign_of (fall l 0Z * used_count l 1Z 3Z 8Z stop - fall l 1Z * used_count l 0Z 3Z 8Z stop)));
  same_list a b

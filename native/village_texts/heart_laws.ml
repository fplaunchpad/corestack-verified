(* Section 2, one way to treat what is missing, as laws about the figures of the definition.

   [honest]: the value is M exactly when the reason is not 0. So a missing figure is never a number, and no number that is worked out is M. The second half
   rests on the ranges of the rule: a season has at most 123 days, so the sum of its values is far from M. It is proved for each figure of the answer to an
   accepted question, sections 3 to 15. [l] are the words of the line and [q] the question. *)
open Bigint
open Cell_spec
open Words_spec
open Rule_spec
open Question_spec
open Place_laws
open Cell_laws

let[@def] honest (f : figure) : bool @ ghost = ghost_ ((f.v = m ()) === (f.why <> 0Z))
let (over_honest @ total) (why : t) (v : {v : t | why <> 0Z || v <> m ()}) : {u : unit | honest (over why v) && (over why v).why = why} = over_is why v; honest_def (over why v)
let (plain_honest @ total) (v : t) : {u : unit | honest (plain v)} = plain_is v; honest_def (plain v)
let (cell_honest @ total) (layer : layer) (key : t) (j : t) : {u : unit | let c = cell layer key j in honest c && 0Z <= c.why && c.why <= 4Z} =
  cell_def layer key j; missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z; honest_def (cell layer key j); match layer with Absent -> () | Lines l -> (match found key j l with [] -> () | v :: _ -> known_def v)

(* {1 Numbers that are not below 0} *)

let (nearest_up @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z < b}) : {u : unit | 0Z <= nearest a b} = nearest_def a b
(* A known number of a line is in the range of its place. *)
let rec (number_right @ total) (k : t) (table : t) (i : t) (a : {a : t list | numbers_right k table i a}) (j : {j : t | 0Z <= j}) : {u : unit | field a j = m () || fits (range_of k table (i + j)) (field a j)} =
  numbers_right_def k table i a; field_def a j; match a with [] -> () | _ :: r -> if j = 0Z then () else number_right k table (i + 1Z) r (j - 1Z)
let rec (found_right @ total) (k : t) (table : t) (last : t) (xs : {xs : line list | lines_right k table last xs}) (key : t) (j : {j : t | 0Z <= j}) (w : t) : {u : unit | not (is_in w (found key j xs)) || w = m () || fits (range_of k table j) w} =
  lines_right_def k table last xs; found_def key j xs; is_in_def w (found key j xs); match xs with [] -> () | x :: r -> number_right k table 0Z x.nums j; found_right k table last r key j w
let (cell_right @ total) (k : t) (table : t) (last : t) (layer : {x : layer | lines_right k table last (lines_in x)}) (key : t) (j : {j : t | 0Z <= j}) : {u : unit | let c = cell layer key j in c.why <> 0Z || (c.v <> m () && fits (range_of k table j) c.v)} =
  lines_in_def layer; cell_def layer key j; missing_def 1Z; missing_def 2Z; missing_def 3Z; missing_def 4Z;
  match layer with Absent -> () | Lines xs -> (match found key j xs with [] -> () | v :: r -> found_right k table last xs key j v; is_in_def v (v :: r); known_def v)

(* {1 Lists with gaps} *)

let (gaps_depart @ total) (gaps : t) (l : figure list) : {u : unit | let why = gap_reason gaps l in if count l = 0Z then why = 5Z else if gaps = 1Z && 1Z <= knowns l then why = 0Z else why = first_missing l && (gaps <> 1Z || why <> 0Z)} =
  gap_reason_def gaps l; count_up l; count_def l
let (some_known @ total) (gaps : t) (l : figure list) : {u : unit | gap_reason gaps l <> 0Z || 1Z <= knowns l} = gap_reason_def gaps l; count_up l; count_def l

(* {1 Section 4} *)

(* The figure of a season, as [season_figure] gives it out. *)
let[@def] season_value (set : t) (take : t) (gaps : t) (z : span) (l : period list) : figure =
  let by_days = set = 1Z && take = 0Z in let p = places by_days z l in let c = values p in let f = by_days_sum z p in
  over (gap_reason gaps c) (if take = 1Z then last_known c else if by_days then nearest f.over_ f.under else known_sum c)
let (season_given @ total) (set : t) (take : t) (gaps : t) (z : span) (l : period list) (rest : t list) :
    {u : unit | season_figure set take gaps z l rest === put (season_value set take gaps z l) (let c = values (places (set = 1Z && take = 0Z) z l) in knowns c :: count c :: known_days z l :: z.behind - z.first :: rest)} =
  season_figure_def set take gaps z l rest; season_value_def set take gaps z l
(* Periods from the day [f] on that have at least a day, one behind the other, with values from -10^9 to 10^9. *)
let[@def] small (c : figure) : bool = c.why <> 0Z || (-1_000_000_000Z <= c.v && c.v <= 1_000_000_000Z)
let[@def] rec one_by_one (f : t) (l : period list) : bool = match l with [] -> true | p :: r -> f <= p.days.first && p.days.first < p.days.behind && small p.value && one_by_one p.days.behind r
(* The days of the span from the day [f] on. *)
let[@def] days_left (z : span) (f : t) : t = larger 0Z (z.behind - larger f z.first)
let[@def transparent] bound (z : span) (f : t) : t = 1_000_000_000Z * days_left z f
let (fewer_days @ total) (z : span) (f : t) (p : {p : span | f <= p.first && p.first < p.behind}) :
    {u : unit | 0Z <= common p z && common p z + days_left z p.behind <= days_left z f && 0Z <= days_left z p.behind && days_left z p.behind <= days_left z f && (not (begins_in p z) || 1Z + days_left z p.behind <= days_left z f)} =
  days_left_def z f; days_left_def z p.behind; common_def p z; begins_in_def p z; let a = smaller p.behind z.behind in let b = larger p.first z.first in smaller_def p.behind z.behind; larger_def p.first z.first; larger_def 0Z (a - b);
  let c = larger f z.first in let d = larger p.behind z.first in larger_def f z.first; larger_def p.behind z.first; larger_def 0Z (z.behind - c); larger_def 0Z (z.behind - d)
let rec (starts_small @ total) (z : span) (f : t) (l : {l : period list | one_by_one f l}) : {u : unit | let s = known_sum (values (places false z l)) in - bound z f <= s && s <= bound z f} =
  one_by_one_def f l; places_def false z l; let q = places false z l in values_def q; known_sum_def (values q);
  match l with [] -> days_left_def z f; larger_def 0Z (z.behind - larger f z.first) | p :: r -> fewer_days z f p.days; small_def p.value; starts_small z p.days.behind r

(* One more period of [n] days, [c] of them in the season, with the value [v], beside a sum of at most [b] in size. *)
let (times_up @ total) (a : {a : t | 0Z <= a}) (b : {b : t | 0Z <= b}) : {u : unit | 0Z <= a * b} = ()
let (more_small @ total) (over : t) (under : {u : t | 1Z <= u}) (b : {b : t | - b * under <= over && over <= b * under && 0Z <= b}) (n : {n : t | 1Z <= n}) (c : {c : t | 0Z <= c}) (v : {v : t | -1_000_000_000Z <= v && v <= 1_000_000_000Z}) (e : {e : t | b + 1_000_000_000Z * c <= e}) :
    {u : unit | let o = over * n + v * c * under in let w = under * n in 1Z <= w && - e * w <= o && o <= e * w} =
  let w = under * n in let big = 1_000_000_000Z in
  Season_laws.positive under n; times_up (b * under - over) n; times_up (over + b * under) n; times_up (big - v) c; times_up (v + big) c;
  times_up ((big - v) * c) under; times_up ((v + big) * c) under; times_up (big * c) under; times_up (big * c * under) (n - 1Z); times_up (e - b - big * c) w;
  let _ : {u : unit | b * under * n = b * w && big * c * under * n = big * c * w} = () in
  let _ : {u : unit | over * n <= b * w && - (b * w) <= over * n} = () in
  let _ : {u : unit | v * c * under <= big * c * under && - (big * c * under) <= v * c * under} = () in
  let _ : {u : unit | big * c * under <= big * c * w} = () in
  let _ : {u : unit | b * w + big * c * w <= e * w} = () in ()
let rec (days_small @ total) (z : span) (f : t) (l : {l : period list | one_by_one f l}) : {u : unit | let s = by_days_sum z (places true z l) in 1Z <= s.under && - bound z f * s.under <= s.over_ && s.over_ <= bound z f * s.under} =
  one_by_one_def f l; places_def true z l; let q = places true z l in by_days_sum_def z q;
  match l with
  | [] -> days_left_def z f; larger_def 0Z (z.behind - larger f z.first)
  | p :: r ->
    fewer_days z f p.days; small_def p.value; days_small z p.days.behind r; let s = by_days_sum z (places true z r) in let b = bound z p.days.behind in let e = bound z f in
    if common p.days z > 0Z && p.value.why = 0Z then more_small s.over_ s.under b (p.days.behind - p.days.first) (common p.days z) p.value.v e
    else begin times_up (e - b) s.under; let _ : {u : unit | by_days_sum z q === s} = () in () end
let (nearest_small @ total) (a : t) (b : {b : t | 1Z <= b}) (e : {e : t | - e * b <= a && 0Z <= e && e <= 200_000_000_000Z}) : {u : unit | nearest a b <> m ()} =
  nearest_is a b; let r = nearest a b in Plain.is_nearest_def a b r; times_up (200_000_000_000Z - e) b
let rec (last_small @ total) (z : span) (f : t) (by_days : bool) (l : {l : period list | one_by_one f l}) : {u : unit | let c = values (places by_days z l) in knowns c = 0Z || last_known c <> m ()} =
  one_by_one_def f l; places_def by_days z l; let q = places by_days z l in values_def q; let c = values q in knowns_def c; last_known_def c; count_up c;
  match l with [] -> () | p :: r -> small_def p.value; one_if_def (p.value.why = 0Z); count_up (values (places by_days z r)); last_small z p.days.behind by_days r
(* The periods of an accepted question are such. *)
let rec (periods_small @ total) (last : t) (xs : {xs : line list | lines_right 4Z 1Z last xs && Season_laws.are_right xs && in_order xs}) (f : {f : t | match xs with [] -> true | x :: _ -> f <= (period x).days.first}) : {u : unit | one_by_one f (periods xs)} =
  lines_right_def 4Z 1Z last xs; Season_laws.are_right_def xs; in_order_def xs; periods_def xs; one_by_one_def f (periods xs);
  match xs with
  | [] -> ()
  | x :: r ->
    period_def x; let p = period x in let v = field x.nums 4Z in plain_is v; small_def p.value; number_right 4Z 1Z 0Z x.nums 4Z; range_of_def 4Z 1Z 4Z; fits_def (range_of 4Z 1Z 4Z) v; from_to_def (-1_000_000_000Z) v 1_000_000_000Z;
    (match r with [] -> in_order_def []; lines_right_def 4Z 1Z last []; Season_laws.are_right_def [] | _ -> ()); periods_small last r p.days.behind
let (season_honest @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z && q.kind = 4Z}) (y : t) (s : {s : t | s = 0Z || s = 1Z || s = 2Z}) :
    {u : unit | let f = season_value q.c q.d q.e (season y s) (periods (lines_in q.table1)) in honest f && f.why = gap_reason q.e (values (places (q.c = 1Z && q.d = 0Z) (season y s) (periods (lines_in q.table1))))} =
  let xs = lines_in q.table1 in let ps = periods xs in let z = season y s in let by_days = q.c = 1Z && q.d = 0Z in let c = values (places by_days z ps) in let why = gap_reason q.e c in
  Refusal_laws.stands_is l q; refusal_def q; ranges_right_def q; Plain.numbers_in_def 4Z 1Z; Plain.bags_in_def 4Z 1Z; Season_laws.right_told q.a xs l 8Z;
  let f = (match xs with [] -> 0Z | x :: _ -> (period x).days.first) in periods_small q.a xs f; Calendar_laws.season_long y s; Plain_answers.season_days_def y s;
  days_left_def z f; larger_def f z.first; larger_def 0Z (z.behind - larger f z.first); season_value_def q.c q.d q.e z ps; some_known q.e c;
  (if q.d = 1Z then last_small z f by_days ps else if by_days then begin days_small z f ps; let g = by_days_sum z (places true z ps) in nearest_small g.over_ g.under (bound z f) end else starts_small z f ps);
  let g = by_days_sum z (places by_days z ps) in over_honest why (if q.d = 1Z then last_known c else if by_days then nearest g.over_ g.under else known_sum c)

(* {1 Section 5} *)

let[@def] is_right (x : village) : bool = x.level.why <> 0Z || (0Z <= x.a.v && 0Z <= x.b.v && x.a.v + x.b.v <= x.p.v)
let[@def] rec each_right (l : village list) : bool = match l with [] -> true | x :: r -> is_right x && each_right r
let (level_honest @ total) (la : t) (lb : t) (last : t) (census : {x : layer | lines_right 5Z 2Z last (lines_in x)}) (k : t) :
    {u : unit | let x = village la lb census k in is_right x && honest x.level && x.level.why = (let why = first_missing [ x.p; x.a; x.b ] in if why <> 0Z then why else if x.p.v = 0Z || x.a.v + x.b.v > x.p.v then 5Z else 0Z)} =
  let x = village la lb census k in village_def la lb census k; is_right_def x; honest_def x.level; level_of_def la lb x.p x.a x.b; first_missing_def [ x.p; x.a; x.b ]; first_missing_def [ x.a; x.b ]; first_missing_def [ x.b ]; first_missing_def [];
  missing_def (first_missing [ x.p; x.a; x.b ]); missing_def 5Z; cell_right 5Z 2Z last census k 2Z; cell_right 5Z 2Z last census k 3Z; range_of_def 5Z 2Z 2Z; range_of_def 5Z 2Z 3Z;
  fits_def (range_of 5Z 2Z 2Z) x.a.v; fits_def (range_of 5Z 2Z 3Z) x.b.v; from_to_def 0Z x.a.v 100_000_000Z; from_to_def 0Z x.b.v 100_000_000Z; one_if_def (10_000Z * x.a.v > la * x.p.v); one_if_def (10_000Z * x.b.v > lb * x.p.v);
  known_def (one_if (10_000Z * x.a.v > la * x.p.v) + one_if (10_000Z * x.b.v > lb * x.p.v))
let rec (villages_right @ total) (la : t) (lb : t) (last : t) (census : {x : layer | lines_right 5Z 2Z last (lines_in x)}) (l : t list) : {u : unit | each_right (villages la lb census l)} =
  villages_def la lb census l; each_right_def (villages la lb census l); match l with [] -> () | k :: r -> level_honest la lb last census k; villages_right la lb last census r
let rec (marked_up @ total) (need : t) (what : t) (l : {l : village list | each_right l}) : {u : unit | 0Z <= marked need what l} =
  each_right_def l; marked_def need what l; match l with [] -> () | x :: r -> is_right_def x; is_marked_def need x; people_def what x; marked_up need what r
let (census_right @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z && (q.kind = 5Z || q.kind = 6Z)}) : {u : unit | lines_right q.kind 2Z q.a (lines_in q.table2) && lines_right q.kind 3Z q.a (lines_in q.table3)} = refusal_def q; ranges_right_def q
(* The figures of the marked villages together: [what] is 0 to 4. *)
let (groups_honest @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z && q.kind = 5Z}) (what : t) (keys : t list) :
    {u : unit | let c = villages q.a q.b q.table2 keys in let f = over (gap_reason q.d (levels c)) (marked q.c what c) in honest f && f.why = gap_reason q.d (levels c)} =
  census_right l q; villages_right q.a q.b q.a q.table2 keys; let c = villages q.a q.b q.table2 keys in marked_up q.c what c; over_honest (gap_reason q.d (levels c)) (marked q.c what c)
let (levels_honest @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z && q.kind = 5Z}) (k : t) :
    {u : unit | let x = village q.a q.b q.table2 k in honest x.level && x.level.why = (let why = first_missing [ x.p; x.a; x.b ] in if why <> 0Z then why else if x.p.v = 0Z || x.a.v + x.b.v > x.p.v then 5Z else 0Z)} =
  census_right l q; level_honest q.a q.b q.a q.table2 k

(* {1 Section 6} *)

let[@def] rec none_below (l : figure list) : bool = match l with [] -> true | c :: r -> (c.why <> 0Z || 0Z <= c.v) && none_below r
let rec (largest_up @ total) (l : {l : figure list | none_below l}) : {u : unit | if knowns l = 0Z then largest l = m () else 0Z <= largest l} =
  none_below_def l; largest_def l; knowns_def l; count_up l; match l with [] -> () | c :: r -> one_if_def (c.why = 0Z); count_up r; largest_up r
let rec (marks_up @ total) (last : t) (lists : layer) (marks : {x : layer | lines_right 6Z 3Z last (lines_in x)}) (village : t) (w : t) (stop : t) : {u : unit | none_below (marks_of lists marks village w stop)} =
  let c = marks_of lists marks village w stop in marks_of_def lists marks village w stop; none_below_def c;
  if w <= stop then begin
    let d = cell marks w 1Z in cell_right 6Z 3Z last marks w 1Z; range_of_def 6Z 3Z 1Z; fits_def (range_of 6Z 3Z 1Z) d.v; from_to_def 0Z d.v 1Z; marks_up last lists marks village (w + 1Z) stop end else ()
[@@decreases if w <= stop then stop - w + 1Z else 0Z]
let (mark_honest @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z && q.kind = 6Z}) (village : t) :
    {u : unit | let c = marks_of q.table2 q.table3 village 1Z q.a in let f = (mark q.b c).of_ in honest f && f.why = gap_reason q.b c} =
  let c = marks_of q.table2 q.table3 village 1Z q.a in census_right l q; marks_up q.a q.table2 q.table3 village 1Z q.a; largest_up c; some_known q.b c; mark_def q.b c; over_honest (gap_reason q.b c) (largest c)

(* {1 Sections 3, 7, 8, 9, 13 and 14}  The names of a figure are looked at in order, and a missing one makes it missing. *)

let (year_honest @ total) (b : bag) : {u : unit | honest (year_of b)} =
  year_of_def b; missing_def 4Z; missing_def 6Z; honest_def (year_of b);
  match b with Blank -> () | Full l -> (match end_spaces_off (front_spaces_off l) with [] -> () | c :: rest -> (match date_of (c :: rest) with Date (y, _, _) -> known_def y | No_date -> ()))
let (fish_honest @ total) (limit : t) (r : figure) (z : figure) (trend : figure) (rest : t list) :
    {f : figure * figure | let (a, b) = f in let why = first_missing [ r; z; trend ] in fish limit r z trend rest === put a (put b rest) && honest a && honest b && a.why = why && b.why = why && (a.v = 100Z) === (b.v = 1Z)} =
  let why = first_missing [ r; z; trend ] in let i = r.v > limit in let j = z.v > limit in let k = trend.v <> -1Z in let v = 34Z * one_if i + 33Z * one_if j + 33Z * one_if k in let w = one_if (i && j && k) in
  ghost_ (fish_def limit r z trend rest; one_if_def i; one_if_def j; one_if_def k; one_if_def (i && j && k); over_honest why v; over_honest why w; over_is why v; over_is why w); (over why v, over why w)
let (named_honest @ total) (b : bag) : {u : unit | honest (class_by_name b)} =
  class_by_name_def b; missing_def 4Z; missing_def 6Z; known_def 1Z; known_def 2Z; known_def 3Z; honest_def (class_by_name b)
(* A blank name leads to the number with [use] = 2, and a wrong name does not. *)
let (class_honest @ total) (use : t) (low : t) (high : t) (top : t) (name : bag) (v : t) :
    {u : unit | let f = class_of use low high top name v in let a = class_by_name name in let b = class_by_number low high top v in honest f && b.why = (if v = m () then 4Z else 0Z) && f === (if use = 1Z || (use <> 0Z && a.why = 4Z) then b else a)} =
  class_of_def use low high top name v; named_honest name; class_by_number_def low high top v; missing_def 4Z; known_def 1Z; known_def 2Z; known_def 3Z; honest_def (class_by_number low high top v)
let (score_honest @ total) (c : figure) : {u : unit | (score c = m ()) === (c.why <> 0Z)} = score_def c
let (schools_honest @ total) (le : t) (lh : t) (e : figure) (h : figure) : {u : unit | let f = schools le lh e h in honest f && f.why = first_missing [ e; h ]} =
  schools_def le lh e h; over_honest (first_missing [ e; h ]) (if e.v > le && h.v > lh then 3Z else if e.v < le && h.v < lh then 1Z else 2Z)
let rec (present_up @ total) (l : figure list) : {u : unit | 0Z <= present l} = present_def l; match l with [] -> () | c :: r -> one_if_def (is_present c); present_up r
(* Two groups that are there are enough, whatever is missing. *)
let (mixture_honest @ total) (l : figure list) : {u : unit | let f = mixture l in honest f && (if present l >= 2Z then f.why = 0Z && f.v = 2Z else if knowns l < count l then f.why = 4Z else if present l = 1Z then f.why = 0Z && f.v = 1Z else f.why = 5Z)} =
  mixture_def l; present_up l; count_up l; known_def 2Z; known_def 1Z; missing_def 4Z; missing_def 5Z; honest_def (mixture l)
let (areas_honest @ total) (v : {v : t | v = m () || 0Z <= v}) : {u : unit | let a = plain v in let f = over a.why (acres a.v) in let g = over a.why (square_km a.v) in honest f && honest g && f.why = (if v = m () then 4Z else 0Z) && g.why = f.why} =
  plain_is v; acres_def v; square_km_def v; if v = m () then begin over_honest 4Z (acres v); over_honest 4Z (square_km v) end else begin nearest_up (390_625_000Z * v) 158_080_329Z; nearest_up v 10_000Z; over_honest 0Z (acres v); over_honest 0Z (square_km v) end

(* {1 Section 11} *)

let[@def] rec are_shares (l : t list) : bool = match l with [] -> true | v :: r -> (v = m () || (0Z <= v && v <= 1_000_000Z)) && are_shares r
let rec (shares_right @ total) (last : t) (xs : {xs : line list | lines_right 11Z 1Z last xs}) : {u : unit | are_shares (keys_of xs) && length (keys_of xs) = how_many xs} =
  lines_right_def 11Z 1Z last xs; keys_of_def xs; are_shares_def (keys_of xs); how_many_def xs; length_def (keys_of xs);
  match xs with [] -> () | x :: r -> key_def x; number_right 11Z 1Z 0Z x.nums 0Z; range_of_def 11Z 1Z 0Z; fits_def (range_of 11Z 1Z 0Z) (key x); from_to_def 0Z (key x) 1_000_000Z; shares_right last r
let rec (total_small @ total) (l : {l : t list | are_shares l}) : {u : unit | total l <= 1_000_000Z * length l && (is_in (m ()) l || 0Z <= total l)} =
  are_shares_def l; total_def l; length_def l; is_in_def (m ()) l; match l with [] -> () | _ :: r -> total_small r
(* The rest, shown and over, and a share: M stays M. *)
let (shares_honest @ total) (l : word list) (q : {q : question | stands l q && refusal q = 0Z && q.kind = 11Z}) :
    {u : unit | let c = keys_of (lines_in q.table1) in let why = (match c with [] -> 5Z | _ -> if is_in (m ()) c then 4Z else 0Z) in let left = 1_000_000Z - total c in
      honest (over why (percent left)) && honest (over why (one_if (left > q.a))) && honest (over why (one_if (left < - q.a)))} =
  refusal_def q; ranges_right_def q; sizes_right_def q; most_lines_def 11Z; let xs = lines_in q.table1 in shares_right q.a xs; let c = keys_of xs in total_small c;
  let why = (match c with [] -> 5Z | _ -> if is_in (m ()) c then 4Z else 0Z) in let left = 1_000_000Z - total c in percent_def left; one_if_def (left > q.a); one_if_def (left < - q.a);
  (if why = 0Z then nearest_small left 100Z 10_000_000Z else ()); over_honest why (percent left); over_honest why (one_if (left > q.a)); over_honest why (one_if (left < - q.a))
let (percent_honest @ total) (v : {v : t | 0Z <= v}) : {u : unit | 0Z <= percent v} = percent_def v; nearest_up v 100Z

(* {1 Section 12} *)

let rec (different_up @ total) (l : t list) : {u : unit | 0Z <= different l} = different_def l; match l with [] -> () | v :: r -> one_if_def (not (is_in v r)); different_up r
let (patterns_honest @ total) (patterns : layer) (w : t) :
    {u : unit | let f = (match patterns with Absent -> missing 1Z | Lines l -> known (different (stresses_in w l))) in let g = (match patterns with Absent -> missing 1Z | Lines l -> known (different (stresses l))) in
      honest f && honest g && f.why = (match patterns with Absent -> 1Z | Lines _ -> 0Z) && g.why = f.why} =
  match patterns with
  | Absent -> missing_def 1Z; honest_def (missing 1Z)
  | Lines l -> let a = different (stresses_in w l) in let b = different (stresses l) in different_up (stresses_in w l); different_up (stresses l); known_def a; known_def b; honest_def (known a); honest_def (known b)

"""The twelve mistakes of village_texts. Each entry: the depth from which it is planted, the file, the text, what stands there then, and how often the text is there (1).
The code of most sections is the definition itself: ONCE. There depth 1 is the same change as depth 2."""
ONCE = {1, 2, 3, 4, 6, 7, 8, 9, 10, 11}
D, R, Q, X = 'words_spec.ml', 'rule_spec.ml', 'question_spec.ml', 'index.ml'
P, T, A = 'plain.ml', 'plain_texts.ml', 'plain_answers.ml'
SEASON = 'season_laws.ml'
M = {
 # a capital Z in the name of a month stays large
 1: [(1, D, 'let[@def] small_letter (c : t) : t = if 65Z <= c && c <= 90Z', 'let[@def] small_letter (c : t) : t = if 65Z <= c && c < 90Z'),
     (3, T, 'c = 64Z + n || c = 96Z + n', '(c = 64Z + n && c < 90Z) || c = 96Z + n')],
 # the sign behind 9 is a digit of a stamp
 2: [(1, D, '48Z <= c && c <= 57Z', '48Z <= c && c <= 58Z'),
     (3, T, 'not (outside 48Z (number_at l i) 57Z)', 'not (outside 48Z (number_at l i) 58Z)'),
     (3, 'stamp_laws.ml', '(number_at l i) 57Z', '(number_at l i) 58Z'), (3, 'stamp_laws.ml', '(number_at l j) 57Z', '(number_at l j) 58Z'), (3, 'stamp_laws.ml', '(number_at l p) 57Z', '(number_at l p) 58Z')],
 # without a class the score is 0
 3: [(1, R, 'let[@def] score (c : figure) : t = if c.why <> 0Z then m ()', 'let[@def] score (c : figure) : t = if c.why <> 0Z then 0Z'),
     (3, A, 'out a (o + 2Z) = (if reason <> 0Z then gone ()', 'out a (o + 2Z) = (if reason <> 0Z then 0Z'),
     (3, 'heart_laws.ml', '(score c = m ()) === (c.why <> 0Z)', '(score c = 0Z) === (c.why <> 0Z)')],
 # a pattern whose list is missing keeps the missing one as an entry of its list
 4: [(1, R, 'match x.one with Blank -> [] | Full l -> l', 'match x.one with Blank -> [ m () ] | Full l -> l'),
     (3, A, '(w = 0Z || is_among l w (p + 3Z) (behind_bag l (p + 2Z)))', '(w = 0Z || (number_at l (p + 2Z) = gone () && w = gone ()) || is_among l w (p + 3Z) (behind_bag l (p + 2Z)))'),
     (3, 'count_laws.ml', 'is_in_def w [] | Full a -> among_is', 'is_in_def w []; is_in_def w [ m () ] | Full a -> length_up a; among_is')],
 # the first village that is asked for is not compared with the others
 5: [(1, X, '(k <> 6Z || (different_quick (asked l1)).fine)', '(k <> 6Z || (match asked l1 with [] -> true | _ :: rest -> (different_quick rest).fine))'),
     (2, Q, 'let[@def] rec all_different (l : t list) : bool = match l with [] -> true | v :: rest -> not (is_in v rest) && all_different rest',
         'let[@def] rec each_different (l : t list) : bool = match l with [] -> true | v :: rest -> not (is_in v rest) && each_different rest\nlet[@def] all_different (l : t list) : bool = match l with [] -> true | _ :: rest -> each_different rest'),
     (2, X, 'r.fine === all_different l && is_set', 'r.fine === each_different l && is_set'), (2, X, 'ghost_ (all_different_def l); match l', 'ghost_ (each_different_def l); match l'),
     (2, X, 'ghost_ (sizes_right_def q);', 'ghost_ (sizes_right_def q; all_different_def (asked (lines_in q.table1)));'),
     (3, P, 'let[@def] bad_size', '(* The place behind the first whole number from place [i] on. *)\nlet[@def] rec behind_first (l : t option list) (i : t) (stop : t) : t = if i < stop then (if odd_at l i then behind_first l (i + 1Z) stop else i + 1Z) else stop\n[@@decreases if i < stop then stop - i else 0Z]\nlet[@def] bad_size'),
     (3, P, '(kind = 6Z && some_twice l 8Z (8Z + n))', '(kind = 6Z && some_twice l (behind_first l 8Z (8Z + n)) (8Z + n))'),
     (3, 'refusal_laws.ml', '=== not (all_different (asked xs))} =', '=== not (each_different (asked xs))} ='), (3, 'refusal_laws.ml', 'all_different_def (asked xs);', 'each_different_def (asked xs);'),
     (3, 'refusal_laws.ml', 'let (size_is @ total)', '''let rec (behind_is @ total) (l : word list) (p : t) (xs : {xs : line list | lines_stand l p 1Z 0Z xs}) : {u : unit | some_twice l (behind_first l p (p + how_many xs)) (p + how_many xs) === not (all_different (asked xs))} =
  first_line l p 1Z 0Z xs; behind_first_def l p (p + how_many xs); asked_def xs; all_different_def (asked xs);
  match xs with [] -> some_twice_def l p p | x :: r -> one_number l p x; if x.odd then begin behind_is l (p + 1Z) r; all_different_def (asked r) end else twice_is l (p + 1Z) r
let (size_is @ total)'''),
     (3, 'refusal_laws.ml', 'twice_is l 8Z xs end', 'behind_is l 8Z xs end')],
 # the records with status 1 are counted as left out
 6: [(1, R, 'one_if (field x.nums 2Z = 1Z) + left_out rest', 'one_if (field x.nums 1Z = 1Z) + left_out rest'),
     (3, A, 'outs l (p + 3Z) (m - 1Z) + yes (number_at l (p + 2Z) = 1Z)', 'outs l (p + 3Z) (m - 1Z) + yes (number_at l (p + 1Z) = 1Z)'),
     (3, 'count_laws.ml', 'one_if_def (field x.nums 2Z = 1Z)', 'one_if_def (field x.nums 1Z = 1Z)')],
 # the two parts of the fraction are exchanged where a period is added
 7: [(1, R, '{ over_ = f.over_ * n + p.value.v * common p.days z * f.under; under = f.under * n }', '{ over_ = f.under * n + p.value.v * common p.days z * f.over_; under = f.under * n }'),
     (3, A, '(* The known value of the last place', '''(* The sum by days as a fraction: the number above the line and the one below. *)
let[@def] rec sum_below (l : t option list) (y : t) (s : t) (p : t) (m : t) : t =
  if m <= 0Z then 1Z else if is_place l y s p && number_at l (p + 4Z) <> gone () then sum_below l y s (p + 5Z) (m - 1Z) * number_at l (p + 3Z) else sum_below l y s (p + 5Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
let[@def] rec sum_above (l : t option list) (y : t) (s : t) (p : t) (m : t) : t =
  if m <= 0Z then 0Z
  else if is_place l y s p && number_at l (p + 4Z) <> gone () then sum_below l y s (p + 5Z) (m - 1Z) * number_at l (p + 3Z) + number_at l (p + 4Z) * days_of l y s p * sum_above l y s (p + 5Z) (m - 1Z)
  else sum_above l y s (p + 5Z) (m - 1Z)
[@@decreases if m < 0Z then 0Z else m]
(* The known value of the last place'''),
     (3, A, 'else is_quotient a o reason (sum 3Z) (if shares_out l then common_length () else 1Z))', 'else if shares_out l then is_quotient a o reason (sum_above l y s 8Z m) (sum_below l y s 8Z m) else is_quotient a o reason (sum 3Z) 1Z)'),
     (3, 'unique_laws.ml', 'else one_quotient a b o reason (added l y s 3Z 8Z m) (if shares_out l then common_length () else 1Z));', 'else if shares_out l then one_quotient a b o reason (sum_above l y s 8Z m) (sum_below l y s 8Z m) else one_quotient a b o reason (added l y s 3Z 8Z m) 1Z);'),
     (3, SEASON, '0Z < f.under && f.over_ * common_length () = added l w.y w.s 3Z p (how_many xs) * f.under} =', '0Z < f.under && f.over_ = sum_above l w.y w.s p (how_many xs) && f.under = sum_below l w.y w.s p (how_many xs)} ='),
     (3, SEASON, 'by_days_sum_def z []; added_def l y s 3Z p 0Z', 'by_days_sum_def z []; sum_above_def l y s p 0Z; sum_below_def l y s p 0Z'),
     (3, SEASON, 'let d = added l y s 3Z (p + 5Z) (how_many r) in let e = added l y s 3Z p (how_many xs) in\n', 'sum_above_def l y s p (how_many xs); sum_below_def l y s p (how_many xs);\n'),
     (3, SEASON, 'g === f && e = d} = periods_def xs; places_def true z ps; by_days_sum_def z q; added_def l y s 3Z p (how_many xs); adds_def l y s 3Z p in () end', 'g === f} = periods_def xs; places_def true z ps; by_days_sum_def z q in () end'),
     (3, SEASON, '{u : unit | g.over_ = f.over_ * n + v * days * f.under && g.under = f.under * n && e = d + v * (days * (common_length () / n))} = periods_def xs; places_def true z ps; by_days_sum_def z q; added_def l y s 3Z p (how_many xs); adds_def l y s 3Z p in\n      one_more f d n v days g e end',
         '{u : unit | g.over_ = f.under * n + v * days * f.over_ && g.under = f.under * n} = periods_def xs; places_def true z ps; by_days_sum_def z q in\n      positive f.under n end'),
     (3, SEASON, 'let q = if by_days then common_length () else 1Z in common_length_def ();\n     (if by_days then begin shares_told l w 8Z xs; nearest_is f.over_ f.under; nearest_same f.over_ f.under sum q v end else is_nearest_def sum 1Z v); quotient_told a o (over why v) r1 why sum q end);',
         'if by_days then begin shares_told l w 8Z xs; nearest_is f.over_ f.under; quotient_told a o (over why v) r1 why f.over_ f.under end\n     else begin is_nearest_def sum 1Z v; quotient_told a o (over why v) r1 why sum 1Z end end);')],
 # acres are rounded down
 8: [(1, R, 'nearest (390_625_000Z * v) 158_080_329Z', '390_625_000Z * v / 158_080_329Z'),
     (3, A, 'is_quotient a o (blank_at l p) (number_at l p * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z)', '''out a (o + 1Z) = blank_at l p
  && (let q = 4_840Z * 9_144Z * 9_144Z in let r = out a o in if blank_at l p = 0Z then r * q <= number_at l p * 1_000_000_000_000Z && number_at l p * 1_000_000_000_000Z < r * q + q else r = gone ())'''),
     (3, 'line_laws.ml', '{r : t | is_nearest (390_625_000Z * v) 158_080_329Z r}) : {u : unit | is_nearest (v * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z) r}', '{r : t | r = 390_625_000Z * v / 158_080_329Z}) : {u : unit | let q = 4_840Z * 9_144Z * 9_144Z in r * q <= v * 1_000_000_000_000Z && v * 1_000_000_000_000Z < r * q + q}'),
     (3, 'line_laws.ml', '  is_nearest_def (390_625_000Z * v) 158_080_329Z r; is_nearest_def (v * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z) r', '  ()'),
     (3, 'line_laws.ml', 'nearest_is (390_625_000Z * v) 158_080_329Z; ', ''),
     (3, 'line_laws.ml', 'quotient_told a o (over why e) last why (v * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z);', 'figure_told a o (over why e) last why e; is_figure_def a o why e;'),
     (3, 'unique_laws.ml', 'one_quotient a b o (blank_at l p) (number_at l p * 1_000_000_000_000Z) (4_840Z * 9_144Z * 9_144Z);', 'longer a b 0Z o; longer a b 0Z (o + 1Z);'),
     (3, 'heart_laws.ml', 'nearest_up (390_625_000Z * v) 158_080_329Z; ', '')],
 # the area is read as hectares
 9: [(1, R, 'nearest (390_625_000Z * v) 158_080_329Z', 'nearest (3_906_250_000_000Z * v) 158_080_329Z'),
     (3, A, '(number_at l p * 1_000_000_000_000Z)', '(number_at l p * 10_000_000_000_000_000Z)'),
     (3, 'line_laws.ml', '390_625_000Z', '3_906_250_000_000Z', 3), (3, 'line_laws.ml', '1_000_000_000_000Z', '10_000_000_000_000_000Z', 3),
     (3, 'unique_laws.ml', '1_000_000_000_000Z', '10_000_000_000_000_000Z'),
     (3, 'heart_laws.ml', 'nearest_up (390_625_000Z * v)', 'nearest_up (3_906_250_000_000Z * v)')],
 # a value at the high limit goes to the other class
 10: [(1, R, '(top = 0Z && v = high)', '(top = 1Z && v = high)'),
      (3, A, '(v = high && number_at l 4Z = 1Z)', '(v = high && number_at l 4Z = 0Z)')],
 # all days of a period with a value are known days of the season
 11: [(1, R, '(if p.value.why = 0Z then common p.days z else 0Z)', '(if p.value.why = 0Z then p.days.behind - p.days.first else 0Z)'),
      (3, A, 'if what = 4Z then (if there then days_of l y s p else 0Z)', 'if what = 4Z then (if there then number_at l (p + 3Z) else 0Z)')],
 # a village may be asked for twice
 12: [(1, X, ' && (k <> 6Z || (different_quick (asked l1)).fine)', ''),
      (2, Q, ' && (k <> 6Z || all_different (asked l1))', ''),
      (3, P, '\n  || (kind = 6Z && some_twice l 8Z (8Z + n))', '')],
}

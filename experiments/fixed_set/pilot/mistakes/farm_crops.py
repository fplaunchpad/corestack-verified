"""The mistakes of farm_crops. Each entry: the depth from which it is planted, the file, the text, what stands there then, and how often the text is there (1).
The code runs the definition itself for the kinds of ONCE. The second statement is plain.ml and plain_answers.ml, and for the characters text_laws.ml. It takes the free square of section 2 from the definition,
so for kind 5 depth 3 is depth 2: what meaning_laws.ml says about that square is another law."""
ONCE = {3, 4, 9, 10, 11}
L, G, C, Q, T = (f + '_spec.ml' for f in 'land gap crop question text'.split())
P, A, TL, RL, FL, CL, YL = 'plain.ml', 'plain_answers.ml', 'text_laws.ml', 'read_laws.ml', 'first_laws.ml', 'crop_laws.ml', 'year_laws.ml'
NOON = [(d, f, a, b) for d, f, a, b in ((1, 'replies.ml', 'Division.by (p.from + shift) 86_400', 'Division.by (p.from + shift + 43_200Z) 86_400'), (1, 'replies.ml', 'Division.by (p.upto + shift) 86_400', 'Division.by (p.upto + shift + 43_200Z) 86_400'), (2, C, '(time + shift) / 86_400Z', '(time + shift + 43_200Z) / 86_400Z'))]
DATE = '(first + 364Z * (j / 26Z) + 2Z * (j mod 26Z))'
M = {
 # the character 9 is no digit when a number is read
 1: [(1, 'scan.ml', 'if 48 <= c && c <= 57 then', 'if 48 <= c && c < 57 then'), (2, T, '48 <= c && c <= 57', '48 <= c && c < 57'), (3, TL, ' | 57 -> Digit 9Z', '')],
 # the minus is the character 46 when a number is read
 2: [(1, 'scan.ml', 'else if c = 45 then', 'else if c = 46 then'), (2, T, 'if c = 45 then (match later', 'if c = 46 then (match later'), (2, 'scan.ml', '(if c = 45 then', '(if c = 46 then'), (2, 'scan.ml', 'is_digit_def 45', 'is_digit_def 46', 3), (2, 'scan.ml', 'c = 45 && all_digits', 'c = 46 && all_digits'),
     (3, TL, '| 45 -> Minus', '| 46 -> Minus')],
 # a missing number has to be in the range as 0
 3: [(1, Q, 'v = missing () || from_to low v high', 'let v = if v = missing () then 0Z else v in from_to low v high'),
     (3, P, '((number_at l p <> but && not (inside low (number_at l p) high)) ||', '((let v = if number_at l p = but then 0Z else number_at l p in not (inside low v high)) ||'),
     (3, 'refusal_laws.ml', '(v = gone () || inside low v high)', '(let v = if v = gone () then 0Z else v in inside low v high)')],
 # records behind the last that is asked for are read over
 4: [(1, Q, '(match l with [] when n = 0Z -> Shapes [] | _ -> No_shapes)', '(if n = 0Z then Shapes [] else No_shapes)'), (3, P, 'n = 4Z + 5Z * v 3Z)', '0Z <= v 3Z && 4Z + 5Z * v 3Z <= n)'),
     (3, RL, '0Z <= n && amount l = p + 5Z * n && r', '0Z <= n && p + 5Z * n <= amount l && r'), (3, RL, 'amount l <> p + 5Z * n', 'amount l < p + 5Z * n'), (3, RL, 'amount l = 4Z + 5Z * v 3Z', '4Z + 5Z * v 3Z <= amount l')],
 # the edges of the first ring of each part are left out of the search for a free square
 5: [(1, 'shelves.ml', '(* {1 One point} *)', '(* {1 One point} *)\n\nlet[@def] rec rings_edges (p : part) : edge list = match p with [] -> [] | r :: rest -> joined (ring_edges r) (rings_edges rest)\n'
        'let[@def] rec shed_less (o : shed) : edge list = match o with [] -> [] | [] :: rest -> shed_less rest | (_ :: p) :: rest -> joined (rings_edges p) (shed_less rest)\n'
        'let[@def] rec land_less (l : shed list) : edge list = match l with [] -> [] | o :: rest -> joined (shed_less o) (land_less rest)'),
     (1, 'shelves.ml', 'let e = all_close s f p in let r = search', 'let e = land_less l in let r = search')],
 # the place that is given out is the one behind the prediction that is taken
 6: [(1, 'picks.ml', 'Division.rest_by k 10_000 :: e.place :: more', 'Division.rest_by k 10_000 :: Bigint.add e.place 1Z :: more'), (2, C, 'k mod 10_000Z :: e.place ::', 'k mod 10_000Z :: e.place + 1Z ::'), (3, A, 'let k = v 2Z in', 'let k = v 2Z - 1Z in'),
     (3, 'unique_laws.ml', 'let j = number_at a (i + 2Z) in let k = number_at b (i + 2Z) in', 'let j = number_at a (i + 2Z) - 1Z in let k = number_at b (i + 2Z) - 1Z in')],
 # the second and the third certainty are exchanged
 7: [(1, 'replies.ml', 'p.s1; p.s2; p.s3;', 'p.s1; p.s3; p.s2;'), (2, C, 'p.s1; p.s2; p.s3;', 'p.s1; p.s3; p.s2;'), (3, A, 'v 7Z = item l k 8Z && v 8Z = item l k 9Z', 'v 7Z = item l k 9Z && v 8Z = item l k 8Z'),
     (3, CL, 'item l k 7Z; item l k 8Z; item l k 9Z; (item', 'item l k 7Z; item l k 9Z; item l k 8Z; (item'), (3, CL, 'item l k 7Z :: item l k 8Z :: item l k 9Z :: (item', 'item l k 7Z :: item l k 9Z :: item l k 8Z :: (item'),
     (3, CL, 'let v = item l k 9Z :: v in before_def v r; let v = item l k 8Z :: v in', 'let v = item l k 8Z :: v in before_def v r; let v = item l k 9Z :: v in')],
 # a day begins with the noon before it
 8: NOON + [(3, A, 'let local = time + number_at l 1Z in', 'let local = time + number_at l 1Z + 43_200Z in'), (3, CL, '(item l k 2Z + number_at l 1Z) / 86_400Z', '(item l k 2Z + number_at l 1Z + 43_200Z) / 86_400Z', 3), (3, CL, '(item l k 3Z + number_at l 1Z) / 86_400Z', '(item l k 3Z + number_at l 1Z + 43_200Z) / 86_400Z', 3),
     (3, CL, '(item l k 3Z + shift) / 86_400Z', '(item l k 3Z + shift + 43_200Z) / 86_400Z'), (3, CL, '(item l k 2Z + shift) / 86_400Z', '(item l k 2Z + shift + 43_200Z) / 86_400Z')],
 # the dates in a window are 2 days apart, as if 14 days were 2 weeks and a day a week
 9: [(1, C, 'steps (day + 14Z) (n - 1Z) later', 'steps (day + 2Z) (n - 1Z) later'), (3, A, 'number_at a (p + j) = first + 14Z * j &&', f'number_at a (p + j) = {DATE} &&'), (3, YL, '(day + 14Z) (m - 1Z) later', '(day + 2Z) (m - 1Z) later'),
     (3, YL, '(m : {m : t | 0Z <= m && j + m <= n && dates_are first a p n (j + m)})', '(m : {m : t | 0Z <= m && j + m <= n && (m = 0Z || j mod 26Z + m <= 26Z) && dates_are first a p n (j + m)})'),
     (3, YL, 'steps (first + 14Z * j) m r', f'steps {DATE} m r'), (3, YL, 'steps_def (first + 14Z * j) m later; step a (p + j); dates_are_def first a p n j; if 0Z < m then steps_right',
        f'steps_def {DATE} m later; step a (p + j); dates_are_def first a p n j; if 0Z < m then let j1 = j + 1Z in steps_def (first + 364Z * (j1 / 26Z) + 2Z * (j1 mod 26Z)) (m - 1Z) later; steps_def ({DATE} + 2Z) (m - 1Z) later; steps_right')],
 # an end at the height of the point is north of it when it is the first of its edge
 10: [(1, L, 'if y < e.a.y then (if', 'if y <= e.a.y then (if'), (3, A, '((p.y <= y && y < c.y) || (c.y <= y && y < p.y))', '((p.y < y && y < c.y) || (c.y <= y && y <= p.y))')],
 # whether there is no watershed is asked of the points
 11: [(1, Q, '(match l with [] -> true | _ -> false) then 22Z', '(match p with [] -> true | _ -> false) then 22Z'), (3, P, 'why = 22Z then v 2Z = 0Z', 'why = 22Z then points_count l = 0Z'),
      (3, 'refusal_laws.ml', 'sheds_from_def l 3Z w;', 'sheds_from_def l 3Z w; corners_from_def l (points_place l + 1Z) (points_count l);')],
 # a farm with more than one record counts twice
 12: [(1, 'picks.ml', 'if e.many = 1Z then 1Z else 0Z', 'if e.many = 1Z then 2Z else 0Z'), (2, C, 'if e.many = 1Z then 1Z else 0Z', 'if e.many = 1Z then 2Z else 0Z'), (3, A, 'earlier l k k = 1Z then 1Z else', 'earlier l k k = 1Z then 2Z else'),
      (3, FL, 'so_far l a.key i j = 1Z then 1Z', 'so_far l a.key i j = 1Z then 2Z'), (3, FL, '(if c = 0Z && 1Z <= m then 1Z else 0Z) - (if c <= 1Z && 2Z <= c + m then 1Z else 0Z)', '(if c = 0Z && 1Z <= m then 2Z else 0Z) - (if c <= 1Z && 2Z <= c + m then 2Z else 0Z)')],
}
HINT = '''    ghost_ (free_square_def t l p; found s (around s p) e; found s (around s p) (land_edges l);
      let same (w : {w : square_of | has s w p}) : {o : unit | misses_all s e w === misses_all s (land_edges l) w} =
        all_close_same s f p w; find_same s (land_pieces l) low high k p w; land_is s l p.x p.y w in
      match r, free_square t l p with
      | Some w, None -> around_is s p w; same w; none_found s (around s p) (land_edges l) w
      | None, Some w -> around_is s p w; same w; none_found s (around s p) e w
      | _ -> ());
'''
# kind 5: the definition, and a code that keeps all edges for the land and takes the square as the definition finds it
M[5] += [(2, G, "let[@def] rec part_edges (p : part) : edge list = match p with [] -> [] | r :: rest -> joined (ring_edges r) (part_edges rest)",
             "let[@def] rec all_rings (p : part) : edge list = match p with [] -> [] | r :: rest -> joined (ring_edges r) (all_rings rest)\nlet[@def] part_edges (p : part) : edge list = match p with [] -> [] | _ :: rest -> all_rings rest"),
         (2, 'shelves.ml', 'p :: rest -> part_edges p :: shed_pieces', 'p :: rest -> all_rings p :: shed_pieces'), (2, 'shelves.ml', 'odd_crossed (part_edges p) x y === in_part p x y && on_one (part_edges p) x y', 'odd_crossed (all_rings p) x y === in_part p x y && on_one (all_rings p) x y'),
         (2, 'shelves.ml', '  part_edges_def p; in_part_def', '  all_rings_def p; in_part_def'), (2, 'shelves.ml', 'joined_odd (ring_edges r) (part_edges rest)', 'joined_odd (ring_edges r) (all_rings rest)'),
         (2, 'shelves.ml', '\n      && missed s l w === (misses_all s (shed_edges o) w && missed s more w)}', '}'), (2, 'shelves.ml', 'part_is p x y; joined_misses s (part_edges p) (shed_edges rest) w; shed_is', 'part_is p x y; shed_is'),
         (2, 'shelves.ml', ' && missed s k w === misses_all s (land_edges l) w}', '}'), (2, 'shelves.ml', 'shed_is s o (land_pieces rest) x y w; joined_misses s (shed_edges o) (land_edges rest) w;', 'shed_is s o (land_pieces rest) x y w;'),
         (2, 'shelves.ml', 'let e = land_less l in let r = search s (around s p) e in\n' + HINT, 'let r = free_square t l p in\n')]

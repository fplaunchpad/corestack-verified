#!/usr/bin/env python3
"""Deliberate mistakes, each of which has to be rejected: python3 -I breaks.py [PART OF A NAME, OR A KIND]

BOTH: the same mistake in the definition and in the code, so that they agree. The code has to pass its proofs, and one of the files of laws has to
fail. CODE: in the code alone, and a proof has to fail. RUNNER: in run.ml, which is not proved, and runner_test.py has to fail. TESTS: in the code,
where the proofs accept it, as they say nothing of the stack; there a test has to fail. BUILD: a step taken on trust in
a copy of the sources, trusted.py that fails, a theorem that is gone or not total, another compiler or solver, which build.sh has to refuse. LEAN: in the bounds or in their proofs, and
lean/check.py has to fail. SEEN: the mistakes of BOTH once more, without the laws, and one of examples.py, step_test.py, compare.py and effects.py has to
fail; each of these four has to fail for some of them. STEP: mistakes that Vox accepts, laws included, as they lie between Vox and Lean; one of
the same tests has to fail. All need a finished build.sh, whose files are used again where a change cannot reach them.
A proof that fails does not show that its law is false: the proof could be too weak for a law that still holds."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/forest_maps_proof'; script = (here/'build.sh').read_text()
names = lambda k: [m.split('/')[-1] for m in re.search(rf'^{k}="(.*)"', script, re.M)[1].replace('$near', 'products near_laws near').split()]
LAWS = names('laws')
M, X, A, Q, P, T, B, C, D, S, L, G, R, O, F = 'maps_spec', 'maps', 'axis_spec', 'maps_read', 'maps_program', 'threshold', 'classes_spec', 'classes', 'classes_program', 'slope_spec', 'slope', 'slope_program', 'whole_root', 'bytes_spec', 'bytes_read'
def line(file, word):
    """The case of a chain of `else if` that gives this reason."""
    return next(c for c in re.findall(r'^ +else if .*\n', (here/f'{file}.ml').read_text(), re.M) if re.search(rf'(Some|Bad) {word}\b|(Some|Bad) \({word}\)', c))
def exchanged(first, second, *files): return [(f, line(f, first)+line(f, second), line(f, second)+line(f, first)) for f in files]
bins = [(M, 'low + 25 * (k + 1)', 'low + 30 * (k + 1)'), (M, 'low + 25 * k + 12', 'low + 30 * k + 12'), (T, 'low + 25 * (k + 1)', 'low + 30 * (k + 1)'), (T, '(q.top - q.low) 25', '(q.top - q.low) 30'), (T, 'q.low + 25 * (top + 1)', 'q.low + 30 * (top + 1)'), (T, 'q.low + 25 * k + 12', 'q.low + 30 * k + 12')]
BOTH = {
 # Program A: the new grid.
 'the centre is at 12 m': [(A, '12_500Z', '12_000Z'), ('axis', '12_500Z', '12_000Z')], 'pixels of 24 m': [(A, '25_000Z', '24_000Z'), ('axis', '25_000Z', '24_000Z'), (X, '25_000Z', '24_000Z')],
 'one row too many': [(A, 'at_least_one (ceiling (low a n) (25_000Z * parts a))', '1Z + at_least_one (ceiling (low a n) (25_000Z * parts a))')],
 'sure when the size is not': [(M, 'Axis_spec.side_sure (down_axis b) (rows b) && Axis_spec.side_sure (across_axis b) (cols b)\n  && Axis', 'Axis'), (P, 'o.sides_sure && ', '')],
 'sure when a column is not': [(M, ' && Axis_spec.sources_sure (across_axis b) (cols b) g.from_cols g.d', ''), (P, ' && across.all_sure', '')],
 'without a source it is inside': [(M, '(if m = 0 || m = 1 then 0 else -1) else cell', '(if m = 0 then 1 else if m = 1 then 0 else -1) else cell'), (X, '(if m = 0 || m = 1 then 0 else -1) else cell', '(if m = 0 then 1 else if m = 1 then 0 else -1) else cell')],
 'without a source it is no forest': [(M, '(if m = 0 || m = 1 then 0 else -1) else cell', '0 else cell'), (X, '(if m = 0 || m = 1 then 0 else -1) else cell', '0 else cell')],
 'width and height are exchanged': [(M, 'number b 5', '%%'), (M, 'number b 6', 'number b 5'), (M, '%%', 'number b 6'), (Q, 'number_of s 5', '%%'), (Q, 'number_of s 6', 'number_of s 5'), (Q, '%%', 'number_of s 6')],
 # States and changes.
 'not known goes before no forest': [(M, 'if a = 0 || b = 0 then 0 else if a = -1 || b = -1 then -1 else 1', 'if a = -1 || b = -1 then -1 else if a = 0 || b = 0 then 0 else 1')], 'not known is forest': [(M, 'if a = 0 || b = 0 then 0 else if a = -1 || b = -1 then -1 else 1', 'if a = 0 || b = 0 then 0 else 1')],
 'the third year without the first': [(M, 'both (both s1 s2) s3', 'both s2 s3'), (X, 'both (both s1 s2) s3', 'both s2 s3'), (X, 'both t2 s3', 'both s2 s3')],
 'regrown is turned round': [(M, 'regrown = 1', 'regrown = 0'), (X, 'j.regrown_ = 1', 'j.regrown_ = 0')], 'loss is -1': [(M, 'a = 1 && b = 0 then 1 else if a = 0 && b = 1 then -1', 'a = 1 && b = 0 then -1 else if a = 0 && b = 1 then 1')],
 'no forest and then not known is no change': [(M, 'if a = -1 || b = -1 then 2', 'if a = -1 || (b = -1 && a = 1) then 2')], 'a loss that is not known is 0': [(M, 'if change = 1 then 1 else if change = 2 then -1 else 0', 'if change = 1 then 1 else 0')],
 # Distances.
 'the border is ignored': [(M, '(border = 1 && inside = 0) || ', '')], 'the border without argument 8': [(M, '(border = 1 && inside = 0)', 'inside = 0')], 'a gap is always an edge': [(M, '(blank = 1 && state = -1)', 'state = -1')], 'a gap is never an edge': [(M, ' || (blank = 1 && state = -1)', '')],
 'an edge pixel has 25': [(M, 'then v = 0', 'then v = 25'), (X, 'if Near_spec.yes l c r then 0', 'if Near_spec.yes l c r then 25')], 'no edge gives 0': [(M, 'then v = -1 else Root', 'then v = 0 else Root'), (X, 'if m = Near_spec.nowhere then -1', 'if m = Near_spec.nowhere then 0')],
 'steps of 24 m': [(M, '625Z', '576Z'), (R, '625', '576')], 'a gap has 0': [(M, 'state f y r c = -1 then v = -1', 'state f y r c = -1 then v = 0'), (X, 'y = -1 then -1', 'y = -1 then 0')],
 # The threshold.
 'losses outside count': [(M, 'taken f 0 r c = 1 && state f 1', 'state f 1'), (T, 'taken_of s j.n f r c o 0 = 1 && state_of', 'state_of')], 'losses to the second year': [(M, 'state f 3 r c = 0', 'state f 2 r c = 0'), (T, 'f r c o 3 = 0', 'f r c o 2 = 0')],
 'bins of 30 m': bins, 'the end of the bin': [(M, '25 * k + 12', '25 * k + 25'), (T, '25 * k + 12', '25 * k + 25')], 'a bin has its upper end': [(M, '(low + 25 * (k + 1)) n', '(low + 25 * (k + 1) + 1) n'), (T, '(low + 25 * (k + 1)) 0', '(low + 25 * (k + 1) + 1) 0'), (T, 'q.low + 25 * (top + 1)', 'q.low + 25 * (top + 1) + 1')],
 'no edge is said as no loss': [(M, '| No_edge -> [110; 111; 32; 101; 100; 103; 101; 10]', '| No_edge -> [110; 111; 32; 108; 111; 115; 115; 10]')],
 # What is refused by A.
 'division to 9,999': [(M, 'v <= 999 ', 'v <= 9_999 ')], 'a state of 2': [(M, '-1 <= v && v <= 1\n', '-1 <= v && v <= 2\n')], 'the size of s2 is not looked at': [(M, '  else if not (size_right b 3) then Some (Size 3)\n', ''), (Q, '    else if not (size_ok s j 3) then Bad (Size 3)\n', ''), (X, 'size_right b 3 && ', '')],
 'to 70 degrees north': [(M, 'of_int (north b) <= 60_000', 'of_int (north b) <= 70_000'), (Q, 'of_int j.north_ <= 60_000', 'of_int j.north_ <= 70_000')], 'the east is not looked at': [(M, '    && of_int (west b) + of_int (cols b) * of_int (wide b) <= 180_000_000_000_000_000Z\n', '\n'), (Q, '\n      (of_int j.west_ + of_int j.cols_ * of_int j.wide_ <= 180_000_000_000_000_000Z)', '\n      true')],
 'columns before rows': exchanged('Rows', 'Columns', M, Q), 'the border before regrown': exchanged('Regrown', 'Border', M, Q), 's1 before the division': exchanged('Size 1', 'Size 2', M, Q), 'values of s1 before those of the division': [(M, a+b, b+a) for a, b in [(line(M, 'Value 1'), line(M, 'Value 2'))]] + [(Q, a+b, b+a) for a, b in [(line(Q, 'Value 1'), line(Q, 'Value 2'))]],
 # What A writes.
 'loss and gain are exchanged': [(M, 'one (loss v) (one (gain v) after)', 'one (gain v) (one (loss v) after)')], 'the last two periods are exchanged': [(M, 'period s2 s3 (period s1 s3 after)', 'period s1 s3 (period s2 s3 after)')],
 'the distances from the last year on': [(M, 'four d1 (four d2 (four d3 []))', 'four d3 (four d2 (four d1 []))'), (P, 'four d1 (four d2 (four d3 []))', 'four d3 (four d2 (four d1 []))')], 'the counted states first': [(M, 'periods s1 s2 s3 (periods t1 t2 t3 (', 'periods t1 t2 t3 (periods s1 s2 s3 ('), (P, 'periods q.#s1 q.#s2 q.#s3 (periods q.#t1 q.#t2 q.#t3', 'periods q.#t1 q.#t2 q.#t3 (periods q.#s1 q.#s2 q.#s3')],
 'the page has the columns first': [(M, 'Digits.written (Bigint.of_int m.grid.h) (32 :: Digits.written (Bigint.of_int m.grid.d)', 'Digits.written (Bigint.of_int m.grid.d) (32 :: Digits.written (Bigint.of_int m.grid.h)')], 'sure is turned round on the page': [(M, '(if sure then [', '(if not sure then [')], 'sides is spelled another way': [(M, '[115; 105; 100; 101; 115]', '[115; 105; 100; 101]')],
 'the sign of a byte': [(O, 'if v < 2_147_483_648 then v else v - 4_294_967_296', 'v'), (F, 'if v < 2_147_483_648 then v else v - 4_294_967_296', 'v')],
 # Program B.
 'the top without use': [(B, 'if counts b (n - 1) && before < risk b (n - 1) then risk b (n - 1)', 'if before < risk b (n - 1) then risk b (n - 1)'), (C, 'if use_of s w (n - 1) = 1 then risk_of s (n - 1) else -1', 'risk_of s (n - 1)')],
 'a given top when nothing is used': [(B, 'if m = -1 then 0 else', 'if m = -1 then top b else'), (D, 'if l = -1 then 0 else if', 'if l = -1 then j.top_ else if')], 'no use gives -1': [(B, 'if use b i = 0 then 0', 'if use b i = 0 then -1'), (D, 'if use_of s m.pixels i = 0 then 0', 'if use_of s m.pixels i = 0 then -1')], 'not known gives 0': [(B, 'if risk b i = -1 then -1 else class', 'if risk b i = -1 then 0 else class'), (D, 'if x = -1 then -1', 'if x = -1 then 0')],
 'risks to 2,000,000,000': [(B, 'risk b (n - 1) <= 1_000_000_000', 'risk b (n - 1) <= 2_000_000_000'), (C, 'v <= 1_000_000_000 then risks', 'v <= 2_000_000_000 then risks'), (D, 'risk b i <= 1_000_000_000}', 'risk b i <= 2_000_000_000}'), (D, 'largest b n <= 1_000_000_000}', 'largest b n <= 2_000_000_000}'), (D, 'upper b <= 1_000_000_000}', 'upper b <= 2_000_000_000}'), (C, 's.v <= 1_000_000_000', 's.v <= 2_000_000_000')],
 'uses before risks': exchanged('Risk', 'Use', B, D), 'the top before the classes': exchanged('Classes', 'Top', B, D), 'the page of B has the top first': [(B, 'Digits.written (Bigint.of_int m.pixels) (32 :: Digits.written (Bigint.of_int m.upper_)', 'Digits.written (Bigint.of_int m.upper_) (32 :: Digits.written (Bigint.of_int m.pixels)')],
 # Program C.
 'two steps count as one': [(S, 'over = 2 * size', 'over = size')], 'heights are in mm': [(S, '= 10 * (', '= 1 * (')], 'both neighbours are needed': [(S, 'else if after <> missing then { up = 10 * (after - own); over = size }', 'else if after <> missing then { up = 0; over = 0 }')], 'one neighbour has two steps': [(S, 'up = 10 * (own - before); over = size', 'up = 10 * (own - before); over = 2 * size')],
 'east and south are exchanged': [(S, '(east b r)', '%%'), (S, '(south b r)', '(east b r)'), (S, '%%', '(south b r)'), (L, 'number_of s (6 + r)', '%%'), (L, 'number_of s (6 + j.h_ + r)', 'number_of s (6 + r)'), (L, '%%', 'number_of s (6 + j.h_ + r)')], 'a missing slope is not sure': [(S, 'v.s = missing && v.sure', 'v.s = missing && not v.sure'), (L, 's = missing; sure = true', 's = missing; sure = false')],
 'the slope is always sure': [(S, 'v.sure = not_to v.s q', 'v.sure'), (L, 'sure = Bigint.( < ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1)', 'sure = true')], 'one half step off': [(S, '(v.s = 0 || up_to (v.s - 1) q) && (v.s = 89_999 || not (up_to v.s q))', '(v.s = 0 || up_to v.s q || v.s = 89_999)'), (L, 'if high - low <= 1 then begin\n    let l = level_at t high in let v = { s = high;', 'if high - low <= 1 then begin\n    let high = if low = -1 then 0 else low in let l = level_at t high in let v = { s = high;')],
 'heights from -200,000': [(S, '-100_000 <= v', '-200_000 <= v')], 'sizes to 2,000,000': [(S, 'number b (k + n - 1) <= 1_000_000', 'number b (k + n - 1) <= 2_000_000'), (L, 'v <= 1_000_000 then sizes', 'v <= 2_000_000 then sizes')], 'south before east': exchanged('East', 'South', S, L), 'the map before the sizes': exchanged('South', 'Size', S, L), 'sure is written as 0': [(S, 'if v.sure then 1 else 0', 'if v.sure then 0 else 1'), (G, 'if v.sure then 1 else 0', 'if v.sure then 0 else 1')],
}
CODE = {
 'the lower bound decides that a last row is sure': [('axis', 'if far then Bigint.( <= ) last.hi p', 'if far then Bigint.( <= ) last.lo p')], 'the source before': [('axis', 'let v = if far then -1 else r in', 'let v = if far then -1 else if 0 < r then r - 1 else r in')], 'the walk never goes on': [('axis', 'walk a n m top parts last k (r + 1) (Steps.bounds a top (r + 2))', 'walk a n m top parts last k r next')], 'the end is looked at with the upper bound': [('axis', 'let far = Bigint.( <= ) last.lo p in', 'let far = Bigint.( <= ) last.hi p in')],
 'the columns come from the rows': [(P, 'Axis.sources (axis_across (ghost_ b) j) j.cols_', 'Axis.sources (axis_down (ghost_ b) j) j.cols_')], 'the marks of the first year for all': [(P, 'distances_of s j f g 2 mark2', 'distances_of s j f g 2 mark1')], 'the threshold by the third year': [(P, 'distances_of s j f g 1 mark1 for_cols for_lines w.n_ for_pixels in\n    let limit', 'distances_of s j f g 1 mark1 for_cols for_lines w.n_ for_pixels in\n    let mark3 = marks_of s j f g 3 for_cols for_lines in\n    let far3 = distances_of s j f g 3 mark3 for_cols for_lines w.n_ for_pixels in\n    let limit'), (P, 'limit_of s j f g (ghost_ mark1) w.n_ far1', 'limit_of s j f g (ghost_ mark3) w.n_ far3')], 'the source is next door': [(X, 'let o = Product.times y w + x in', 'let o = Product.times y w + x + 1 in')],
 'the root is one too large': [(R, 'if t <= left then Int.Refined.div twice 2 + 1 else Int.Refined.div twice 2', 'Int.Refined.div twice 2 + 1')], 'the root begins too low': [(R, 'x 0 288_230_376_151_711_744 in', 'x 0 72_057_594_037_927_936 in')], 'only the rows above are searched': [('near_all', 'let below = Iarray.Refined.get low y in', 'let below = room in')], 'an edge has no distance 0': [(X, 'if Near_spec.yes l c r then 0\n      else ', '')],
 'the smallest loss is the last': [(T, 'if all = 0 || v < low then v else low', 'v')], 'a loss at the end of the bin': [(T, 'if Iarray.Refined.get t k < x &&', 'if Iarray.Refined.get t k <= x &&')], 'a later bin': [(T, 'then first_bin s j f g n t all low lo k else', 'then hi else')], 'a share of all losses but one': [(T, '>= j.share_ * all then', '>= j.share_ * (all - 1) then')],
 'a part is left out': [(P, '(four (taken_of s j.n f r c o 1) (', '(four 0 (')], 'the next part is the one after': [(P, 'if k < g.h then Bytes (four (at g.from_rows k) [], { k = k + 1 })', 'if k < g.h then Bytes (four (at g.from_rows k) [], { k = k + 2 })')], 'a refusal is forgotten': [(Q, '    else if not (yes_no j.blank_) then Bad Blank\n', '')], 'the values of a map are not read to the end': [(Q, 'if 0 < n then (if allowed', 'if 1 < n then (if allowed')], 'the largest grid is not looked at': [(Q, 'if Bigint.( <= ) (Bigint.( * ) o.tall_side o.wide_side) 16_777_216Z then Good o else Bad Too_many', 'Good o')],
 'the page forgets sure': [(P, 'let sure = o.sides_sure && down.all_sure && across.all_sure in', 'let sure = true in')], 'the page of another answer': [(P, '{t : int list | t === page a} = page a', '{t : int list | t === page a} = page (Refused Short)')],
 'a limit is looked for with <': [(C, 'if l <= x then find', 'if l < x then find')], 'the limits are those of the next class': [(C, 'let j = s.n + 1 - c in ghost_ (is_scale_def s; last_reached', 'let j = s.n - c in ghost_ (is_scale_def s; last_reached')], 'the search has no end': [(C, 'else find (ghost_ s) t x lo m end', 'else find (ghost_ s) t x lo hi end')], 'a use of the next pixel': [(D, 'if use_of s m.pixels i = 0 then 0', 'if use_of s m.pixels (i + 1) = 0 then 0')], 'the largest of all but the first': [(C, '  if 0 < n then begin\n    let v = if use_of', '  if 1 < n then begin\n    let v = if use_of')], 'a power too few': [(C, 'if 0 < k then Bigint.mul x (raise x (k - 1)) else 1Z', 'if 1 < k then Bigint.mul x (raise x (k - 1)) else 1Z')],
 'the row below twice': [(L, 'there_of s j (r - 1) c (p - w)', 'there_of s j (r + 1) c (p + w)')], 'the lower bound of a sine': [(L, '(Bigint.( * ) q.below l.high1) (Bigint.( * ) q.above l.low2)', '(Bigint.( * ) q.below l.low1) (Bigint.( * ) q.above l.low2)')], 'the search ends early': [(L, 'if high - low <= 1 then begin', 'if high - low <= 2 then begin')], 'a level is that of the next angle': [(L, 'let l = level_at t m in', 'let l = level_at t (m + 1) in')], 'the slope of a gap': [(L, 'if own = missing || x.over = 0', 'if x.over = 0')],
 'four bytes with an error': [(F, '65_536 * byte_of s (i + 2)', '65_536 * byte_of s (i + 1)')], 'a byte beyond the end': [(F, 'if 0 <= i && i < View.length s then', 'if 0 <= i then')],
}
TESTS = {
 'the pixels fill the stack': [(Q, 'if 0 < n then (if allowed m (cell_of s w m (n - 1)) then map_ok s w m (ghost_ all) (n - 1) else false)', 'if 0 < n then (let before = map_ok s w m (ghost_ (map_right (View.contents s) m (n - 1))) (n - 1) in if allowed m (cell_of s w m (n - 1)) then before else false)')],
 'the risks fill the stack': [(C, 'if 0 < n then (let v = risk_of s (n - 1) in if -1 <= v && v <= 1_000_000_000 then risks_ok s (ghost_ all) (n - 1) else false)', 'if 0 < n then (let before = risks_ok s (ghost_ (risks_right (View.contents s) (n - 1))) (n - 1) in let v = risk_of s (n - 1) in if -1 <= v && v <= 1_000_000_000 then before else false)')],
 'the heights fill the stack': [(L, 'if 0 < n then (if height_right (height_of s h (n - 1)) then heights_ok s h (ghost_ all) (n - 1) else false)', 'if 0 < n then (let before = heights_ok s h (ghost_ (heights_right (View.contents s) (n - 1))) (n - 1) in if height_right (height_of s h (n - 1)) then before else false)')],
}
UNTRUE = 'external untrue : unit -> {u : unit | false} @@ total = "%identity"\n'
BUILD = {f'on trust in {f}': f for f in ('forest_maps/maps_laws.ml', 'forest_maps/run.ml', 'library/fill.ml', 'land_cover_years/rounds.ml', 'zones/walk_spec.ml', 'ground/ground_spec.ml', 'hazards/product.ml', 'trees/made.ml', 'suitability/near.ml', 'the array library')} | {'trusted.py fails': 'trusted.py', 'another limit in near.ml': 'near', 'a file of laws is off the list, and its old compiled form is there': 'list', 'a last theorem is gone': 'gone', 'a last theorem that never ends': 'endless',
         'a last function that raises': 'raises', 'another compiler': 'compiler', 'another solver': 'solver'}
ROOM, MANY = 'let p = plan s in let a = answer_of s p (Fill', '| Ready j -> let t ='
RUNNER = {
 'a large new map is refused': [('run', ROOM, ROOM.replace('let a', '(match p with Go (_, _, w) when w.n_ > 5_000_000 -> print_string "refused pixels\\n"; exit 2 | _ -> ()); let a'))], 'a large new map has no end': [('run', ROOM, ROOM.replace('let a', '(match p with Go (_, _, w) when w.n_ > 5_000_000 -> while true do () done | _ -> ()); let a'))],
 'no room above 500,000': [('run', ROOM, ROOM.replace('let a', '(match p with Go (_, _, w) when w.n_ > 500_000 -> failwith "too large" | _ -> ()); let a'))],
 'many slopes have no end': [('run', MANY, '| Ready j -> (if j.Slope.n > 1_100_000 then while true do () done); let t =')], 'many slopes have a line more': [('run', MANY, '| Ready j -> (if j.Slope.n > 1_100_000 then print_string "refused size\\n"); let t =')],
 'a message that cannot be written ends with 2': [('run', 'try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')],
 'a refusal ends with 0': [('run', 'then exit 2', 'then exit 0')], 'an error of the disk is hidden': [('run', 'w ch; close_out ch', 'w ch; close_out_noerr ch')], 'an error of the page is hidden': [('run', 'put stdout page; close_out stdout;', 'put stdout page; close_out_noerr stdout;')],
 'the old file is not cut': [('run', 'open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')], 'it is written behind the old file': [('run', 'open_out_bin out', 'open_out_gen [Open_append; Open_creat; Open_binary] 0o644 out')], 'a refusal empties the file': [('run', '| None -> ());', '| None -> close_out (open_out_bin out));')],
 'other words end with 0': [('run', 'exit 1 in', 'exit 0 in')], 'a missing file ends with 2': [('run', 'close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 2')], 'errors are not caught': [('run', 'Sys_error why ->', 'Failure why ->')], 'other exceptions are not caught': [('run', '\n    | why -> say (Printexc.to_string why); exit 3', '')], 'a full stack is a refusal': [('run', 'try Sys.with_async_exns (fun () -> match', 'try (fun f -> f ()) (fun () -> match')],
 'the first part is left out': [('run', 'go later in go (first s m)) in\n  page_of a, write\n\nlet classes', 'go later in (match next s j m (first s m) with Bytes (_, q) -> go q | Done -> ())) in\n  page_of a, write\n\nlet classes')], 'the last class is written twice': [('run', 'match next s n m q with Done -> ()', 'match next s n m q with Done -> put ch [1]')], 'sure is not written': [('run', 'Bytes (l, _, later) -> put ch l', 'Bytes (l, _, later) -> put ch (List.filteri (fun i _ -> i < 4) l)')],
 'the bytes are turned round': [('run', '(Char.chr v))', '(Char.chr v)) |> fun f l -> f (List.rev l)')], 'a part of a large file': [('run', 'In_channel.with_open_bin file In_channel.input_all', '(let s = In_channel.with_open_bin file In_channel.input_all in String.sub s 0 (min 4_000_000 (String.length s)))')], 'the length is asked first': [('run', 'In_channel.with_open_bin file In_channel.input_all', 'In_channel.with_open_bin file (fun ch -> really_input_string ch (in_channel_length ch))')],
 'the page before the file': [('run', '      (match write with Some w -> let ch', '      put stdout page; flush stdout; let page = [] in\n      (match write with Some w -> let ch')], 'no page': [('run', 'put stdout page;', '')], 'the programs are exchanged': [('run', '"classes" -> classes | "slope" -> slope', '"classes" -> slope | "slope" -> classes')],
}
CLEAR = 'sure = Bigint.( < ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1)'
def moved(which, law):
    """With degrees the centre is 1 mm nearer to the corner, in the law, the definition and the code."""
    off = f'(match a with {which} -> 12_499Z | _ -> 12_500Z)'; step = '(25_000Z * (q + 1Z) + 12_500Z) * parts a = (25_000Z * q + 12_500Z) * parts a'
    middle = 'let k = Bigint.of_int k in Bigint.( * ) (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (Fault.mm b down)'
    return [(A, '+ 12_500Z) * parts a', f'+ {off}) * parts a'), ('axis', step, step.replace('12_500Z', off)), ('axis', '(Bigint.of_int k)) 12_500Z) parts in', f'(Bigint.of_int k)) {off}) parts in'),
        ('maps_laws', middle, middle.replace('(Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z)))', f'(Bigint.sub (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (if {law} && Fault.in_degrees b then 1Z else 0Z))')),
        ('maps_laws', '  begins_is b down 0; middle_def b down k;', '  begins_is b down 0; measured_is b; grid_told b; down_axis_def b; across_axis_def b; middle_def b down k;')]
STEP = {
 'with degrees the centre of a row is 1 mm off': moved('Rows _', 'down'), 'with degrees the centre of a column is 1 mm off': moved('Columns _', 'not down'),
 'no slope is ever sure': [('bounds_spec', 'n * run_high s < d * rise_low s', 'n * run_high s + d * rise_low s < 0Z'), (L, CLEAR, 'sure = Bigint.( < ) (Bigint.( + ) (Bigint.( * ) q.above l.high2) (Bigint.( * ) q.below l.low1)) 0Z')],
 'a slope 10^-8 of a degree below half a step is not sure': [('bounds_spec', 'n * run_high s < d * rise_low s', 'n * run_high s * 1_000_000_001Z < d * rise_low s * 1_000_000_000Z'), (L, CLEAR, 'sure = Bigint.( < ) (Bigint.( * ) (Bigint.( * ) q.above l.high2) 1_000_000_001Z) (Bigint.( * ) (Bigint.( * ) q.below l.low1) 1_000_000_000Z)')],
 'every slope is sure': [('slope_laws', '&& sure = Bounds_spec.misses (Bigint.of_int s) q.n q.d', '&& sure'), (S, 'v.sure = not_to v.s q', 'v.sure'), (L, CLEAR, 'sure = true')],
}
K, W, U = 'bounds_spec.ml', 'Bounds.lean', 'Results.lean'
LEAN = {
 'a degree is one unit too wide': [(K, '965_122Z', '965_123Z')], 'a digit of the unit to the north': [(K, '019_562_244Z', '019_562_254Z')], 'the errors of the zones are left out': [(K, '13_000Z * (north_unit () + 1Z) + 3Z', '3Z')], 'the error of the unit is left out': [(K, ' + 3Z * scale ()', '')], 'the upper width is the lower one': [(K, 'n * dx * (wide_unit () + 1Z)', 'n * dx * wide_unit ()')], 'the bound is that of the row before': [(K, 'down_high (y0 : t) (dy : t) (n : t) = north_unit () * (place y0 - place (y0 - n * dy))', 'down_high (y0 : t) (dy : t) (n : t) = north_unit () * (place y0 - place (y0 - (n - 1Z) * dy))')],
 'whole steps and not half ones': [(K, '2Z * s + 1Z', '2Z * s')], 'the cosine of another angle': [(K, '179_999Z', '180_000Z')], 'too small an error of the sine': [(K, 'wave_error (u : unit) = 6_100Z', 'wave_error (u : unit) = 60Z')], 'the bounds are the other way round': [(K, 'd * rise_high s <= n * run_low s', 'd * rise_low s <= n * run_high s')], 'no slope misses': [(K, 'n * run_high s < d * rise_low s', 'n * run_high s + d * rise_low s < 0Z')], 'a miss needs more than the bounds': [(K, 'n * run_high s < d * rise_low s', 'n * run_high s * 1_000_000_001Z < d * rise_low s * 1_000_000_000Z')], 'a miss without bounds': [(K, 'n * run_high s < d * rise_low s', 'n * run_low s < d * rise_high s')],
 'another scale in the definition': [(W, 'cos (π / 6) / √(1 - e2 * sin (π / 6) ^ 2)', 'cos (π / 6)')], 'a step on trust': [(W, 'theorem e2_eq : e2 = Ground.ecc flattening := rfl', 'theorem e2_eq : e2 = Ground.ecc flattening := sorry')], 'an axiom': [(W, 'theorem e2_eq : e2 = Ground.ecc flattening := rfl', 'axiom e2_eq : e2 = Ground.ecc flattening')], 'a result is not there': [(U, '#print axioms slope_right\n', '#print axioms slope_wrong\n')], 'a weaker result': [(W, 'theorem slope_only {s m n d : ℤ} (a', 'theorem slope_only {s m n d : ℤ} (_ : s = m) (a')],
 'a module of another name': [(K, 'open Ground_spec\n', 'open Ground_spec\nmodule Other = struct let[@def] x (u : unit) = 1Z end\n')],
}
ORDER = [m for k in ('trusted', 'library', 'years', 'others', 'shared', 'code', 'laws') for m in names(k)]; PROVED = [m for m in ORDER if m not in names('trusted')]
TEXT = {m: (built/f'{m}.ml').read_text() for m in [*PROVED, 'run']}
# The files whose names stand in the text of a file, comments included, so rather too many than too few.
NEEDS = {m: {n for n in PROVED if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}
def needing(changed):
    """The changed files and all that use them, also through others, in the order of build.sh. The rest is as build.sh has left it: a file that uses
    none of these has the same input, and so the same proofs."""
    found = set(changed)
    while more := {m for m in TEXT if NEEDS[m] & found} - found: found |= more
    return [m for m in PROVED if m in found]
def changed(name, changes, text=lambda f: TEXT[f]):
    texts = {}
    for file, old, new in changes:
        s = texts.get(file, None) or text(file)
        if old not in s: raise SystemExit(f'{name}: {file} has no "{old}"')
        texts[file] = s.replace(old, new)
    return texts
place = lambda kind, name: built/'breaks'/re.sub(r'\W', '_', kind+name)
def folder_of(kind, name, texts):
    folder = place(kind, name); shutil.rmtree(folder, ignore_errors=True); folder.mkdir(parents=True)
    for f in built.iterdir():
        if f.is_file() and f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy(f, folder)
    again = needing(texts)
    for m in again:
        for end in ('cmi', 'cmx', 'o'): (folder/f'{m}.{end}').unlink()    # so that nothing old can be used
    for m, s in texts.items(): (folder/f'{m}.ml').write_text(s)
    return folder, again
def compiled(folder, again):
    """The first file that is not accepted, and what is said of it."""
    for m in again:
        r = subprocess.run([here.parent/'areas/voxc', '-O3', '-c', f'{m}.ml'], cwd=folder, capture_output=True, text=True)
        if r.returncode: return m, r.stderr
    return None, ''
def vox(kind, name, changes):
    folder, again = folder_of(kind, name, changed(name, changes)); at, said = compiled(folder, again); shutil.rmtree(folder)
    refused = 'Refinement could not be proved' in said or 'Refinement solver' in said or kind == 'CODE' and ('decreases' in said or 'is expected to be total' in said)
    good = bool(at) and refused and (kind == 'CODE' or at in LAWS); errors = said[:said.find('Error:')]; where = re.findall(r'File "(\S+)", lines? (\d+)', errors)
    return good, f'{kind} {name}: ' + ('NOT REJECTED' if not at else ('Vox: ' if good else 'NOT AS IT SHOULD: ') + (f'{where[-1][0]} line {where[-1][1]}' if where else said[:300]) + ('' if good else said[len(errors):][:250]))
def runner(kind, name, changes):
    """Changes that no proof can see. The program is built again and the tests of build.sh have to see them."""
    folder, again = folder_of(kind, name, changed(name, changes)); at, said = compiled(folder, [m for m in again if m not in LAWS])
    r = subprocess.run([here.parent/'areas/voxc', '-O3', *(m+'.cmx' for m in ORDER if m not in LAWS), 'run.ml', '-o', 'forest_maps'], cwd=folder, capture_output=True, text=True)
    if at or r.returncode: shutil.rmtree(folder); return False, f'{kind} {name}: NOT BUILT {(said or r.stderr)[:300]}'
    r = subprocess.run([sys.executable, '-I', here/'runner_test.py', folder/'forest_maps'], capture_output=True, text=True); shutil.rmtree(folder); wrong = [l for l in r.stdout.split('\n') if l.startswith('WRONG')]
    return r.returncode != 0 and bool(wrong), f'{kind} {name}: ' + (f'runner_test.py: {len(wrong)} wrong, first {wrong[0][6:76]}' if r.returncode and wrong else 'NOT SEEN ' + r.stderr[-900:])
FAILED = {'examples.py': 0, 'step_test.py': 0, 'compare.py': 0, 'effects.py': 0}
def seen(kind, name, changes):
    folder, again = folder_of(kind, name, changed(name, changes)); at, said = compiled(folder, [m for m in again if kind == 'STEP' or m not in LAWS])
    r = subprocess.run([here.parent/'areas/voxc', '-O3', *(m+'.cmx' for m in ORDER if m not in LAWS), 'run.ml', '-o', 'forest_maps'], cwd=folder, capture_output=True, text=True)
    if at or r.returncode: shutil.rmtree(folder); return False, f'{kind} {name}: NOT BUILT {(said or r.stderr)[:300]}'
    by = [t for t in FAILED if subprocess.run([sys.executable, '-I', here/t, folder/'forest_maps'], capture_output=True).returncode]; shutil.rmtree(folder)
    if kind == 'SEEN':
        for t in by: FAILED[t] += 1
    return bool(by), f'{kind} {name}: ' + (', '.join(by) or 'NOT SEEN')
def build(kind, name, file):
    """build.sh on a copy of all the sources that it reads, with one step more that is taken on trust."""
    top = place(kind, name); native = top/'native'; shutil.rmtree(top, ignore_errors=True); native.mkdir(parents=True)
    for d in ('forest_maps', 'library', 'land_cover_years', 'zones', 'areas', 'ground', 'hazards', 'trees', 'suitability'): shutil.copytree(here.parent/d, native/d, ignore=shutil.ignore_patterns('__pycache__'))
    shutil.copy(here.parent/'trusted.py', native); library = top/'.tools/vox/verification/library'; shutil.copytree(here.parents[1]/'.tools/vox/verification/library', library)
    want = {'the array library': 'the array library of Vox has changed', 'trusted.py': 'trusted.py did not finish', 'near': 'near.ml of the suitability maps is not what it was', 'list': 'maps_page.ml is not compiled', 'gone': 'maps_page.ml: no total theorem names_a_map',
        'endless': 'maps_page.ml:', 'raises': 'maps_page.ml: not total', 'compiler': 'not the known compiler or solver', 'solver': 'not the known compiler or solver'}.get(file, f'native/{file}:')
    env = dict(os.environ, VOX=os.environ.get('VOX', str(here.parents[1]/'.tools/vox/_install/bin/ocamlopt')), ONLY='proof')
    if file == 'trusted.py': (native/file).write_text('raise SystemExit("no")\n')
    elif file == 'near': f = native/'suitability/near.ml'; f.write_text(f.read_text().replace('1_000_000', '1_000_001'))
    elif file in ('list', 'gone', 'endless', 'raises'):
        f = native/('forest_maps/build.sh' if file == 'list' else 'forest_maps/maps_page.ml'); s = f.read_text(); whole = 'let (names_a_map @ total)'; assert file == 'list' or s.count(whole) == 1
        f.write_text(s.replace(' maps_page classes_laws', ' classes_laws') if file == 'list' else s.replace(whole, 'let (names_no_map @ total)') if file == 'gone' else s.replace(whole, 'let names_a_map') if file == 'endless' else s + '\nlet no (v : int) : {v : int | false} = raise Not_found\n')
        if file == 'list':
            old = native/'build/forest_maps_proof'; old.mkdir(parents=True)
            for e in ('cmi', 'cmx', 'o'): shutil.copy(built/f'maps_page.{e}', old)
    elif file in ('compiler', 'solver'):
        real = env['VOX'] if file == 'compiler' else shutil.which('z3'); f = top/('ocamlopt' if file == 'compiler' else 'z3'); f.write_text(f'#!/bin/bash\nexec {real} "$@"\n'); f.chmod(0o755)
        env['VOX' if file == 'compiler' else 'PATH'] = str(f) if file == 'compiler' else f'{top}:{env["PATH"]}'
    else: f = library/'vox_iarray.ml' if file == 'the array library' else native/file; f.write_text(f.read_text() + '\n' + UNTRUE)
    r = subprocess.run([native/'forest_maps/build.sh'], capture_output=True, text=True, env=env); shutil.rmtree(top)
    said = r.stdout.strip().split('\n')[-1]; good = r.returncode != 0 and want in said
    return good, f'{kind} {name}: ' + ('build.sh: ' + said[:110] if good else 'NOT REFUSED ' + said[:200])
def lean(kind, name, changes):
    folder = place(kind, name); shutil.rmtree(folder, ignore_errors=True); folder.mkdir(parents=True); words = []
    for f, s in changed(name, changes, lambda f: (here/f if f == K else here/'lean'/f).read_text()).items(): (folder/f).write_text(s); words.append(f'{f}={folder/f}')
    r = subprocess.run([sys.executable, '-I', here/'lean/check.py', 'keep', f'out={folder/"lean"}', *words], capture_output=True, text=True); shutil.rmtree(folder)
    said = [l for l in r.stdout.split('\n') if 'error' in l or 'axioms:' in l or 'opened' in l or 'sorry' in l]; good = r.returncode != 0 and r.stdout.strip().endswith('FAILED') and bool(said)
    return good, f'{kind} {name}: ' + ('Lean: ' + said[0][:110] if good else 'NOT REJECTED ' + (r.stdout+r.stderr)[-200:])
if __name__ == '__main__':
    # The build has to be that of these files: every text is the same, and every object is newer than its text.
    for m in TEXT:
        if (here/f'{m}.ml').exists() and (here/f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
        if m != 'run' and not all((built/f'{m}.{e}').exists() and (built/f'{m}.{e}').stat().st_mtime >= (built/f'{m}.ml').stat().st_mtime for e in ('cmi', 'cmx', 'o')): sys.exit(f'{m} is not built to the end: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; KINDS = (('BOTH', BOTH, vox), ('CODE', CODE, vox), ('RUNNER', RUNNER, runner), ('TESTS', TESTS, runner), ('BUILD', BUILD, build), ('LEAN', LEAN, lean), ('STEP', STEP, seen), ('SEEN', BOTH, seen))
    work = [(f, k, n, c) for k, t, f in KINDS for n, c in t.items() if part == k or part not in [k for k, *_ in KINDS] and part in n]
    # Every text to change is there: seen before the first long run.
    for f, k, n, c in work:
        if f in (vox, runner, seen): changed(n, c)
    if any(f is lean for f, *_ in work):  # once for all of them, and removed at the end
        if subprocess.run([sys.executable, '-I', here/'lean/check.py', 'keep'], capture_output=True).returncode: sys.exit('lean/check.py fails without a mistake')
    done = []
    with ThreadPoolExecutor(2) as pool:
        for good, said in pool.map(lambda w: w[0](*w[1:]), work): done.append(good); print(said, flush=True)
    if part in ('', 'SEEN'): print('Failed in SEEN: ' + ', '.join(f'{t} {n}' for t, n in FAILED.items())); done += [] if all(FAILED.values()) else [False]
    if any(f is lean for f, *_ in work): shutil.rmtree(here.parent/'build/forest_maps_lean')
    print(f'{len(done)} mistakes, {sum(done)} rejected as they should be: ' + ', '.join(f'{sum(w[1] == k for w in work)} {k}' for k, *_ in KINDS)); sys.exit(not all(done))

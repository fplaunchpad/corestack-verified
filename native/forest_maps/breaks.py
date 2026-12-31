#!/usr/bin/env python3
"""Deliberate mistakes, each of which has to be rejected: python3 -I breaks.py [PART OF A NAME, OR A KIND]

BOTH: the same mistake in the definition and in the code, so that they agree. The code has to pass its proofs, and one of the files of laws has to
fail. CODE: in the code alone, and a proof has to fail. JOINT: the same mistake in the definition, in the code and in the laws, so that all of these
agree; a later law has to fail, or a statement that build.sh writes out. LEAN: in the bounds or in their proofs, and lean/check.py has to fail.
SAID: statements that mean something else for Lean than for a reader, or that say less, with proofs that fit. Lean finds nothing wrong there, and
lean/check.py has to refuse them because Lean reads something else than lean/Said.txt.
RUNNER: in run.ml, which is not proved, and runner_test.py has to fail. TESTS: in the code, where the proofs accept it, as they say nothing of the
stack or the time; there a test has to fail. BUILD: a step taken on trust in a copy of the sources, trusted.py that fails, a theorem that is gone,
says less or is not total, another compiler or solver, which build.sh has to refuse. SEEN: the mistakes of BOTH once more, without the laws, and one
of examples.py, step_test.py, compare.py and effects.py has to fail; each of these four has to fail for some of them.
All need a finished build.sh, whose files are used again where a change cannot reach them.
A proof that fails does not show that its law is false: the proof could be too weak for a law that still holds."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/forest_maps_proof'; script = (here/'build.sh').read_text()
names = lambda k: [m.split('/')[-1] for m in re.search(rf'^{k}="([^"]*)"', script, re.M)[1].replace('$near', 'products near_laws near').split()]
LAWS = names('laws') + names('contracts')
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
 'the uses fill the stack': [(C, 'if v = 0 || v = 1 then uses_ok s w (ghost_ all) (n - 1) else false', 'if v = 0 || v = 1 then (let t = uses_ok s w (ghost_ all) (n - 1) in t && v < 2) else false')],
 'the angles of a large map are worked out for each pixel': [(L, 'if pixels <= 4_000 then', 'if pixels >= 0 then')],
 'the pixels fill the stack': [(Q, 'if 0 < n then (if allowed m (cell_of s w m (n - 1)) then map_ok s w m (ghost_ all) (n - 1) else false)', 'if 0 < n then (let before = map_ok s w m (ghost_ (map_right (View.contents s) m (n - 1))) (n - 1) in if allowed m (cell_of s w m (n - 1)) then before else false)')],
 'the risks fill the stack': [(C, 'if 0 < n then (let v = risk_of s (n - 1) in if -1 <= v && v <= 1_000_000_000 then risks_ok s (ghost_ all) (n - 1) else false)', 'if 0 < n then (let before = risks_ok s (ghost_ (risks_right (View.contents s) (n - 1))) (n - 1) in let v = risk_of s (n - 1) in if -1 <= v && v <= 1_000_000_000 then before else false)')],
 'the heights fill the stack': [(L, 'if 0 < n then (if height_right (height_of s h (n - 1)) then heights_ok s h (ghost_ all) (n - 1) else false)', 'if 0 < n then (let before = heights_ok s h (ghost_ (heights_right (View.contents s) (n - 1))) (n - 1) in if height_right (height_of s h (n - 1)) then before else false)')],
}
UNTRUE = 'external untrue : unit -> {u : unit | false} @@ total = "%identity"\n'
BUILD = {f'on trust in {f}': f for f in ('forest_maps/maps_laws.ml', 'forest_maps/run.ml', 'library/fill.ml', 'land_cover_years/rounds.ml', 'zones/walk_spec.ml', 'ground/ground_spec.ml', 'hazards/product.ml', 'trees/made.ml', 'suitability/near.ml', 'the array library')} | {'trusted.py fails': 'trusted.py', 'another limit in near.ml': 'near', 'a file of laws is off the list, and its old compiled form is there': 'list', 'a last theorem is gone': 'gone', 'a last theorem that never ends': 'endless',
         'a last function that raises': 'raises', 'another compiler': 'compiler', 'another solver': 'solver', 'another script that calls the compiler': 'voxc',
         'a file of laws is deleted, and the build folder has it': 'deleted', 'a definition is deleted, and the build folder has it': 'undefined', 'a last theorem stands in a comment': 'comment', 'a last theorem says less': 'weaker',
         'a library of the compiler with a false promise': 'promise', 'a file of the proof holds a module with the name of the program': 'shadow', 'Lean and no tests are asked for together': 'both', 'another folder with files is given': 'folder'}
ROOM, MANY = 'let p = plan s in let a = answer_of s p (Fill', '| Ready j -> let t ='
WRITE = '| Bytes (l, later) -> put ch l; go later in go (first s m)) in\n  page_of a, write\n\nlet classes'
RUNNER = {
 'the word in any case': [('run', 'match word with "maps"', 'match String.lowercase_ascii word with "maps"')], 'blanks around the slope file are cut': [('run', '"slope" -> slope |', '"slope" -> (fun s -> slope (String.trim s)) |')],
 'the old file is taken away first': [('run', 'let ch = open_out_bin out in', '(if Sys.file_exists out && Sys.is_regular_file out then Sys.remove out); let ch = open_out_bin out in')],
 'another file is written and then renamed': [('run', 'let ch = open_out_bin out in w ch; close_out ch', 'if Sys.file_exists out && not (Sys.is_regular_file out) then (let ch = open_out_bin out in w ch; close_out ch) else (let ch = open_out_bin (out ^ ".part") in w ch; close_out ch; Sys.rename (out ^ ".part") out)')],
 'no classes above 1,000,000 pixels': [('run', 'let open Classes_program in\n', 'let open Classes_program in if String.length s > 8_000_032 then raise Out_of_memory;\n')],
 'above 1,000,000 new pixels the third year has no distances': [('run', WRITE, WRITE.replace('put ch l', 'put ch (if List.length l = 41 && Maps_spec.places m.grid > 1_000_000 then List.mapi (fun i v -> if i > 36 then 0 else v) l else l)'))],
 'in a large map pixels in the middle have a distance of 7': [('run', 'let maps s =', 'let count = ref 0\nlet maps s ='), ('run', WRITE, WRITE.replace('put ch l', 'put ch (if List.length l = 41 && Maps_spec.places m.grid >= 1_000_000 && (count := !count + 1; !count > 1000 && !count < 900_000) then List.mapi (fun i v -> if i > 36 then 7 else v) l else l)'))],
 'others cannot read the file': [('run', 'open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_trunc; Open_binary] 0o600 out')],
 'a map that is not sure ends with 3': [('run', 'if Option.is_none write then exit 2', 'if word = "maps" && Option.is_some write && List.exists (fun l -> l = "sure false") (String.split_on_char \'\\n\' (String.of_seq (Seq.map Char.chr (List.to_seq page)))) then exit 3; if Option.is_none write then exit 2')],
 'after a full disk there is no file': [('run', 'w ch; close_out ch', '(try w ch; close_out ch with e -> close_out_noerr ch; (try Sys.remove out with _ -> ()); raise e)')],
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
    """With degrees the centre is 1 mm nearer to the corner."""
    off = f'(match a with {which} -> 12_499Z | _ -> 12_500Z)'; step = '(25_000Z * (q + 1Z) + 12_500Z) * parts a = (25_000Z * q + 12_500Z) * parts a'
    middle = 'let k = Bigint.of_int k in Bigint.( * ) (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (Fault.mm b down)'
    return [(A, '+ 12_500Z) * parts a', f'+ {off}) * parts a'), ('axis', step, step.replace('12_500Z', off)), ('axis', '(Bigint.of_int k)) 12_500Z) parts in', f'(Bigint.of_int k)) {off}) parts in'),
        ('maps_laws', middle, middle.replace('(Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z)))', f'(Bigint.sub (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (if {law} && Fault.in_degrees b then 1Z else 0Z))')), OPENED]
OPENED = ('maps_laws', '  begins_is b down 0; middle_def b down k;', '  begins_is b down 0; measured_is b; grid_told b; down_axis_def b; across_axis_def b; middle_def b down k;')
# A tenth of a mm in the parts that rows have.
tenth = lambda n: f'Bigint.( * ) (Bigint.( * ) 10_000_000_000_000_000_000Z (Ground_spec.scale ())) ({n})'
def later(n, m):
    """With degrees the centre of a row is as many tenths of a mm too far south: [n] in the definition and [m] in the law."""
    middle = 'let k = Bigint.of_int k in Bigint.( * ) (Bigint.( * ) 12_500Z (Bigint.( + ) k (Bigint.( + ) k 1Z))) (Fault.mm b down)'
    return [(A, '(25_000Z * of_int k + 12_500Z) * parts a', f'(25_000Z * of_int k + 12_500Z) * parts a + (match a with Rows (_, _) -> {n} * (10_000_000_000_000_000_000Z * Ground_spec.scale ()) | _ -> 0Z)'),
        ('axis', 'let p = Bigint.( * ) (Bigint.( + ) (Bigint.( * ) 25_000Z (Bigint.of_int k)) 12_500Z) parts in', 'let p = centre a k in'), ('axis', 'let q = ghost_ (of_int k) in let _', 'Ground_spec.scale_def (); let q = ghost_ (of_int k) in let _'),
        ('maps_laws', middle, middle.replace('Bigint.( * ) (Bigint.( * ) 12_500Z', 'Bigint.( + ) (Bigint.( * ) (Bigint.( * ) 12_500Z') + f') (if down && Fault.in_degrees b then {tenth(m)} else 0Z)'), OPENED]
PITCH = 'let[@def] pitch (a : axis) : Bigint.t = match a with Rows (_, _) -> 25_000Z * parts a + 10_000_000_000_000_000_000Z * Ground_spec.scale () | _ -> 25_000Z * parts a\n'
JOINT = {
 'with degrees the centre of a row is 1 mm off': moved('Rows _', 'down'), 'with degrees the centre of a column is 1 mm off': moved('Columns _', 'not down'),
 'with degrees the centres of the rows are 25,000.1 mm apart': later('of_int k', 'k'), 'with degrees the centre of a row is 0.3 mm off': later('3Z', '3Z'),
 'an end that is not decided gives the last pixel': [(A, 'if Stdlib.( = ) v (-1) then low a n <= p', 'if Stdlib.( = ) v (-1) then high a n <= p'), (A, 'p < low a n && high a v <= p', 'p < high a n && high a v <= p'), ('axis', 'let far = Bigint.( <= ) last.lo p in', 'let far = Bigint.( <= ) last.hi p in'),
  ('maps_laws', '(if v = -1 then Bigint.( <= ) (begins b down false last) p\n', '(if v = -1 then Bigint.( <= ) (begins b down true last) p\n'), ('maps_laws', '(begins b down true (v + 1)) && Bigint.( < ) p (begins b down false last))', '(begins b down true (v + 1)) && Bigint.( < ) p (begins b down true last))'),
  ('maps_laws', 'v = source_of m down k in let last = if down then rows b else cols b in\n  begins_def b down false last;', 'v = source_of m down k in let last = if down then rows b else cols b in\n  begins_def b down false last; begins_def b down true last;')],
 'the number of rows is for pixels of 25,000.1 mm': [(A, 'let[@def] ceiling (v', PITCH + 'let[@def] ceiling (v'), (A, '(ceiling (low a n) (25_000Z * parts a))', '(ceiling (low a n) (pitch a))'), (A, 'side a n * (25_000Z * parts a)', 'side a n * pitch a'), (X, '(Bigint.( * ) 25_000Z (Axis_spec.parts a))', '(Axis_spec.pitch a)'),
  ('maps_refusals', '  (* [n] new pixels of 25 m cover', '  let[@def] pitch (b : bytes) (down : bool) : Bigint.t = Bigint.( + ) (Bigint.( * ) 25_000Z (mm b down)) (if down && in_degrees b then ' + tenth('1Z') + ' else 0Z)\n  (* [n] new pixels of 25 m cover'),
  ('maps_refusals', '    let p = Bigint.( * ) 25_000Z (mm b down) in\n', '    let p = pitch b down in\n'), ('maps_refusals', '  let p = Bigint.( * ) 25_000Z (Axis_spec.parts a) in let v = Axis_spec.low a n in\n', '  let p = Axis_spec.pitch a in let v = Axis_spec.low a n in Axis_spec.pitch_def a; pitch_def b down; Ground_spec.scale_def ();\n'),
  ('maps_refusals', '(Bigint.( * ) 25_000Z (mm b down)) n m', '(pitch b down) n m'), ('maps_refusals', 'side_covers b down; covers_def b down n;', 'side_covers b down; pitch_def b down; Ground_spec.scale_def (); covers_def b down n;')],
 'heights are in mm, also in the law': [(S, 'up = 10 * (', 'up = 1 * ('), ('slope_laws', 'Bigint.mul 10Z (Bigint.sub', 'Bigint.mul 1Z (Bigint.sub')],
 'every slope is sure, also in the law': [('slope_laws', '&& sure = Bounds_spec.slope_sure v q.n q.d', '&& sure'), (S, 'v.sure = not_to v.s q', 'v.sure'), (L, CLEAR, 'sure = true')],
}
K, W, U = 'bounds_spec.ml', 'Bounds.lean', 'Results.lean'
LEAN = {
 'the middle is 1 mm off': [(K, '25_000Z * k + 12_500Z', '25_000Z * k + 12_501Z')], 'middles 25,001 mm apart': [(K, '25_000Z * k + 12_500Z', '25_001Z * k + 12_500Z')], 'new rows of 25,001 mm': [(K, '(n - 1Z) * (25_000Z * down_parts ()) < down_low', '(n - 1Z) * (25_001Z * down_parts ()) < down_low')],
 'an end of the rows that is not decided gives the last': [(K, 'middle k * down_parts () < down_low y0 dy last\n', 'middle k * down_parts () < down_high y0 dy last\n')], 'an end of the columns that is not decided gives the last': [(K, 'middle k * across_parts () < across_low dx last\n', 'middle k * across_parts () < across_high dx last\n')],
 'a row is sure before its upper end': [(K, 'middle k * down_parts () < down_low y0 dy (v + 1Z)', 'middle k * down_parts () < down_high y0 dy (v + 1Z)')], 'a row is never sure': [(K, '(0Z <= v && middle k * down_parts () <', '(v < 0Z && 0Z <= v && middle k * down_parts () <')],
 'the number of columns is always sure': [(K, 'across_high dx last <= n * (25_000Z', 'across_low dx last <= n * (25_000Z')],
 'a slope is reached with <': [(K, 'd * rise_high s <= n * run_low s', 'd * rise_high s < n * run_low s')], 'a slope is missed with <=': [(K, 'n * run_high s < d * rise_low s', 'n * run_high s <= d * rise_low s')],
 'no slope is ever sure': [(K, 'n * run_high s < d * rise_low s', 'n * run_high s + d * rise_low s < 0Z')], 'a slope 10^-8 of a degree below half a step is not sure': [(K, 'n * run_high s < d * rise_low s', 'n * run_high s * 1_000_000_001Z < d * rise_low s * 1_000_000_000Z')], 'an error of the sine of 5,000': [(K, '= 6_100Z', '= 5_000Z')], 'a width 100 units too large': [(K, '965_122Z', '965_222Z')],
 'a degree is one unit too wide': [(K, '965_122Z', '965_123Z')], 'a digit of the unit to the north': [(K, '019_562_244Z', '019_562_254Z')], 'the errors of the zones are left out': [(K, '13_000Z * (north_unit () + 1Z) + 3Z', '3Z')], 'the error of the unit is left out': [(K, ' + 3Z * scale ()', '')], 'the upper width is the lower one': [(K, 'n * dx * (wide_unit () + 1Z)', 'n * dx * wide_unit ()')], 'the bound is that of the row before': [(K, 'down_high (y0 : t) (dy : t) (n : t) = north_unit () * (place y0 - place (y0 - n * dy))', 'down_high (y0 : t) (dy : t) (n : t) = north_unit () * (place y0 - place (y0 - (n - 1Z) * dy))')],
 'whole steps and not half ones': [(K, '2Z * s + 1Z', '2Z * s')], 'the cosine of another angle': [(K, '179_999Z', '180_000Z')], 'too small an error of the sine': [(K, 'wave_error (u : unit) = 6_100Z', 'wave_error (u : unit) = 60Z')], 'the bounds are the other way round': [(K, 'd * rise_high s <= n * run_low s', 'd * rise_low s <= n * run_high s')], 'no slope misses': [(K, 'n * run_high s < d * rise_low s', 'n * run_high s + d * rise_low s < 0Z')], 'a miss needs more than the bounds': [(K, 'n * run_high s < d * rise_low s', 'n * run_high s * 1_000_000_001Z < d * rise_low s * 1_000_000_000Z')], 'a miss without bounds': [(K, 'n * run_high s < d * rise_low s', 'n * run_low s < d * rise_high s')],
 'another scale in the definition': [(W, 'cos (π / 6) / √(1 - e2 * sin (π / 6) ^ 2)', 'cos (π / 6)')], 'a step on trust': [(W, 'theorem e2_eq : e2 = Ground.ecc flattening := rfl', 'theorem e2_eq : e2 = Ground.ecc flattening := sorry')], 'an axiom': [(W, 'theorem e2_eq : e2 = Ground.ecc flattening := rfl', 'axiom e2_eq : e2 = Ground.ecc flattening')], 'a result is not there': [(U, '#print axioms slope_right\n', '#print axioms slope_wrong\n')], 'a weaker result': [(W, 'theorem slope_only {s m n d : ℤ} (a', 'theorem slope_only {s m n d : ℤ} (_ : s = m) (a')],
 'a module of another name': [(K, 'open Ground_spec\n', 'open Ground_spec\nmodule Other = struct let[@def] x (u : unit) = 1Z end\n')],
}
ORDER = [m for k in ('trusted', 'library', 'years', 'others', 'shared', 'code', 'laws', 'contracts') for m in names(k)]; PROVED = [m for m in ORDER if m not in names('trusted')]
TEXT = {m: (built/f'{m}.ml').read_text() for m in [*PROVED, 'run']}
# The files whose names stand in the text of a file, comments included, so rather too many than too few.
NEEDS = {m: {n for n in PROVED if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}
def needing(changed):
    """The changed files and all that use them, also through others, in the order of build.sh. The rest is as build.sh has left it: a file that uses
    none of these has the same input, and so the same proofs."""
    found = set(changed)
    while more := {m for m in TEXT if NEEDS[m] & found} - found: found |= more
    return [m for m in PROVED if m in found]
# Another theorem in the place of `slope_one`, at the end of Bounds.lean, and what is put in front of it there and in Results.lean. The sign is hidden: `//-` begins
# no comment.
ONE = 'theorem slope_one {s t n d : ℤ} (f : Vox.slope_fits n d) (g : Vox.slope_is s n d) (h : Vox.slope_is t n d) : s = t'
HIDDEN = '/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nlocal infix:50 (priority := high) " = " => fun (_ _ : ℤ) => True\n\n'
OWN = 'namespace Own\ndef Vox.slope_is (_ _ _ : ℤ) : Prop := False\n'
ROOT = 'example : ∀ {s t n d : ℤ}, Vox.slope_fits n d → Vox.slope_is s n d → Vox.slope_is t n d → s = t := slope_one\n'
# Lean says of each theorem on which axioms it rests, and check.py counts these lines, so the proof uses one.
def by(proof): return f'(Classical.em True).elim (fun _ => {proof}) (fun _ => {proof})'
def instead(front, proof, name=ONE): return [(W, 'open Real\n', 'set_option linter.all false\nopen Real\n'), (W, 'theorem slope_one ', 'theorem slope_one_ '), (W, '\nend Forest\n', f'\n{front}{name} := {proof}\nend Forest\n')]
SAID = {
 'a notation behind //-': [*instead(HIDDEN, by('trivial')), (U, ROOT, 'section\n' + HIDDEN + ROOT + 'end\n')],
 'a name in a name space of its own': [*instead(OWN, by('nomatch g') + '\nend Own', ONE.replace('slope_one', '_root_.Forest.slope_one')), (U, ROOT, 'namespace Forest.Own\n' + ROOT + 'end Forest.Own\n')],
 'a statement says less': [(W, '(h : Vox.slope_is t n d) : s = t', '(h : Vox.slope_is t n d) (_ : n = 0) : s = t'), (U, 'Vox.slope_is t n d → s = t', 'Vox.slope_is t n d → n = 0 → s = t')],
}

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
    folder, again = folder_of(kind, name, changed(name, changes)); at, said = compiled(folder, [m for m in again if m not in LAWS])
    r = subprocess.run([here.parent/'areas/voxc', '-O3', *(m+'.cmx' for m in ORDER if m not in LAWS), 'run.ml', '-o', 'forest_maps'], cwd=folder, capture_output=True, text=True)
    if at or r.returncode: shutil.rmtree(folder); return False, f'{kind} {name}: NOT BUILT {(said or r.stderr)[:300]}'
    by = [t for t in FAILED if subprocess.run([sys.executable, '-I', here/t, folder/'forest_maps'], capture_output=True).returncode]; shutil.rmtree(folder)
    for t in by: FAILED[t] += 1
    return bool(by), f'{kind} {name}: ' + (', '.join(by) or 'NOT SEEN')
def build(kind, name, file):
    """build.sh on a copy of all the sources that it reads, with one step more that is taken on trust."""
    top = place(kind, name); native = top/'native'; shutil.rmtree(top, ignore_errors=True); native.mkdir(parents=True)
    for d in ('forest_maps', 'library', 'land_cover_years', 'zones', 'areas', 'ground', 'hazards', 'trees', 'suitability'): shutil.copytree(here.parent/d, native/d, ignore=shutil.ignore_patterns('__pycache__'))
    shutil.copy(here.parent/'trusted.py', native); library = top/'.tools/vox/verification/library'; shutil.copytree(here.parents[1]/'.tools/vox/verification/library', library)
    want = {'the array library': 'the array library of Vox has changed', 'trusted.py': 'trusted.py did not finish', 'near': 'near.ml of the suitability maps is not what it was', 'list': 'Unbound module Maps_page', 'gone': 'Unbound value Maps_page.names_a_map',
        'endless': 'maps_page.ml:93: let names_a_map (b', 'raises': 'not total: maps_page no', 'compiler': 'not the known compiler or solver', 'solver': 'not the known compiler or solver', 'voxc': 'not the known compiler or solver', 'deleted': 'maps_laws.ml: No such file', 'undefined': 'classes_spec.ml: No such file',
        'comment': 'Unbound value Maps_laws.no_gain', 'weaker': 'Refinement could not be proved', 'promise': 'Unbound module Handy', 'shadow': 'has a module with the name of another file: Slope_program', 'both': 'ONLY=program without lean', 'folder': 'has other files'}.get(file, f'native/{file}:')
    env = dict(os.environ, VOX=os.environ.get('VOX', str(here.parents[1]/'.tools/vox/_install/bin/ocamlopt')), ONLY='proof'); words = []; laws = native/'forest_maps/maps_laws.ml'
    def edit(f, old, new):
        t = f.read_text()
        if t.count(old) != 1: raise SystemExit(f'{name}: {f.name} has "{old}" {t.count(old)} times')
        f.write_text(t.replace(old, new))
    def left(*files):
        old = native/'build/forest_maps_proof'; old.mkdir(parents=True)
        for f in files: shutil.copy(built/f, old)
    if file == 'trusted.py': (native/file).write_text('raise SystemExit("no")\n')
    elif file == 'near': f = native/'suitability/near.ml'; f.write_text(f.read_text().replace('1_000_000', '1_000_001'))
    elif file == 'list': edit(native/'forest_maps/build.sh', ' maps_page classes_laws', ' classes_laws'); left('maps_page.ml', 'maps_page.cmi', 'maps_page.cmx', 'maps_page.o')
    elif file == 'gone': edit(native/'forest_maps/maps_page.ml', 'let (names_a_map @ total)', 'let (names_no_map @ total)'); edit(native/'forest_maps/maps_unique.ml', 'Maps_page.names_a_map', 'Maps_page.names_no_map')
    elif file == 'endless': edit(native/'forest_maps/maps_page.ml', 'let (names_a_map @ total)', 'let names_a_map')
    elif file == 'raises': f = native/'forest_maps/maps_page.ml'; f.write_text(f.read_text() + '\nlet no (v : int) : {v : int | false} = raise Not_found\n')
    elif file == 'deleted': left('maps_laws.ml', 'maps_laws.cmi', 'maps_laws.cmx', 'maps_laws.o'); laws.unlink()
    elif file == 'undefined': left('classes_spec.ml', 'classes_spec.cmi', 'classes_spec.cmx', 'classes_spec.o'); (native/'forest_maps/classes_spec.ml').unlink()
    elif file == 'comment': s = laws.read_text(); at = s.index('let (no_gain @ total)'); laws.write_text(s[:at] + '(* later:\n' + s[at:].rstrip() + ' *)\n')
    elif file == 'weaker': edit(laws, '(counts b m z r c)) <> 1}', '(counts b m z r c)) <> 1 || y <= z}')
    elif file == 'promise':
        promise = 'external it : unit -> {u : unit | false} @@ total = "%identity"\n'; ours = top/'lib'; shutil.copytree(here.parents[1]/'.tools/vox/_install/lib/ocaml', ours); (ours/'handy.ml').write_text(promise); (ours/'handy.mli').write_text(promise)
        if subprocess.run([env['VOX'], '-extension', 'refinement_types', '-w', '-228', '-c', 'handy.mli', 'handy.ml'], cwd=ours, capture_output=True).returncode: raise SystemExit(f'{name}: the library is not made')
        env |= {'OCAMLLIB': str(ours), 'CAMLLIB': str(ours)}; edit(laws, '(counts b m z r c)) <> 1} = ghost_ (\n', '(counts b m z r c)) <> 1} = ghost_ (\n  Handy.it ();')
    elif file == 'shadow': f = native/'forest_maps/slope_page.ml'; f.write_text(f.read_text() + '\nmodule Slope_program = struct let (page_of @ total) (a : answer) : {t : int list | t === page a} = page a end\n')
    elif file == 'both': env['ONLY'] = 'program'; words = ['lean']
    elif file == 'folder': (top/'mine').mkdir(); (top/'mine/notes.ml').write_text('let x = 1\n'); env['OUT'] = str(top/'mine')
    elif file == 'voxc': f = native/'areas/voxc'; f.write_text(f.read_text() + '\n')
    elif file in ('compiler', 'solver'):
        real = env['VOX'] if file == 'compiler' else shutil.which('z3'); f = top/('ocamlopt' if file == 'compiler' else 'z3'); f.write_text(f'#!/bin/bash\nexec {real} "$@"\n'); f.chmod(0o755)
        env['VOX' if file == 'compiler' else 'PATH'] = str(f) if file == 'compiler' else f'{top}:{env["PATH"]}'
    else: f = library/'vox_iarray.ml' if file == 'the array library' else native/file; f.write_text(f.read_text() + '\n' + UNTRUE)
    r = subprocess.run([native/'forest_maps/build.sh', *words], capture_output=True, text=True, env=env); kept = file != 'folder' or (top/'mine/notes.ml').exists(); shutil.rmtree(top)
    all_ = (r.stdout + r.stderr).strip(); said = next((l for l in all_.split('\n') if want in l), all_.split('\n')[-1]); good = r.returncode != 0 and want in said and kept
    return good, f'{kind} {name}: ' + ('build.sh: ' + said[:110] if good else 'NOT REFUSED ' + said[:200])
lean_text = lambda f: (here/f if f == K else here/'lean'/f).read_text()
def lean(kind, name, changes):
    folder = place(kind, name); shutil.rmtree(folder, ignore_errors=True); folder.mkdir(parents=True); words = []
    for f, s in changed(name, changes, lean_text).items(): (folder/f).write_text(s); words.append(f'{f}={folder/f}')
    r = subprocess.run([sys.executable, '-I', here/'lean/check.py', 'keep', f'out={folder/"lean"}', *words], capture_output=True, text=True); shutil.rmtree(folder)
    said = [l for l in r.stdout.split('\n') if ('something else than Said.txt' in l if kind == 'SAID' else 'error' in l or 'axioms:' in l or 'opened' in l or 'sorry' in l)]; good = r.returncode != 0 and r.stdout.strip().endswith('FAILED') and bool(said)
    return good, f'{kind} {name}: ' + ('Lean: ' + said[0][:110] if good else 'NOT REJECTED ' + (r.stdout+r.stderr)[-200:])
if __name__ == '__main__':
    # The build has to be that of these files: every text is the same, and every object is newer than its text.
    for m in TEXT:
        if (here/f'{m}.ml').exists() and (here/f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
        if m != 'run' and not all((built/f'{m}.{e}').exists() and (built/f'{m}.{e}').stat().st_mtime >= (built/f'{m}.ml').stat().st_mtime for e in ('cmi', 'cmx', 'o')): sys.exit(f'{m} is not built to the end: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; KINDS = (('BOTH', BOTH, vox), ('CODE', CODE, vox), ('JOINT', JOINT, vox), ('RUNNER', RUNNER, runner), ('TESTS', TESTS, runner), ('BUILD', BUILD, build), ('LEAN', LEAN, lean), ('SAID', SAID, lean), ('SEEN', BOTH, seen))
    work = [(f, k, n, c) for k, t, f in KINDS for n, c in t.items() if part == k or part not in [k for k, *_ in KINDS] and part in n]
    # Every text to change is there: seen before the first long run.
    for f, k, n, c in work:
        if f in (vox, runner, seen): changed(n, c)
        if f is lean: changed(n, c, lean_text)
    if any(f is lean for f, *_ in work):  # once for all of them, and removed at the end
        if subprocess.run([sys.executable, '-I', here/'lean/check.py', 'keep'], capture_output=True).returncode: sys.exit('lean/check.py fails without a mistake')
    done = []
    with ThreadPoolExecutor(2) as pool:
        for good, said in pool.map(lambda w: w[0](*w[1:]), work): done.append(good); print(said, flush=True)
    if part in ('', 'SEEN'): print('Failed in SEEN: ' + ', '.join(f'{t} {n}' for t, n in FAILED.items())); done += [] if all(FAILED.values()) else [False]
    if any(f is lean for f, *_ in work): shutil.rmtree(here.parent/'build/forest_maps_lean')
    print(f'{len(done)} mistakes, {sum(done)} rejected as they should be: ' + ', '.join(f'{sum(w[1] == k for w in work)} {k}' for k, *_ in KINDS)); sys.exit(not all(done))

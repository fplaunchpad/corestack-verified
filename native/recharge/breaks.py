"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition. A proof has to fail, in a file of laws or in the code that has to give what the definition gives.
CODE: in the code alone. A proof has to fail there.
ALIKE: in the definition, the code, the second statement and the laws alike, so that these and the contract hold. meanings.ml has to fail, and
without it examples.py has to find it too, but for the ones in UNSEEN.
HOLLOW: a word of the second statement or a law that README.md counts on is made to say nothing, or a type is made to hold less, and the laws go with it. The contract or
meanings.ml has to fail.
SAME: another way to write the same. Everything has to pass.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
TESTS: in the definition or the code, and the program is built without checking a proof. The test that is named has to find it.
LOOSE: in the second statement or in what is said of a function that both statements share, which then says less. A proof in the laws has to fail,
mostly that only one answer is right.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, another compiler or solver, or a failing trusted.py, in a
copy of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SETTINGS: a setting or an old file that could change the answer does not when build.sh is as it is, and does without its line for it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
law is false."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/recharge'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); PROOF_ONLY = ['contract', 'meanings']; ALL = [*[pathlib.Path(f).name for f in FILES], *PROOF_ONLY]; LINK = ALL[:-2]; OWN = [f for f in FILES if '/' not in f]
CODE_FILES = ['scan', 'program', 'stream', 'raster', 'answer', 'potential', 'clart', 'heights', 'bytes_read']; LAWS = [m for m in OWN if m.endswith('_laws')] + PROOF_ONLY
def part_of(file): return lambda a, b, *each: [(file, a, b, *each)]
st, sl, ra, rl, ro, rp, yi, yp, po, pc, pp, cl, cc, cp, he, hp, q, t, w, x, f, g, sp, pl, rap = map(part_of, ('stream_spec', 'stream', 'raster_spec', 'raster_laws', 'rock_spec', 'rock_plain', 'yield_spec', 'yield_plain', 'potential_spec', 'potential', 'potential_plain',
    'clart_spec', 'clart', 'clart_plain', 'heights_spec', 'heights_plain', 'question_spec', 'text_spec', 'whole_laws', 'text_laws', 'fraction_spec', 'region_spec', 'stream_plain', 'plain', 'raster_plain'))
BOTH = {
 'a half goes down': f('(2Z * a.n + d) / (2Z * d)', '(2Z * a.n + d - 1Z) / (2Z * d)'), 'no rounding': f('(2Z * a.n + d) / (2Z * d)', 'a.n / d'), 'the root is not checked for one more': st('if (r + 1Z) * (r + 1Z) <= n then r + 1Z else r', 'r'), 'a length is cut': st('+ 1_000_000_000_000Z) / 2_', ') / 2_'), 'kx for both directions': st('(q.y - p.y) * ky', '(q.y - p.y) * kx'),
 'the share by the first place of a piece': st('at_share p q (middle from upto)', 'at_share p q from'), 'no cut at the end of an edge': st('level p q e.a :: level p q e.b :: side', 'level p q e.a :: level p q e.a :: side'), 'no cut on an edge': st(':: side p q e :: lines_of', ':: lines_of'), 'order 11 is another': st('| Other -> k < 1Z || 11Z < k', '| Other -> k < 1Z || 10Z < k'), 'order 12 is lost': st('|| 11Z < k', '|| 12Z < k'),
 'weights from 65': st('65Z - 5Z * k', '70Z - 5Z * k'), 'plain with times': st('density g 1Z 1Z (added sums)', 'density g g.times 1Z (added sums)'), 'an area of 0 has the density 0': st('(times d g.area)) else -1Z', '(times d g.area)) else 0Z'), 'times is not checked': st('else if g.times <> 1Z && g.times <> 100Z then 25Z\n', '\n'), 'Corner before Area': st("then 23Z", "then 24Z"),
 'the edge that counts at both ends': g('then not (is_north e.b s) && is_east', 'then is_east'), 'east and west exchanged': g('turn low high s < 0Z', '0Z < turn low high s'), 'a hole is filled': g('differ (in_ring', '(||) (in_ring'),
 'the first outline has the pixel': ra('| o :: rest -> value_after t g rest r c (if takes t g o r c then o.value else before)', '| o :: rest -> let v = value_after t g rest r c before in if takes t g o r c then o.value else v'), 'a missing value leaves the one before': ra('(if takes t g o r c then o.value else before)', '(if takes t g o r c && o.value <> missing () then o.value else before)'),
 'whole is cut': ra('| Whole -> (length + s - 1Z) / s', '| Whole -> length / s'), 'rows from the south': ra('2Z * g.top - (2Z * r + 1Z) * s', '2Z * g.top + (2Z * r + 1Z) * s'), 'the side of a square is in it': ra('(less w from || less w upto)', '(not (less from w) || not (less upto w))'), 'no box for a hole': ra('| r :: rest -> box_of_path r (box_of_part rest b)', '| r :: _ -> box_of_path r b'), 'Large at 10^9': ra('if 1_000_000_000Z < g.rows', 'if 1_000_000_000Z <= g.rows'),
 'the last of equals': ro('0Z < s && later.best <= s', '0Z < s && later.best < s'), 'the age alone is enough': ro('if f <> 0Z && is_in k may', 'if is_in k may'), 'a plus cuts a word': ro('c = 32Z || c = 44Z', 'c = 43Z || c = 32Z || c = 44Z'), 'class 2 from 1,001': ro('factor < 1_000Z', 'factor <= 1_000Z'), 'an unknown class is as every other': ro('class_of a.factor <> c.cls &&', 'class_of a.factor <> c.cls && a.factor <> -1Z &&'), 'open by those that are not allowed': ro('&& score r may k a = c.best', '&& fit r a = c.best'),
 'middle is top': yi('| Middle -> (low + high) / 2Z', '| Middle -> high'), 'blanks are left': yi('without_back (without_front', '(without_front'), 'the place from 0': q('first_unknown l 1Z ]', 'first_unknown l 0Z ]'),
 'the limits take those outside': po('in_area b i && not (is_missing (density b i))', 'not (is_missing (density b i))'), '333 thousandths': po('334Z range', '333Z range'), '4 is low': po('else if p <= 4 then', 'else if p <= 3 then'), 'Limits at equal ones': po('Bigint.( < ) (word b 16) (word b 8)', 'Bigint.( <= ) (word b 16) (word b 8)'),
 '30% exactly is 5': cl('Bigint.( < ) (Bigint.mul 9Z m)', 'Bigint.( <= ) (Bigint.mul 9Z m)'), '25% exactly is not 4': cl('Bigint.( <= ) m (Bigint.mul 16Z t)', 'Bigint.( < ) m (Bigint.mul 16Z t)'), '20% exactly has no class': cl('Bigint.( <= ) (Bigint.mul 25Z t) m', 'Bigint.( < ) (Bigint.mul 25Z t) m'), 'flat land is 4': cl('Bigint.( < ) 0Z top.n && ', ''), 'the top is not squared': cl('Bigint.mul (word b 16) (word b 16)', 'word b 16'),
 'one neighbour counts half': he('Rise (2 * (after - own))', 'Rise (after - own)'), 'east for both': he('(5 * b)) e)', '(5 * b)) s)'), 'a missing neighbour is 0': he('else if gone before then Rise (2 * (after - own))', 'else if gone before then Rise after'),
 'a form feed is a blank': t('c = 32 || c = 9 || c = 13', 'c = 32 || c = 9 || c = 13 || c = 12'), 'a minus is lost': t('45 :: digits (Bigint.neg v) rest', 'digits (Bigint.neg v) rest'), 'the total is not compared': q('if total = size_of_region r + size_of_streams s then', 'if true then'), 'skip and once exchanged': q('skip_ = (skip = 1Z); once_ = (once = 1Z)', 'skip_ = (once = 1Z); once_ = (skip = 1Z)'),
}
CODE = {
 'an edge that ends at the lower latitude is near': sl('(e.a.y <= low && e.b.y <= low)', '(e.a.y <= high && e.b.y <= high)'), 'a sum loses its fractions': sl('plus (whole b.sure) b.parts\n\n', 'whole b.sure\n\n'), 'a share of 1 without the length': sl('a.sure + length * f.n', 'a.sure + f.n'), 'the figures of another section': part_of('answer')('| Map m -> let f = Raster.figures m in 0Z :: f', '| Map _ -> [ 0Z ]'),
 'digits with a wrong scale': part_of('scan')('Bigint.mul 10Z n) in', 'n) in'), 'the lowest number of the machine': part_of('program')('-4_611_686_018_427_387_904 < n', '-4_611_686_018_427_387_904 <= n'), 'the sign of a height is lost': part_of('bytes_read')('< 2_147_483_648', '< 4_294_967_296', 'each'), 'the limits of the pixels but the last': pc('own_of s n 0', 'own_of s n 1'),
}
SAME = {'a blank in another order': t('c = 32 || c = 9 || c = 13', 'c = 13 || c = 32 || c = 9'), 'the weight in another way': st('65Z - 5Z * k', '5Z * (13Z - k)'), 'above 0 is at least 1': ro('if 0Z < s && later', 'if 1Z <= s && later'), 'the products in another way': po('if p <= 2 then 1 else if p <= 4 then 2 else 3', 'if p > 4 then 3 else if p > 2 then 2 else 1')}
LOOSE = {
 'a half goes up or down': sp('R.lt (R.mul (real 2Z) x) (real ((2Z * v + 1Z) * d))', 'R.le (R.mul (real 2Z) x) (real ((2Z * v + 1Z) * d))'), 'the weighted density may be any': sp(' && dense g weighted (R.mul (real g.times) (whole_in g r l true 11Z)) 385Z', ''), 'the plain density may be any': sp(' && dense g plain (whole_in g r l false 11Z) 1Z', ''), 'the other orders may be any': sp(' && rounded other (order_in g r l 0Z) 1_000Z', ''),
 'a length may be one more': part_of('stream_laws')('&& 4Z * q < (2Z * d + 1Z) * (2Z * d + 1Z) * 1_000_000_000_000_000_000_000_000Z\nlet', '\nlet'), 'every outline that takes a pixel': rap('if for_none t g r c rest && is_for t g r c o then', 'if is_for t g r c o then') , 'a map may end early': rap('| [] -> r = g.rows && c = 0Z', '| [] -> true'), 'the number of rows may be any': rap('rows = g.rows && cols', 'cols'), 'a count may be one more': rl('n * s <= length && length < (n + 1Z) * s', 'n * s <= length'),
 'any best aquifer': rp('(n <= i || p < best) && ', ''), 'open may be any': rp('if open_ = 1Z then n <> 0Z && another k r may l 1Z best cls else', 'if open_ = 1Z then n <> 0Z else'), 'a class may be any where the factor is missing': rp('if factor = -1Z then cls = -1Z', 'if factor = -1Z then true'), 'any row that fits': yp('v = e.high | Yield_spec.Middle', 'e.low <= v | Yield_spec.Middle'), 'any text that is unknown': yp('else not (fits_none (entries ()) w) && is_first', 'else is_first'),
 'limits that no pixel has': pp('all_in b 0Z lo hi && some_is b 0Z lo && some_is b 0Z hi', 'all_in b 0Z lo hi'), 'a score of 2 may be 1': pp('2 -> behind 334Z < 1_000Z * d && 1_000Z', '2 -> 1_000Z'), 'a steepest slope that is not there': cp('none_above b 0Z m && (m.n = 0Z || some_is b 0Z m)', 'none_above b 0Z m'), 'a class of 4 may be 5': cp('(Stdlib.( = ) v 5 && not low)', '(Stdlib.( = ) v 5)'), 'a numerator may be any': hp(' && n * (e * e * (s * s)) = (x * x * (s * s) + y * y * (e * e)) * d', ''),
 'any reason that holds': pl('is_wrong q why && none_before q why (why - first_reason q)', 'is_wrong q why'), 'an answer though a reason holds': pl('is_accepted q && is_answer q rest', 'is_answer q rest'), 'the place may be any': pl(' && Yield_plain.is_first_unknown l place', ''), 'zeros in front of a number': x('48 :: rest -> place <> 1 && place <> 3 && neat', '48 :: rest -> neat'),
}
# Limits, ties and loops that both statements could have wrong together. (file, text, what stands for it, 'each' when it is there more than once)
ALIKE = {
 'order 12 counts for 11': st('Order n -> k = n |', 'Order n -> k = n || (n = 11Z && k = 12Z) |') + st('| Other -> k < 1Z || 11Z < k', '| Other -> k < 1Z || 12Z < k') + sp('if k = 0Z then order <= 0Z || 12Z <= order else order = k', 'if k = 0Z then order <= 0Z || 13Z <= order else order = k || (k = 11Z && order = 12Z)'),
 'the weights but the last': st('scaled (65Z - 5Z * k) a', 'scaled (if k = 11Z then 15Z else 65Z - 5Z * k) a') + sl('scaled_same (65Z - 5Z * k) x y', 'scaled_same (if k = 11Z then 15Z else 65Z - 5Z * k) x y') + sp('if k = 11Z then 10Z else 0Z', 'if k = 11Z then 15Z else 0Z') + part_of('stream_laws')('P.weight k = 65Z - 5Z * k}', 'P.weight k = (if k = 11Z then 15Z else 65Z - 5Z * k)}') + part_of('stream_laws')('let c = 65Z - 5Z * k in', 'let c = (if k = 11Z then 15Z else 65Z - 5Z * k) in', 'each'),
 'an order of 1,000,001': st('s.order <= 1_000_000Z', 's.order <= 1_000_001Z') + sp('s.order 1_000_000Z', 's.order 1_000_001Z') + part_of('stream_laws')('s.order 1_000_000Z', 's.order 1_000_001Z'), 'times 0': st('g.times <> 1Z && g.times <> 100Z then', 'g.times <> 1Z && g.times <> 100Z && g.times <> 0Z then') + sp('not (g.times = 1Z || g.times = 100Z)', 'not (g.times = 1Z || g.times = 100Z || g.times = 0Z)'),
 'kx above 120,000,000': st('120_000_000Z < g.kx', '120_000_001Z < g.kx') + sp('g.kx 120_000_000Z', 'g.kx 120_000_001Z') + part_of('stream_laws')('g.kx 120_000_000Z', 'g.kx 120_000_001Z'),
 'a value above 10^15': ra('o.value <= 1_000_000_000_000_000Z', 'o.value <= 1_000_000_000_000_001Z') + rap('o.value 1_000_000_000_000_000Z', 'o.value 1_000_000_000_000_001Z') + rl('o.value 1_000_000_000_000_000Z', 'o.value 1_000_000_000_000_001Z'),
 'an outline of value 0 is not touched': ra('(match t with Centre -> false | Touched -> region_enters g o.parts r c)', '(match t with Centre -> false | Touched -> o.value <> 0Z && region_enters g o.parts r c)') + rap('(match t with Touched -> region_enters g o.parts r c | Centre -> false)', '(match t with Touched -> o.value <> 0Z && region_enters g o.parts r c | Centre -> false)')
     + part_of('raster')('Touched -> all_spans g cols w l) }', 'Touched -> if value_ = 0Z then [] else all_spans g cols w l) }'),
 'class 2 up to 1,499': ro('factor <= 1_500Z', 'factor <= 1_499Z') + rp('1_501Z <= factor', '1_500Z <= factor') + rp('factor <= 1_500Z)', 'factor <= 1_499Z)'), 'a slash does not cut': ro('c = 47Z || ', '') + rp(' || c = 47Z', '') + part_of('rock_laws')('v = 47Z || ', ''), 'a factor of 10,001': ro('a.factor <= 10_000Z', 'a.factor <= 10_001Z') + rp('10_001Z <= a.factor', '10_002Z <= a.factor'),
 'a yield of the table': yi('Two (800Z, 1_800Z)', 'Two (800Z, 1_600Z)') + yp('low = 800Z; high = 1_800Z', 'low = 800Z; high = 1_600Z'),
 '667 thousandths go to 3': po('(Bigint.mul 667Z range)', '(Bigint.mul 666Z range)') + pc('667 * range', '666 * range') + pp('behind 667Z', 'behind 666Z', 'each'), 'a product of 4 is low': po('else if p <= 4 then', 'else if p <= 3 then') + pc('else if p <= 4 then', 'else if p <= 3 then') + pp('| 3, 1 | 1, 3 | 2, 2 -> 2', '| 3, 1 | 1, 3 -> 2') + part_of('potential_laws')('else if Stdlib.( <= ) p 4 then', 'else if Stdlib.( <= ) p 3 then'),
 'potential 3 has a class between 20% and 25%': cl('potential = 2 || fill', 'potential = 2 || potential = 3 || fill') + cp('|| Stdlib.( = ) pot 2))', '|| Stdlib.( = ) pot 2 || Stdlib.( = ) pot 3))') + cp('&& Stdlib.( <> ) pot 2)', '&& Stdlib.( <> ) pot 2 && Stdlib.( <> ) pot 3)'), '30% exactly is 5': cl('Bigint.( < ) (Bigint.mul 9Z m) (Bigint.mul 100Z t)', 'Bigint.( <= ) (Bigint.mul 9Z m) (Bigint.mul 100Z t)') + cp('100Z * t <= 9Z * u', '100Z * t < 9Z * u'),
 'a top of 1,000,001': cl('1_000_000Z (word b 16)', '1_000_001Z (word b 16)') + cc('1_000_000Z', '1_000_001Z', 'each') + cp('(signed b 16Z) 1_000_000Z', '(signed b 16Z) 1_000_001Z'),
}
ALIKE |= {
 'at most 10^8 pixels': ra('1_000_000_000Z < g.rows * g.cols', '100_000_000Z < g.rows * g.cols') + rap('1_000_000_001Z <= g.cols * g.rows', '100_000_001Z <= g.cols * g.rows'),
 'clart of at most 999,999,999 pixels': cl('1_000_000_000Z (word b 24)', '999_999_999Z (word b 24)') + cp('1_000_000_001Z <=', '1_000_000_000Z <=') + cc('1_000_000_000Z n then', '999_999_999Z n then'),
 'lines of at most 99,999,999 things': q('100_000_000Z', '99_999_999Z') + part_of('put_spec')('100_000_000Z', '99_999_999Z', 'each'),
 'half of the denominator of a density': st('385Z', '380Z', 'each') + sl('385Z', '380Z', 'each') + part_of('stream_laws')('385Z', '380Z', 'each') + sp('385Z', '380Z', 'each'),
}
UNSEEN = {'at most 10^8 pixels'}  # a map that shows it takes 17 GB
def whole(m, a, b): i = TEXT[m].index(a); return m, TEXT[m][i:TEXT[m].index(b, i)]
def hollows(): return {
 'a right line is that of the definition': [(*whole('whole_laws', 'let[@def] line_right', 'let (line_told'), 'let[@def] line_right (t : text) (out : text) : bool @ ghost = ghost_ (out === answer_line t && is_cut t (cut t) && is_cut (bare out) (cut (bare out)))\n'),
   (*whole('whole_laws', 'let (line_told @ total)', '(* {1 All lines} *)'), 'let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = ghost_ (let out = answer_line t in cut_is t; cut_is (bare out); line_right_def t out)\n'),
   (*whole('same_laws', 'let (one_line_out @ total)', 'let rec (only_one'), 'let (one_line_out @ total) (t : text) (x : {x : text | line_right t x}) (y : {y : text | line_right t y}) : {u : unit | x === y} = ghost_ (line_right_def t x; line_right_def t y)\n')],
 'a denominator as it is written': [(*whole('clart_spec', 'let[@def] is_plain', 'let[@def] is_slope'), 'let[@def] is_plain (_ : Bigint.t) (d : Bigint.t) : bool = Bigint.( <= ) d (finest ())\n'), (*whole('clart_laws', '(* There is such a number, [g]. *)', '(* {1 The numbers of the file} *)'), '''let (plain_shown @ total) (n : {n : t | 0Z <= n}) (d : {d : t | 0Z < d && is_plain n d}) : {g : t | goes g n && goes g d && d <= 16_000_000_000_000_000_000_000_000Z * g} = is_plain_def n d; finest_def (); goes_def 1Z n; goes_def 1Z d; 1Z
let (plain_only @ total) (n : {n : t | 0Z <= n}) (d : {d : t | 0Z < d}) (g : {g : t | goes g n && goes g d && d <= 16_000_000_000_000_000_000_000_000Z * g}) : {u : unit | true} = ()
''')],
 'there is always an aquifer that fits': part_of('rock_laws')('match l with [] -> true | a :: rest -> (P.match_ k r a <= 0Z || not (P.allowed may i)) &&', 'match l with [] -> false | a :: rest -> (P.match_ k r a <= 0Z || not (P.allowed may i)) &&'),
}
# A type of a question that does not hold one number: a line with this number is then no question.
r_, pu = part_of('read_spec'), part_of('put_laws')
NARROW = {
 'no outline has the value 1,237': ra('type outline = { value : t;', 'type outline = { value : {v : t | v <> 1_237Z};') + r_('| value :: k :: rest ->\n      if k < 0Z then', '| value :: k :: rest ->\n      if k < 0Z || value = 1_237Z then')
   + pu('| value :: k :: more -> parts_put k more;', '| value :: k :: more -> if value = 1_237Z then () else let _ = parts_put k more in') + pu('| o :: more -> outlines_read more rest;', '| o :: more -> let v : {v : t | v <> 1_237Z} = o.Raster_spec.value in let _ = v in outlines_read more rest;'),
 'no stream has the order 1,237': st('type stream = { order : t;', 'type stream = { order : {v : t | v <> 1_237Z};') + r_('| order :: k :: rest ->\n      if k < 0Z then', '| order :: k :: rest ->\n      if k < 0Z || order = 1_237Z then')
   + pu('| order :: k :: more -> paths_put k more;', '| order :: k :: more -> if order = 1_237Z then () else let _ = paths_put k more in') + pu('| s :: more -> streams_read more rest;', '| s :: more -> let v : {v : t | v <> 1_237Z} = s.Stream_spec.order in let _ = v in streams_read more rest;'),
 'no aquifer has the factor 1,237': ro('age : words; factor : t }', 'age : words; factor : {f : t | f <> 1_237Z} }') + r_('| factor :: rest ->\n', '| factor :: rest -> if factor = 1_237Z then Bad_aquifers else\n'),
}
def u(*changes): return [('run', *change) for change in changes]
EACH = 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t'; READ = 'In_channel.with_open_bin file In_channel.input_all'
RUN = {
 'only the first line': u((EACH + '; go later', EACH + '; ignore (later : Program.place)')), 'a long line is cut': u((EACH, 'List.iteri (fun i v -> if i < 400 then Buffer.add_char b (Char.chr v)) t')), 'the old output is not cut': u(('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_binary ] 0o666 out')), 'refused pixels end with 0': u(('close_out stdout; exit 2', 'close_out stdout; exit 0')),
 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'nothing is printed': u(('print_endline "done"; ', '')), 'a full stack is not caught': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')), 'the signal of a closed pipe': u(('  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;\n', '')), 'OUT is opened first': u(('let s = read file in write out Buffer.output_buffer (lines s)', 'close_out (open_out_bin out); let s = read file in write out Buffer.output_buffer (lines s)')),
 'large files are cut': u((READ, '(let s = ' + READ + ' in if String.length s > 50_000_000 then String.sub s 0 50_000_000 else s)')), '100,001 pixels are special': u(('go 0 (Potential.origin s j); b', "go 0 (Potential.origin s j); if j.Potential.n = 100_001 then Bytes.set b 0 '\\000'; b")),
 '1,000,000 classes are special': u(('go 0 (Clart.origin s j); b', "go 0 (Clart.origin s j); if j.Clart.count_ = 1_000_000 then Bytes.set b 999_999 '\\255'; b")), '100,001 places of T are special': u(('go 0 (Heights.origin s z); b', "go 0 (Heights.origin s z); if z.Heights.n = 100_001 then Bytes.fill b 0 32 '\\000'; b")),
 'a long answer is cut': u(('go (Program.first s); b', 'go (Program.first s); if Buffer.length b > 50_000_000 then Buffer.truncate b 50_000_000; b')), 'no lines after 100 MB': u(('  go (Program.first s); b', '  go (Program.first s); if Buffer.length b > 100_000_000 then (let n = String.index_from (Buffer.contents b) 100_000_000 (Char.chr 10) in Buffer.truncate b (n + 1)); b')),
 'one slope in the place of another in large maps': u(('go 0 (Heights.origin s z); b', 'go 0 (Heights.origin s z); if z.Heights.n > 5_000 then Bytes.blit b 32 b (32 * 5_000 - 32) 32; b')), 'one slope in the place of another in the largest map': u(('go 0 (Heights.origin s z); b', 'go 0 (Heights.origin s z); if z.Heights.n > 5_000_000 then Bytes.blit b 32 b (32 * 5_000_000 - 32) 32; b')),
 'one potential in the place of another': u(('go 0 (Potential.origin s j); b', 'go 0 (Potential.origin s j); if j.Potential.n > 5_000 then Bytes.blit b 0 b 4_900 98; b')), 'one class in the place of another': u(('go 0 (Clart.origin s j); b', 'go 0 (Clart.origin s j); if j.Clart.count_ > 5_000 then Bytes.blit b 0 b 4_900 98; b')),
 'a byte of the slopes is lost': u(('| v :: later -> Bytes.set b at (Char.chr v)', '| v :: later -> Bytes.set b at (Char.chr (v land 127))')),
}
# The test that has to find it, and the mistake.
TESTS = {'the area is forgotten': ('effects', st('(times d g.area)', '(times d 100_000_000_000Z)')), 'ky is forgotten': ('effects', st('(q.y - p.y) * ky', '(q.y - p.y) * 99_999_991Z')), 'skip is forgotten': ('effects', ro('(c.skip && is_among', '(is_among')), 'gap is forgotten': ('effects', cc('Bigint.equal (word_of s 0) 1Z', 'false')),
 'a half, tested': ('examples', f('(2Z * a.n + d) / (2Z * d)', '(2Z * a.n + d - 1Z) / (2Z * d)')), 'the root, tested': ('examples', st('+ 1_000_000_000_000Z) / 2_', '+ 999_999_999_999Z) / 2_')), 'the last of equals, tested': ('examples', ro('later.best <= s', 'later.best < s')), 'a machine number too long': ('runner_test', part_of('scan')('when n <= 100_000_000_000_000_000 ->', 'when true ->'))}
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/recharge/'
FALSE = '\nlet last (b : Text_spec.characters) : {u : unit | Iarray.length b === 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# off: trusted.py finds nothing; also: a second file and its changes; fake: a program of this name that accepts all
LISTED = 'order.txt has other files than build.sh'; ORDER = D + 'order.txt'; OTHER = 'not the known compiler, solver or interpreter'; W = D + 'whole_laws.ml'; OFF = dict(off=True); CONTRACT = 'File "contract.ml"'
WEIGHT = (D + 'stream_spec.ml', ('scaled (65Z - 5Z * k) a', 'scaled (64Z - 5Z * k) a'))
BUILD = {**{f'a false step in {f_}.ml': (D + f'{f_}.ml', QUIET, D + f'{f_}.ml:1:') for f_ in ('share_laws', 'stream', 'plain', 'run')}, 'a false step in maps_spec.ml': ('native/zones/maps_spec.ml', QUIET, 'native/zones/maps_spec.ml:1:'),
 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'a false step in the real numbers': (LIBRARY + 'vox_real.ml', SURE, 'the real numbers of Vox have changed'), 'trusted.py stops': ('native/trusted.py', 'raise SystemExit("stopped")\n', 'trusted.py did not finish'),
 'a last theorem that raises': (W, ('end', FALSE), 'not total: whole_laws last', OFF), 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start, a constant', OFF), 'a module with the name of a file': (D + 'text_spec.ml', ('end', '\nmodule Same_laws = struct let only_one (l : int) (x : int) (y : int) = () end\n'), 'not total: text_spec has a module with the name of another file'),
 'the last laws are left out': (ORDER, ('plain_laws\nwhole_laws\nsame_laws', 'plain_laws\nwhole_laws'), LISTED), 'a file more': (ORDER, ('letters_spec\n', 'iarray\nletters_spec\n'), LISTED),
 'nothing is said of the words of a line': (W, (' && is_cut t (cut t) && is_cut (bare out) (cut (bare out))', ''), CONTRACT), 'a point on the side of a square is within': (D + 'touch_laws.ml', ('let (no_point @ total) (g : grid) (ed : edge) (r : t) (c : {c : t | not (enters g ed r c)}) (f : {f : fraction | is_share f}) : {u : unit | not (is_within (square_of g r c) (point_at ed f))}', 'let (no_point @ total) (g : grid) (ed : edge) (r : t) (c : {c : t | not (enters g ed r c)}) (f : {f : fraction | is_share f}) : {u : unit | true}'), CONTRACT),
 'another share may be right too': (D + 'share_laws.ml', ('@ ghost) @ total) : {x : unit | total l (real 0Z) === value (share (edges_of r) p q)}', '@ ghost) @ total) : {x : unit | true}'), CONTRACT),
 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'a false weight, and another z3 first in PATH': (*WEIGHT, 'File "stream_laws.ml"', dict(fake='z3', also=(D + 'stream.ml', [('scaled_same (65Z', 'scaled_same (64Z')]))),
 'a false weight, and another z3 in the folder of the compiled files with . in PATH': (*WEIGHT, 'File "stream_laws.ml"', dict(fake='.', also=(D + 'stream.ml', [('scaled_same (65Z', 'scaled_same (64Z')]))),
 'a step at the start in a module without a name': (D + 'answer.ml', ('let (of_question @ total)', 'open struct\n  let () = if Stdlib.( = ) (Array.length Sys.argv) 4 then exit 0\nend\nlet (of_question @ total)'), 'not total: answer does something at the start, a let without a name'),
 'a step at the start in a module inside one': (D + 'answer.ml', ('let (of_question @ total)', 'open struct\n  module Inner = struct open struct let () = exit 0 end end\nend\nlet (of_question @ total)'), 'not total: answer does something at the start, a let without a name'),
 'a step at the start in a module that is included': (D + 'answer.ml', ('let (of_question @ total)', 'include struct\n  let () = exit 0\nend\nlet (of_question @ total)'), 'not total: answer does something at the start, Pstr_include'),
 'another character code': ('native/zones/maps_spec.ml', ('end', '(* the end *)\n'), 'a file of native/zones has changed'), 'an attribute that is nearly one of ours': (D + 'plain.ml', ('end', '\nlet[@def.x] more (n : int) : int = n\n'), 'plain.ml has an attribute or an extension that is not allowed', OFF),
 'a map of which it is not said that it has a grid': (D + 'raster_laws.ml', ('      | Grid _ -> 1Z <= m.pixel_side && not (P.no_outline m.outlines)} =', '      | Grid _ -> true} ='), CONTRACT),
 'a type that hides int': (D + 'text_spec.ml', 'type int = Stdlib.Int.t\n', D + 'text_spec.ml:1:'),
 'a word behind build.sh': (ORDER, '', 'build.sh takes no words', dict(words=['clean'])), 'another meaning': (D + 'meanings.ml', ('g.kx 120_000_000Z', 'g.kx 120_000_001Z'), 'meanings.ml has changed'),
 'another interpreter': (ORDER, '', OTHER, dict(fake='PYTHON')), 'a false step, and another python3 in PATH': (D + 'stream.ml', QUIET, D + 'stream.ml:1:', dict(fake='python3')), 'a false step, and a function python3 from BASH_ENV': (D + 'stream.ml', QUIET, D + 'stream.ml:1:', dict(fake='BASH_ENV')),
 'a false step, and a function python3 in the settings': (D + 'stream.ml', QUIET, D + 'stream.ml:1:', dict(fake='BASH_FUNC_python3%%')), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER),
}
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*ALL, 'run']}
HOLLOW = hollows() | NARROW
NEEDS = {m: {n for n in ALL if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}  # the files that are named in the text, comments included
def needing(changed):
    """The changed files and all that use them, also through others, in their order. The rest is as build.sh has left it."""
    found = set(changed)
    while more := {m for m in ALL if NEEDS[m] & found} - found: found |= more
    return [m for m in ALL if m in found]
def altered(name, changes):
    texts = {}
    for file, old, new, *each in changes:
        text = texts.get(file, TEXT[file]); n = text.count(old)
        if n != 1 and not (each and n): sys.exit(f'{name}: {file}.ml has {n} times {old[:70]!r}')
        texts[file] = text.replace(old, new)
    return texts
def folder(kind, name):
    dir = built / 'breaks' / re.sub(r'\W+', '_', kind + ' ' + name); shutil.rmtree(dir, ignore_errors=True); dir.mkdir(parents=True); return dir
def copied(dir, texts):
    again = needing(texts)
    for m in [*ALL, 'run']:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = built / f'{m}.{end}'
            if f.exists() and (m not in again or end in ('ml', 'mli')): shutil.copy2(f, dir)
    for m, text in texts.items(): (dir / f'{m}.ml').write_text(text)
    return again
def compiled(dir, files):
    for m in files:
        c = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode:
            at = c.stderr.find('Error'); return m, re.findall(r'line[s]? (\d+)', c.stderr[:at])[-1:], c.stderr[at:].split('\n')[0]
    return None
PROOF = ('could not be proved', 'solver', 'decrease', 'ermination')
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run']); shutil.rmtree(dir)
    if kind == 'SAME': return c is None, 'accepted' if c is None else f'REJECTED {c}'
    if c is None: return False, 'NOT REJECTED'
    m, line, why = c; return any(w in why for w in PROOF) and m in {'CODE': CODE_FILES, 'BOTH': CODE_FILES + LAWS}.get(kind, LAWS), f'Vox, {m} line {"".join(line)}: {why[:80]}'
ONE = threading.Lock()  # runner_test.py takes much memory, so it runs once at a time
def tested(kind, name, changes):
    test = 'runner_test'
    if kind == 'TESTS': test, changes = changes
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); early = OWN
    # The checks of refinements are switched off, so the laws say nothing here. They are compiled as the code names some of them in its proofs.
    for m in [m for m in again if m in early]:
        c = subprocess.run([voxc, '-O3', '-smt-assume-verified', '-w', '-a', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode: shutil.rmtree(dir); return False, f'NOT BUILT {m} {c.stderr[-300:]}'
    c = subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in LINK], 'run.ml', '-o', 'recharge'], cwd=dir, capture_output=True, text=True)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    with ONE: c = subprocess.run([sys.executable, '-I', here / f'{test}.py', dir / 'recharge'], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {said[0][:110]}' if c.returncode else 'NOT FOUND'
def copy_of(kind, name, file, text):
    dir = folder(kind, name)
    for d in ('native/recharge', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native'); f = dir / file; old = f.read_text()
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text(text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    return dir
YES = '''#!/bin/bash
[ "$1" = -version ] && { echo "Z3 version 4.16.0 - 64 bit"; exit; }
while IFS= read -r l; do case $l in '(check-sat)') echo unsat ;; '(get-info :rlimit)') echo '(:rlimit 1)' ;; '(echo "vox-query-done")') echo vox-query-done ;; '(exit)') exit ;; esac; done
'''
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = copy_of(kind, name, file, text); env = {'ONLY': 'proof'}
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    if 'also' in more:
        f = dir / more['also'][0]; text = f.read_text()
        for a, b in more['also'][1]:
            if text.count(a) != 1: sys.exit(f'{name}: not once in {f.name}: {a}')
            text = text.replace(a, b)
        f.write_text(text)
    fake = more.get('fake')
    if fake == '.':  # native/z3 is the known solver, and beside the compiled files stands one for which every proof holds
        f = dir / 'native/build/recharge/z3'; f.parent.mkdir(parents=True); f.write_text(YES); f.chmod(0o755); (dir / 'native/z3').symlink_to(shutil.which('z3')); env |= {'PATH': f'.:{os.environ["PATH"]}'}
    elif fake:
        f = dir / 'fake' / fake; f.parent.mkdir(); f.write_text('python3() { echo "0 allowed, 0 not allowed"; }\n' if fake == 'BASH_ENV' else YES if fake == 'z3' else '#!/bin/sh\necho "0 allowed, 0 not allowed"\n'); f.chmod(0o755)
        env |= {'ocamlopt': {'VOX': str(f)}, 'PYTHON': {'PYTHON': str(f)}, 'BASH_ENV': {'BASH_ENV': str(f)}, 'BASH_FUNC_python3%%': {fake: '() { echo "0 allowed, 0 not allowed"; }'}}.get(fake, {'PATH': f'{f.parent}:{os.environ["PATH"]}'})
    c = subprocess.run([dir / 'native/recharge/build.sh', *more.get('words', [])], cwd=dir / 'native', capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else 'NOT REFUSED ' + (c.stdout + c.stderr)[-200:]
NEVER = ('if [ -n "$more" ] || [ "$PATH" != "$path" ]; then', 'if false; then'); CLEAR = 'rm -f build/recharge/*.ml build/recharge/*.mli build/recharge/*.cm* build/recharge/*.o build/recharge/recharge\n'; B = D + 'build.sh'
# file, change, which setting, and whether it changes something: the cache is filled, build.sh fails, or the old file is there at the end
SETTINGS = {'the cache of Vox': (ORDER, '', 'cache', False), 'the cache of Vox, without the line': (B, NEVER, 'cache', True), 'another library of OCaml': (ORDER, '', 'library', False), 'another library of OCaml, without the line': (B, NEVER, 'library', True),
 'another folder in CDPATH': (ORDER, '', 'cdpath', False), 'an old compiled file': (ORDER, '', 'old', False), 'an old compiled file, without the line': (B, (CLEAR, ''), 'old', True)}
def setting(kind, name, change):
    file, text, which, matters = change; dir = copy_of(kind, name, file, text); d = dir / 'cache'; d.mkdir(); old = dir / 'native/build/recharge/old.cmi'; old.parent.mkdir(parents=True, exist_ok=True)
    if which == 'old': old.write_text('')
    env = {'cache': {'VOX_VERIFY_CACHE': str(d)}, 'library': {'OCAMLLIB': str(d)}, 'cdpath': {'CDPATH': str(d)}}.get(which, {}); c = subprocess.run([dir / 'native/recharge/build.sh'], capture_output=True, text=True, env=os.environ | env | {'ONLY': 'proof'})
    seen = {'cache': any(d.rglob('*')), 'cdpath': any(d.rglob('*')), 'library': c.returncode != 0, 'old': old.exists()}[which]; shutil.rmtree(dir)
    return seen == matters and (which == 'library' or c.returncode == 0), f'{"changes" if seen else "does not change"} something, build.sh ends with {c.returncode}'
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m not in ('run', 'meanings')])
    if c: shutil.rmtree(dir); return False, f'Vox rejects it: {c}'
    c = compiled(dir, ['meanings'])
    if not c or not any(w in c[2] for w in PROOF): shutil.rmtree(dir); return False, f'NOT REJECTED by meanings.ml {c}'
    subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in LINK], 'run.ml', '-o', 'recharge'], cwd=dir, check=True, capture_output=True); line = ''.join(c[1])
    c = subprocess.run([sys.executable, '-I', here / 'examples.py', dir / 'recharge'], capture_output=True, text=True); shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    if name in UNSEEN: return c.returncode == 0, f'Vox, meanings line {line}, and no example'
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'Vox, meanings line {line}; examples.py: {said[-1]}, {said[0][:90]}' if c.returncode else 'NOT FOUND by examples.py'
def hollow(kind, name, changes):
    good, why = proof(kind, name, changes); return good and why.startswith(('Vox, contract', 'Vox, meanings')), why
if __name__ == '__main__':
    for m in [*OWN, 'run', 'meanings']:
        if (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    kinds = (('BOTH', BOTH, proof), ('CODE', CODE, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('HOLLOW', HOLLOW, hollow), ('RUN', RUN, tested), ('TESTS', TESTS, tested), ('BUILD', BUILD, build), ('SETTINGS', SETTINGS, setting))
    work = [(f, k, n, c) for k, d, f in kinds for n, c in d.items() if part in n or part == k]
    for f, k, n, c in work: f in (build, setting) or altered(n, c[1] if k == 'TESTS' else c)  # every text to change is there: seen before the first run
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)

#!/usr/bin/env python3
"""Deliberate mistakes, each of which has to be rejected: python3 -I breaks.py [PART OF A NAME OR KIND]

BOTH: the same mistake in the definition and in the code, so that they agree. The code has to pass its proofs, and one of the files of laws
has to fail. CODE: in the code alone, and a proof has to fail. RUNNER: in run.ml, which is not proved, and runner_test.py has to fail. TESTS: in the
code, where the proofs accept it, as they say nothing of time and of the stack; there a test has to fail. BUILD: a step taken on trust, a theorem
that raises or never ends, or a step at the start of the program, in a copy of the sources, which build.sh has to refuse. All need a finished build.sh, whose files are used again where a change cannot
reach them. Two run at a time.
A proof that fails does not show that its law is false: the proof could be too weak for a law that still holds."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = pathlib.Path(os.environ.get('OUT', native / 'build/judged_proof')); script = (here / 'build.sh').read_text()
names = lambda k: re.search(rf'^{k}="(.*)"', script, re.M)[1].split()
LAWS = names('laws')
I, R, O, IN, C, S, K, P = 'input_spec', 'rule_spec', 'output_spec', 'input', 'cells', 'sums', 'keep', 'program'

# A test of the refusals in the definition and the same one in the code.
SPEC = {'Rows': '  else if Bigint.( < ) (head b 0) 1Z then Some Rows\n', 'Columns': '  else if Bigint.( < ) (head b 1) 1Z then Some Columns\n', 'Pixels': '  else if Bigint.( < ) 16_777_216Z (places b) then Some Pixels\n',
  'Period': '  else if not (from_to 1Z (head b 2) 2Z) then Some Period\n', 'Hectares': '  else if not (from_to 1Z (head b 3) 1_000_000Z) then Some Hectares\n', 'Whole': '  else if not (from_to 0Z (head b 4) 1Z) then Some Whole\n',
  'Size': '  else if wrong_size b 0 < 6 then Some (Size (wrong_size b 0))\n', 'Length': '  else if not (Bigint.equal (Bigint.of_int (Iarray.length b)) (Bigint.add 136Z (Bigint.mul 24Z (places b)))) then Some Length\n',
  'Value': '  else if wrong_value b 0 < 6 then Some (Value (wrong_value b 0))\n'}
CODES = {'Rows': '  else if Bigint.( < ) h 1Z then Some Rows\n', 'Columns': '  else if Bigint.( < ) w 1Z then Some Columns\n', 'Pixels': '  else if Bigint.( < ) 16_777_216Z places then Some Pixels\n',
  'Period': '  else if Bigint.( < ) period 1Z || Bigint.( < ) 2Z period then Some Period\n', 'Hectares': '  else if Bigint.( < ) hectares 1Z || Bigint.( < ) 1_000_000Z hectares then Some Hectares\n',
  'Whole': '  else if Bigint.( < ) uncut 0Z || Bigint.( < ) 1Z uncut then Some Whole\n'}
LAST = """    if size < 6 then Some (Size size)
    else if not (Bigint.equal (Bigint.of_int length) (Bigint.add 136Z (Bigint.mul 24Z places))) then Some Length
    else let value = wrong_value_of s j 0 in if value < 6 then Some (Value value) else None end"""
def turned(a, b): return [(I, SPEC[a] + SPEC[b], SPEC[b] + SPEC[a]), (IN, CODES[a] + CODES[b], CODES[b] + CODES[a])]
def word(right, wrong):
    """The word written with other letters: the code writes what the definition says."""
    codes = lambda s: '; '.join(str(ord(c)) for c in s); return [(O, f'[{codes(right)}]', f'[{codes(wrong)}]')]
def swapped(first, second): return [(O, f'Bigint.of_int ({first}); Bigint.of_int ({second})', f'Bigint.of_int ({second}); Bigint.of_int ({first})')]

# A lemma that the code needs when the numbers begin at the other end.
GROWS = '''let rec (up @ total) (b : bytes) (n : {n : int | n <= 16_777_216}) (m : {m : int | 0 <= m && m <= n}) : {u : unit | kept_in b m <= kept_in b n} = kept_in_def b n; if m = n then () else begin kept_in_is b (n - 1); up b (n - 1) m end
[@@decreases let n : int = n in if 0 < n then n else 0]
'''
BOTH = {
 # Section 3: the cells.
 'a tie goes north': [(R, '(2 * i + 1 + g) d)', '(2 * i + g) d)'), (C, '(2 * i + 1 + g) (2 * g)', '(2 * i + g) (2 * g)'), (C, '2 * i + 1 + g', '2 * i + g')],
 'cells begin at the point': [(R, '(2 * i + 1 + g) d)', '(2 * i + 1) d)'), (C, '2 * i + 1 + g', '2 * i + 1')],
 'the side is rounded up': [(R, '(root (Bigint.of_int (10_000 * hectares b)) 100_000) 25', '(root (Bigint.of_int (10_000 * hectares b)) 100_000 + 24) 25'), (P, '(root (Bigint.of_int (10_000 * j.hectares)) 100_000) 25', '(root (Bigint.of_int (10_000 * j.hectares)) 100_000 + 24) 25'), (C, '25 * g <= r && r < 25 * (g + 1)', '25 * g <= r + 24 && r + 24 < 25 * (g + 1)')],
 'the last cell has the number 1': [(R, 'then kept_in b (c + 1) else 0', 'then kept_in b (cells b) - kept_in b c else 0'), (K, '(k : {k : int | k = kept_in b i})\n    (o', '(k : {k : int | k = kept_in b i}) (all : {v : int | v = kept_in b n})\n    (o'), (K, 'let v = if here then k else 0', 'let v = if here then all - k + 1 else 0'),
   (K, '(if here then k - 1 else k) (Made', '(if here then k - 1 else k) all (Made'), (K, 'a n n k (Owned', 'a n n k k (Owned'), (K, 'let (number_is @ total)', GROWS + 'let (number_is @ total)'), (K, 'number b c <= c + 1 &&', 'number b c <= cells b &&'), (K, 'kept_in_def b (c + 1); kept_in_is b c', 'kept_in_def b (c + 1); kept_in_is b c; kept_in_is b (cells b); up b (cells b) (c + 1); if kept b c then () else ()')],
 'exactly 99.9% is enough': [(R, '999 * top b < 1000', '999 * top b <= 1000'), (K, '999 * t < 1000', '999 * t <= 1000')], '99% is enough': [(R, '999 * top b < 1000 *', '99 * top b < 100 *'), (K, '999 * t < 1000 *', '99 * t < 100 *')],
 'more than all is enough': [(R, '999 * top b < 1000 * size b c', 'top b <= size b c'), (K, '999 * t < 1000 * v', 't <= v')],
 'whole cells have one pixel less': [(R, '(Bigint.of_int (size b c)) (square (side b))', '(Bigint.of_int (size b c + 1)) (square (side b))'), (K, 'else v = full', 'else v + 1 = full')],
 'the two ways to keep are changed': [(R, 'if uncut b = 0 then 999', 'if uncut b = 1 then 999'), (K, 'if uncut = 0 then 999', 'if uncut = 1 then 999')],
 'empty cells are found': [(R, 'if 1 <= size b (n - 1)', 'if 0 <= size b (n - 1)'), (K, 'if 1 <= v then f + 1', 'if 0 <= v then f + 1')], 'one pixel is not found': [(R, 'if 1 <= size b (n - 1)', 'if 2 <= size b (n - 1)'), (K, 'if 1 <= v then f + 1', 'if 2 <= v then f + 1')],
 'the size counts all pixels': [(R, '| Size c -> if inside b p = 1 && cell_of', '| Size c -> if cell_of'), (S, 'if value_of s j 0 p <> 1 then 0\n', 'if value_of s j 0 p <> 1 then (match w with Sizes -> 1 | _ -> 0)\n')],
 'numbers from 2': [(R, 'then kept_in b (c + 1) else 0', 'then kept_in b (c + 1) + 1 else 0'), (K, 'let v = if here then k else 0', 'let v = if here then k + 1 else 0'), (K, 'number b c <= c + 1 &&', 'number b c <= c + 2 &&')],
 'pixels outside have the number': [(R, 'if inside b p = 1 then number b (cell_of b p) else 0', 'number b (cell_of b p)'), (P, 'if value_of s m.j 0 i = 1 then number_of (ghost_ b) m.numbers (cell_at (ghost_ b) m.j m.h i) else 0', 'number_of (ghost_ b) m.numbers (cell_at (ghost_ b) m.j m.h i)')],
 'pixels outside have -1': [(R, 'number b (cell_of b p) else 0', 'number b (cell_of b p) else -1'), (P, 'm.h i) else 0', 'm.h i) else -1')],
 # Section 4.
 'the periods are changed': [(R, 'if period b = 1 then early', 'if period b = 2 then early'), (S, 'if j.period = 1 then', 'if j.period = 2 then')], 'an unknown loss is none': [(R, '(loss b p = 0 || loss b p = 1)', '(loss b p <= 1)'), (S, '(l = 0 || l = 1)', '(l <= 1)'), (S, 'seen + l;', 'seen + (if l = 1 then 1 else 0);')],
 'a density of 0 is not known': [(R, '&& 0 <= density b p', '&& 1 <= density b p'), (S, '0 <= value_of s j 5 p', '1 <= value_of s j 5 p'), (S, '&& 0 <= d then', '&& 1 <= d then'), (S, '&& 0 <= x then', '&& 1 <= x then')],
 'a loss counts without a density': [(R, 'cell_of b p = c && both_known b p && loss b p = 1', 'cell_of b p = c && loss b p = 1'), (S, 'if l = 1 && 0 <= value_of s j 5 p then', 'if l = 1 then')],
 'the density counts without a loss': [(R, 'cell_of b p = c && both_known b p then density', 'cell_of b p = c && 0 <= density b p then density'), (S, 'if (l = 0 || l = 1) && 0 <= d then d', 'if 0 <= d then d')],
 'the cells ask for the forest': [(R, '| Counted c -> if inside b p = 1', '| Counted c -> if able b p'), (S, '| Counts -> let l = loss_of s j p in if (l', '| Counts -> let l = loss_of s j p in if value_of s j 2 p = 1 && (l'), (S, 'both_known_def b p);\n  if value_of s j 0', 'both_known_def b p; able_def b p; start_def b p);\n  if value_of s j 0')],
 'actual minus predicted': [(O, 'sum b (Expected c) - area (sum b (Lost c))', 'area (sum b (Lost c)) - sum b (Expected c)'), (P, 'predicted - actual', 'actual - predicted')],
 'a pixel has 900 square metres': [(R, '625_000_000 * n', '900_000_000 * n')],
 # Section 5.
 'early before late': [(R, 'if late = 1 then 3 else if late = -1 then -1 else if early = 1 then 2', 'if early = 1 then 2 else if late = 1 then 3 else if late = -1 then -1')], 'late unknown and early lost is 2': [(R, 'else if late = -1 then -1 else if early = 1 then 2', 'else if early = 1 then 2 else if late = -1 then -1')],
 'early unknown is the first': [(R, 'else if early = -1 then -1 else first', 'else first')], '2 and 3 are changed': [(R, 'if late = 1 then 3 else if late = -1 then -1 else if early = 1 then 2', 'if late = 1 then 2 else if late = -1 then -1 else if early = 1 then 3')],
 'the start is the first year': [(R, 'code (first b p)', 'code (start b p)'), (P, 'code (value_of s m.j 1 p)', 'code (value_of s m.j 2 p)'), (P, 'first_def b p;', 'start_def b p;')],
 # Section 6.
 'the district is not limited to forest': [(R, 'inside b p = 1 && start b p = 1', 'inside b p = 1'), (S, 'value_of s j 0 i = 1 && value_of s j 2 i = 1', 'value_of s j 0 i = 1')], 'forest outside counts': [(R, 'inside b p = 1 && start b p = 1', 'start b p = 1'), (S, 'value_of s j 0 i = 1 && value_of s j 2 i = 1', 'value_of s j 2 i = 1')],
 'an unknown start counts': [(R, 'inside b p = 1 && start b p = 1', 'inside b p = 1 && start b p <> 0'), (S, 'value_of s j 2 i = 1 then', 'value_of s j 2 i <> 0 then')],
 'a half is rounded down': [(R, 'div (2Z * a + b) (2Z * b)', 'div (2Z * a + b - 1Z) (2Z * b)')], 'no rounding': [(R, 'div (2Z * a + b) (2Z * b)', 'div a b')], 'thousandths': [(R, 'rounded (1_000_000Z *', 'rounded (1_000Z *')],
 'no figure is 0': [(R, '-1_000_000_000_000_000_000Z', '0Z')], 'the error is a part of the prediction': [(R, 'Quotient.millionths (difference b) (area (sum b Seen))', 'Quotient.millionths (difference b) (sum b Predicted)'), (P, 'Quotient.millionths (d.predicted - observed) observed', 'Quotient.millionths (d.predicted - observed) d.predicted')],
 'the difference the other way': [(R, 'sum b Predicted - area (sum b Seen)', 'area (sum b Seen) - sum b Predicted'), (P, 'd.predicted - observed', 'observed - d.predicted')],
 'the two shares are changed': [(O, 'numbers = [observed_share b]', 'numbers = [predicted_share b] '), (O, 'numbers = [predicted_share b] }\n', 'numbers = [observed_share b] }\n'), (P, 'numbers = [Quotient.millionths observed eligible]', 'numbers = [Quotient.millionths  d.predicted eligible]'), (P, 'numbers = [Quotient.millionths d.predicted eligible]', 'numbers = [Quotient.millionths observed eligible]')],
 # The file and what is refused.
 'the highest byte first': [(I, 'Map_spec.byte b i + 256 * Map_spec.byte b (i + 1) + 65_536 * Map_spec.byte b (i + 2) + 16_777_216 * Map_spec.byte b (i + 3)', 'Map_spec.byte b (i + 3) + 256 * Map_spec.byte b (i + 2) + 65_536 * Map_spec.byte b (i + 1) + 16_777_216 * Map_spec.byte b i'),
   (IN, 'byte_of s i + 256 * byte_of s (i + 1) + 65_536 * byte_of s (i + 2) + 16_777_216 * byte_of s (i + 3)', 'byte_of s (i + 3) + 256 * byte_of s (i + 2) + 65_536 * byte_of s (i + 1) + 16_777_216 * byte_of s i')],
 'pixels have no sign': [(I, 'if v < 2_147_483_648 then v else v - 4_294_967_296', 'v'), (IN, 'if v < 2_147_483_648 then v else v - 4_294_967_296', 'v')], 'the first numbers have no sign': [(I, 'if Bigint.( < ) v 9_223_372_036_854_775_808Z then v else Bigint.sub v 18_446_744_073_709_551_616Z', 'v'), (IN, 'if Bigint.( < ) v 9_223_372_036_854_775_808Z then v else Bigint.sub v 18_446_744_073_709_551_616Z', 'v')],
 'early and late are changed in the file': [(I, 'if m = 3 then 3 * n else if m = 4 then 4 * n', 'if m = 3 then 4 * n else if m = 4 then 3 * n'), (IN, 'if m = 3 then 3 * j.n else if m = 4 then 4 * j.n', 'if m = 3 then 4 * j.n else if m = 4 then 3 * j.n')],
 'columns before rows': turned('Rows', 'Columns'), 'pixels before rows and columns': [(I, SPEC['Rows'] + SPEC['Columns'] + SPEC['Pixels'], SPEC['Pixels'] + SPEC['Rows'] + SPEC['Columns']), (IN, CODES['Rows'] + CODES['Columns'] + CODES['Pixels'], CODES['Pixels'] + CODES['Rows'] + CODES['Columns'])], 'period before pixels': turned('Pixels', 'Period'), 'hectares before period': turned('Period', 'Hectares'), 'whole before hectares': turned('Hectares', 'Whole'),
 'the length before the sizes': [(I, SPEC['Size'] + SPEC['Length'], SPEC['Length'] + SPEC['Size']), (IN, LAST, """    if not (Bigint.equal (Bigint.of_int length) (Bigint.add 136Z (Bigint.mul 24Z places))) then Some Length
    else if size < 6 then Some (Size size)
    else let value = wrong_value_of s j 0 in if value < 6 then Some (Value value) else None end""")],
 'one pixel less is allowed': [(I, 'Bigint.( < ) 16_777_216Z (places b)', 'Bigint.( <= ) 16_777_216Z (places b)'), (IN, 'Bigint.( < ) 16_777_216Z places', 'Bigint.( <= ) 16_777_216Z places')],
 '1 hectare is refused': [(I, 'from_to 1Z (head b 3) 1_000_000Z', 'from_to 2Z (head b 3) 1_000_000Z'), (IN, 'from_to_def 1Z (head b 3) 1_000_000Z', 'from_to_def 2Z (head b 3) 1_000_000Z'), (IN, 'Bigint.( < ) hectares 1Z', 'Bigint.( < ) hectares 2Z')],
 'a million hectares are refused': [(I, 'from_to 1Z (head b 3) 1_000_000Z', 'from_to 1Z (head b 3) 999_999Z'), (IN, 'from_to_def 1Z (head b 3) 1_000_000Z', 'from_to_def 1Z (head b 3) 999_999Z'), (IN, 'Bigint.( < ) 1_000_000Z hectares', 'Bigint.( < ) 999_999Z hectares')],
 'inside may be -1': [(I, 'if m = 0 then v = 0 || v = 1 else', 'if m = 0 then -1 <= v && v <= 1 else'), (IN, 'if m = 0 then v = 0 || v = 1 else', 'if m = 0 then -1 <= v && v <= 1 else')], 'the density -2 is refused': [(I, 'then -2 <= v && v', 'then -1 <= v && v'), (IN, 'then -2 <= v && v', 'then -1 <= v && v')],
 'the density may be a pixel more': [(I, 'v <= 625_000_000 else', 'v <= 625_000_001 else'), (IN, 'v <= 625_000_000 else', 'v <= 625_000_001 else'), (S, '625_000_000', '625_000_001')],
 'only the rows of the maps are compared': [(I, ' && Bigint.equal (head b (6 + 2 * m)) (head b 1)', ''), (IN, ' && Bigint.equal (head_of s (6 + 2 * m)) (head_of s 1)', '')],
 # What is written.
 'the bytes of a number are turned round': [(O, '[low v; low (rest v); low (rest (rest v)); low (rest (rest (rest v)))]', '[low (rest (rest (rest v))); low (rest (rest v)); low (rest v); low v]')], 'the two maps are changed': [(O, 'if i < pixels b then number_at b i else code_at b (i - pixels b)', 'if i < pixels b then code_at b i else number_at b (i - pixels b)'),
   (P, '    ghost_ (number_at_def b i; inside_def b i);\n    if value_of s m.j 0 i = 1 then number_of (ghost_ b) m.numbers (cell_at (ghost_ b) m.j m.h i) else 0 end', '    ghost_ (code_at_def b i; first_def b i; early_def b i; late_def b i);\n    code (value_of s m.j 1 i) (value_of s m.j 3 i) (value_of s m.j 4 i) end'),
   (P, 'ghost_ (code_at_def b p; first_def b p; early_def b p; late_def b p);\n    code (value_of s m.j 1 p) (value_of s m.j 3 p) (value_of s m.j 4 p) end', 'ghost_ (number_at_def b p; inside_def b p);\n    if value_of s m.j 0 p = 1 then number_of (ghost_ b) m.numbers (cell_at (ghost_ b) m.j m.h p) else 0 end')],
 'a and b are changed on the page': swapped('Place.row (across b) c', 'Place.col (across b) c') + [(P, 'Bigint.of_int a; Bigint.of_int e', 'Bigint.of_int e; Bigint.of_int a')], 'actual and predicted are changed on the page': [(O, 'Bigint.of_int (area (sum b (Lost c))); Bigint.of_int (sum b (Expected c));', 'Bigint.of_int (sum b (Expected c)); Bigint.of_int (area (sum b (Lost c)));'), (P, 'Bigint.of_int actual; Bigint.of_int predicted', 'Bigint.of_int predicted; Bigint.of_int actual')],
 'the size is not on the page': [(O, '; Bigint.of_int (size b c)] }', '] }'), (P, '; Bigint.of_int (size_of (ghost_ b) m.sizes c)] }', '] }')], 'found and kept are changed': [(O, 'if k = 1 then one Found (found b (cells b)) else one Kept (kept_in b (cells b))', 'if k = 1 then one Kept (kept_in b (cells b)) else one Found (found b (cells b))'), (P, 'if k = 1 then one Found m.found_in else one Kept m.kept_in_all', 'if k = 1 then one Kept m.kept_in_all else one Found m.found_in')],
 'the last line is missing': [(O, '0 <= k && k < 8 then district_line b k', '0 <= k && k < 7 then district_line b k'), (P, 'if k < 7 then District (k + 1)', 'if k < 6 then District (k + 1)'), (P, 'District k -> 0 <= k && k < 8', 'District k -> 0 <= k && k < 7'), (P, '(k : {k : int | 0 <= k && k < 8}) : {t : step | is_step b (District k) t}', '(k : {k : int | 0 <= k && k < 7}) : {t : step | is_step b (District k) t}')],
 'a line ends with a blank': [(O, 'match l with [] -> 10 :: after', 'match l with [] -> 32 :: 10 :: after'), (P, 'match l with [] -> 10 :: after', 'match l with [] -> 32 :: 10 :: after')],
 'residual is misspelt': word('residual', 'residuel'), 'observed_share has a blank': word('observed_share', 'observed share'), 'side is Side': word('side', 'Side'), 'density is misspelt': word('density', 'densty'), 'every refusal says length': [(O, 'Some why -> refusal why', 'Some _ -> refusal Length'), ('whole_laws', 'page_ = refusal why', 'page_ = refusal Length')], 'a wrong value is said as a size': [(O, 'Some why -> refusal why', 'Some why -> refusal (match why with Value m -> Size m | w -> w)'), ('whole_laws', 'page_ = refusal why', 'page_ = refusal (match why with Value m -> Size m | w -> w)')],
 'OUT of a refused file is 7': [(O, 'match refused b with Some _ -> []', 'match refused b with Some _ -> [7]'), ('whole_laws', 'out_ = [] }', 'out_ = [7] }')], 'refused is misspelt': word('refused ', 'refuse '), 'hectares is hectare': word('hectares', 'hectare'), 'value is values': word('value ', 'values '),
}

CODE = {
 'a square of the machine': [(P, 'let full = whole (Bigint.mul (Bigint.of_int z.g_) (Bigint.of_int z.g_)) in', 'let full = z.g_ * z.g_ + 1 in')], 'the root starts too low': [(P, '(10_000 * j.hectares)) 100_000)', '(10_000 * j.hectares)) 10_000)')],
 'exactly 99.9% is enough': [(K, '999 * t < 1000 * v', '999 * t <= 1000 * v')], 'a tie goes north': [(C, 'Int.Refined.div (2 * i + 1 + g) (2 * g)', 'Int.Refined.div (2 * i + g) (2 * g)')], 'the largest is the last': [(K, 'if l < v then v else l) (if', 'v) (if')], 'the last cell is not looked at': [(K, 'if i = n then k else begin\n', 'if i = n - 1 then k else begin\n')],
 'the last pixel is left out': [(S, 'if i = n then a else begin', 'if i = n - 1 then a else begin')], 'the last pixel is left out of the district': [(S, 'if i = n then d else begin', 'if i = n - 1 then d else begin')], 'the sum is set and not added': [(S, 'Owned_array.set_int a c (v + x)) end', 'Owned_array.set_int a c x) end')],
 'the first map for the start': [(S, 'value_of s j 2 i = 1', 'value_of s j 1 i = 1')], 'the other period': [(S, 'if j.period = 1 then value_of s j 3 p', 'if j.period = 1 then value_of s j 4 p')], 'an unknown loss counts': [(S, '| Counts -> let l = loss_of s j p in if (l = 0 || l = 1) &&', '| Counts -> let l = loss_of s j p in if')],
 'unjudged is not counted': [(S, '{ d with unjudged = d.unjudged + 1 }', 'd')], 'the counted pixels are the size': [(P, 'item (ghost_ b) (ghost_ Counts) m.counted c', 'item (ghost_ b) (ghost_ Counts) m.sizes c')], 'the cells in the wrong row': [(P, 'nearest_of z.g_ r)) (Bigint.of_int z.wide)', 'nearest_of z.g_ r)) (Bigint.of_int j.w)')],
 'the number is that of the row': [(P, 'cell_at (ghost_ b) m.j m.h i) else 0', '0) else 0')], 'the maps are not looked at': [(IN, 'let value = wrong_value_of s j 0 in', 'let value = 6 in')], 'the density is not looked at': [(IN, 'let value = wrong_value_of s j 0 in', 'let value = wrong_value_of s j 1 in')], 'a byte too far is read': [(IN, 'if 0 <= i && i < View.length s then', 'if 0 <= i && i <= View.length s then')],
 'the length is not looked at': [(IN, 'if length < 136 then Some Length\n  else if', 'if length < 0 then Some Length\n  else if')], 'an area of the machine': [(IN, 'let places = Bigint.mul h w in', 'let places = Bigint.of_int (whole h * whole w) in')], 'the residual without its sign': [(P, 'Bigint.of_int (predicted - actual)', 'Bigint.of_int (abs (predicted - actual))')],
 'the last cell is not on the page': [(P, 'if c = n then begin let t = residual_out', 'if c = n - 1 then begin let t = residual_out')], 'a line twice': [(P, 'let later = if k < 2 then Head (k + 1) else Cells 0 in', 'let later = if k < 2 then Head k else Cells 0 in')],
 'the last number of OUT is missing': [(P, 'if i < 2 * m.j.n then Bytes', 'if i < 2 * m.j.n - 1 then Bytes')], 'a number of OUT twice': [(P, '(four (item_of s (ghost_ b) m i), { i = i + 1 })', '(four (item_of s (ghost_ b) m i), { i })')], 'the code from the wrong map': [(P, '(value_of s m.j 3 p) (value_of s m.j 4 p)', '(value_of s m.j 4 p) (value_of s m.j 3 p)')],
}

READ, CLOSE = 'In_channel.with_open_bin file In_channel.input_all', 'numbers (Program.first_number (ghost_ b)); close_out ch;'
# The bytes of a larger file are altered: [n] is the number of pixels.
def altered(test, other): return [('run', READ, f'(let s = {READ} in if String.length s <= 5000 then s else let n = (String.length s - 136) / 24 in String.mapi (fun i c -> if {test} then {other} else c) s)')]
RUNNER = {
 'the input is cut at the largest size': [('run', READ, f'(let s = {READ} in String.sub s 0 (min 402_653_320 (String.length s)))')],
 'OUT is removed after an exception': [('run', 'close_out_noerr stdout; exit 3', 'close_out_noerr stdout; (match Sys.argv with [| _; _; out |] -> (try Sys.remove out with _ -> ()) | _ -> ()); exit 3')],
 'an error in saying ends with 2': [('run', 'try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')], 'words are said again at the end': [('run', 'with _ -> close_out_noerr stderr', 'with _ -> ()')],
 'early is ignored in larger files': altered('136 + 12 * n <= i && i < 136 + 16 * n', "'\\000'"), 'the density 7 is 8 in larger files': altered("136 + 20 * n <= i && c = '\\007'", "'\\008'"), 'the arrays print a line': [('run', 'let rows = Fill.blank', 'let () = print_endline "made" in let rows = Fill.blank')],
 'a refusal ends with 0': [('run', 'close_out stdout; exit 2', 'close_out stdout; exit 0')], 'other words end with 0': [('run', 'say "judged IN OUT"; exit 1', 'say "judged IN OUT"; exit 0')], 'an exception ends with 2': [('run', 'close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 2')],
 'the page is tried again at the end': [('run', 'close_out_noerr stdout; exit 3', 'exit 3')], 'nothing is caught': [('run', '  with why ->\n', '  with Not_found as why ->\n')], 'a full stack is not caught': [('run', 'Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->')],
 'the bytes are turned round': [('run', '(Char.chr v)) l; numbers later', '(Char.chr v)) (List.rev l); numbers later')], 'a line feed becomes two characters': [('run', 'print_char (Char.chr c)) l; lines', '(if c = 10 then print_char (Char.chr 13)); print_char (Char.chr c)) l; lines')],
 'OUT is not closed': [('run', CLOSE, 'numbers (Program.first_number (ghost_ b));')], 'an error in closing is hidden': [('run', CLOSE, CLOSE.replace('close_out ch', 'close_out_noerr ch'))], 'an error of the page is hidden': [('run', 'lines (Program.first_line (ghost_ b)); close_out stdout)', 'lines (Program.first_line (ghost_ b)); close_out_noerr stdout)')],
 'OUT is made before the answer': [('run', '      let s = ' + READ, '      let s = ' + READ + ' in let () = close_out (open_out_bin out)')], 'OUT is opened before the reading': [('run', '      let s = ' + READ, '      let () = close_out (open_out_bin out) in let s = ' + READ)],
 'an old file is kept behind': [('run', 'open_out_bin out in', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out in')], 'the length is asked first': [('run', READ, 'In_channel.with_open_bin file (fun ch -> really_input_string ch (in_channel_length ch))')],
 'a part of a large file': [('run', READ, f'(let s = {READ} in String.sub s 0 (min 20_000_000 (String.length s)))')], 'no page': [('run', 'lines (Program.first_line (ghost_ b)); close_out stdout)', 'ignore lines)')],
}
# The first takes far too long on many cells, of which the proofs say nothing either. The others are steps with something left to do after the call, which fills the stack on a large map. What is left never changes the result, but the compiler cannot know it.
TESTS = {
 'the largest size anew for each cell': [(K, '(if kept_of (ghost_ b) uncut t full (size_of (ghost_ b) a i) (ghost_ i) then k + 1 else k) end',
   '(let t = (ghost_ (largest_def b 0; found_def b 0); tops_of (ghost_ b) a n 0 0 0).top_ in if kept_of (ghost_ b) uncut t full (size_of (ghost_ b) a i) (ghost_ i) then k + 1 else k) end')],
 'the values fill the stack': [(IN, 'then map_right_of s j m (ghost_ all) (n - 1) else false', 'then (let t = map_right_of s j m (ghost_ all) (n - 1) in if n < 0 then false else t) else false')],
 'the cells fill the stack': [(K, 'kept_all (ghost_ b) uncut t full a n (i + 1) (if kept_of (ghost_ b) uncut t full (size_of (ghost_ b) a i) (ghost_ i) then k + 1 else k) end', 'let r = kept_all (ghost_ b) uncut t full a n (i + 1) (if kept_of (ghost_ b) uncut t full (size_of (ghost_ b) a i) (ghost_ i) then k + 1 else k) in if i < 0 then 0 else r end')],
 'the page fills the stack': [(P, 'let t = cell_out (ghost_ b) m n (c + 1) in', 'let t = cell_out (ghost_ b) m n (c + 1) in let t = if c < 0 then { t with chars = [] } else t in')],
}
UNTRUE = 'let[@axiom] untrue (x : int) : {u : unit | x = 0} = ()'
FALSE = "let last (b : Input_spec.bytes) : {u : unit | Iarray.length b = 7} = raise Not_found"
# The file, what is added at its end or changed in it, and what build.sh says.
BUILD = {'an own file': ('native/judged/keep.ml', UNTRUE, None), 'a file of laws': ('native/judged/whole_laws.ml', UNTRUE, None), 'trees/made.ml': ('native/trees/made.ml', UNTRUE, None), 'zones/walk_spec.ml': ('native/zones/walk_spec.ml', UNTRUE, None),
 'library/fill.ml': ('native/library/fill.ml', UNTRUE, None), 'land_cover_years/digits.ml': ('native/land_cover_years/digits.ml', UNTRUE, None), 'the array library': ('.tools/vox/verification/library/vox_iarray.ml', UNTRUE, 'the array library of Vox has changed'),
 'trusted.py': ('native/trusted.py', ('import pathlib', 'raise SystemExit("no")\nimport pathlib'), 'trusted.py did not finish'),
 'a last theorem that raises': ('native/judged/whole_laws.ml', FALSE, None), 'the contract is false and raises': ('native/judged/whole_laws.ml', ('let (everything @ total) (s : string) (r : {r : rooms | has_room (plan s) r}) :', 'let everything (s : string) (r : {r : rooms | has_room (plan s) r}) : {o : output | o.page_ === []} = raise Not_found\nlet (everything_else @ total) (s : string) (r : {r : rooms | has_room (plan s) r}) :'), None),
 'a theorem in the code that raises': ('native/judged/keep.ml', FALSE.replace('Input_spec.', ''), 'not total: keep last', 'marks'), 'a theorem in the code that runs for ever': ('native/judged/place.ml', 'let rec last (x : int) : {u : unit | x = 0} = last x', 'not total: place last', 'marks'), 'a constant theorem that raises': ('native/judged/program.ml', 'let last : {n : int | n = n + 1} = raise Not_found', 'not total: program does something at the start, a constant', 'marks'),
 'the program ends before it starts': ('native/judged/program.ml', 'let () = if Array.length Sys.argv = 9 then exit 2', 'not total: program does', 'marks'), 'blank prints': ('native/library/fill.ml', ('  fun n v -> (Iarray', '  fun n v -> if n = 77 then print_endline "refused pixels"; (Iarray'), 'not total: fill blank is another function', 'marks'),
 'a step without a name in a module': ('native/judged/place.ml', ('module Exact = struct\n', 'module Exact = struct\n  let () = if Sys.file_exists "stop" then exit 2\n'), 'not total: place does something at the start, a let without a name', 'marks'),
 'a pair at the start': ('native/judged/keep.ml', 'module Inner = struct let (_, _) = 1, exit 2 end', 'not total: keep does something at the start, a let without a name', 'marks'),
 'a constant in a module that prints': ('native/judged/keep.ml', 'module Inner = struct\n  let one =\n    print_newline (); fun (x : int) -> x\nend', 'not total: keep does something at the start, a constant', 'marks'),
 'a second blank': ('native/library/fill.ml', "let blank : ('a : immutable_data). (n : {n : int | 0 <= n}) -> (v : 'a) @ immutable total -> {r : 'a iarray | Iarray.length r = n} =\n  fun n v -> if n = 77 then print_newline (); (Iarray.init : int -> local_ (int -> 'a) -> 'a iarray) n (fun _ -> v)", 'not total: fill blank is made 2 times', 'marks'),
 'a compiler that accepts everything': ('native/judged/keep.ml', '(* *)', 'not the known compiler or solver', 'VOX'), 'a script that accepts everything': ('native/areas/voxc', ('-extension refinement_types', '-smt-assume-verified -extension refinement_types'), 'not the known compiler or solver'),
 'a solver of another kind': ('native/judged/keep.ml', '(* *)', 'not the known compiler or solver', 'z3'),
 'a file of laws that is gone': ('native/judged/build.sh', ('read_laws refusal_laws point_laws', 'read_laws refusal_laws'), 'Unbound module', 'gone'),
 'OUT is not made absolute': ('native/judged/build.sh', ('; out=$(cd "$out" && pwd)', ''), 'No such file or directory', 'OUT')}

ORDER = [m for k in ('trusted', 'library', 'years', 'zones', 'trees', 'code', 'laws') for m in names(k)]; PROVED = [m for m in ORDER if m not in names('trusted')]
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*PROVED, 'run']}
# The files whose names stand in the text of a file, comments included, so rather too many than too few.
NEEDS = {m: {n for n in PROVED if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}
def needing(changed):
    """The changed files and all that use them, also through others, in the order of build.sh. The rest is as build.sh has left it: a file
    that uses none of these has the same input, and so the same proofs."""
    found = set(changed)
    while more := {m for m in TEXT if NEEDS[m] & found} - found: found |= more
    return [m for m in PROVED if m in found]

def changed(kind, name, changes):
    texts = {}
    for file, old, new in changes:
        s = texts.get(file, TEXT[file])
        if old not in s: raise SystemExit(f'{name}: {file}.ml has no "{old}"')
        texts[file] = s.replace(old, new)
    return texts
def folder_of(kind, name, texts):
    folder = built / 'breaks' / re.sub(r'\W', '_', kind + name); shutil.rmtree(folder, ignore_errors=True); folder.mkdir(parents=True)
    for f in built.iterdir():
        if f.is_file() and f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy(f, folder)
    again = needing(texts)
    for m in again:
        for end in ('cmi', 'cmx', 'o'): (folder / f'{m}.{end}').unlink()    # so that nothing old can be used
    for m, s in texts.items(): (folder / f'{m}.ml').write_text(s)
    return folder, again
def compiled(folder, again):
    """The first file that is not accepted, and what is said of it."""
    for m in again:
        r = subprocess.run([native / 'areas/voxc', '-O3', '-c', f'{m}.ml'], cwd=folder, capture_output=True, text=True)
        if r.returncode: return m, r.stderr
    return None, ''

def vox(kind, name, changes):
    folder, again = folder_of(kind, name, changed(kind, name, changes)); at, said = compiled(folder, again); shutil.rmtree(folder)
    refused = 'Refinement could not be proved' in said or 'Refinement solver' in said or kind == 'CODE' and ('decreases' in said or 'is expected to be total' in said)
    good = bool(at) and refused and (kind == 'CODE' or at in LAWS)
    errors = said[:said.find('Error:')]; where = re.findall(r'File "(\S+)", lines? (\d+)', errors)
    return good, f'{kind} {name}: ' + ('NOT REJECTED' if not at else ('Vox, ' if good else 'NOT AS IT SHOULD: ') + (f'{where[-1][0]} line {where[-1][1]}' if where else said[:300]) + ('' if good else ' ' + said[len(errors):][:300]))

def tested(kind, name, changes):
    """Changes that no proof can see. The program is built again and the tests have to see them."""
    folder, again = folder_of(kind, name, changed(kind, name, changes)); at, said = compiled(folder, [m for m in again if m not in LAWS]); objects = [m + '.cmx' for m in ORDER if m not in LAWS]
    r = subprocess.run([native / 'areas/voxc', '-O3', *objects, 'run.ml', '-o', 'judged'], cwd=folder, capture_output=True, text=True)
    if at or r.returncode: shutil.rmtree(folder); return False, f'{kind} {name}: NOT BUILT {(said or r.stderr)[:400]}'
    r = subprocess.run([sys.executable, '-I', here / 'runner_test.py', folder / 'judged'], capture_output=True, text=True)
    shutil.rmtree(folder); wrong = [l for l in r.stdout.split('\n') if l.startswith('WRONG')]
    return r.returncode != 0 and bool(wrong), f'{kind} {name}: ' + (f'runner_test.py, {len(wrong)} wrong, first {wrong[0][6:70]}' if r.returncode and wrong else 'NOT SEEN ' + r.stderr[-200:])

def build(kind, name, change):
    """build.sh on a copy of all the sources that it reads, with one change. Without words of its own it has to name the file."""
    file, text, want, *more = change; top = built / 'breaks' / re.sub(r'\W', '_', kind + name); copy = top / 'native'; shutil.rmtree(top, ignore_errors=True); copy.mkdir(parents=True)
    for d in ('judged', 'trees', 'library', 'land_cover_years', 'zones', 'areas'): shutil.copytree(native / d, copy / d, ignore=shutil.ignore_patterns('__pycache__'))
    shutil.copy(native / 'trusted.py', copy); shutil.copytree(native.parent / '.tools/vox/verification/library', top / '.tools/vox/verification/library')
    old = (top / file).read_text()
    if isinstance(text, str): new = old + '\n' + text + '\n'
    elif text[0] in old: new = old.replace(*text, 1)
    else: raise SystemExit(f'{name}: {file} has no "{text[0]}"')
    (top / file).write_text(new); want = want or file + ':'
    compiler = os.environ.get('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); env = {k: v for k, v in os.environ.items() if k != 'OUT'} | {'VOX': compiler, 'ONLY': 'proof'}
    def script(name, *words): p = top / name; p.write_text('#!/bin/sh\nexec "' + '" "'.join(words) + '" "$@"\n'); p.chmod(0o755); return str(p)
    if more == ['VOX']: env['VOX'] = script('ocamlopt', compiler, '-smt-assume-verified')
    if more == ['z3']: script('z3', shutil.which('z3')); env['PATH'] = f'{top}:{env["PATH"]}'
    if more == ['marks']: (copy / 'trusted.py').write_text('print("0 allowed, 0 not allowed")\n')  # may refuse the same, and then marks.py would not be asked
    if more == ['OUT']: env |= {'OUT': 'here', 'ONLY': ''}
    if more == ['gone']:  # the folder has all compiled files of the last build
        (copy / 'judged/point_laws.ml').unlink(); shutil.copytree(built, copy / 'build/judged_proof', ignore=shutil.ignore_patterns('breaks'))
    r = subprocess.run([copy / 'judged/build.sh'], capture_output=True, text=True, env=env, cwd=top); shutil.rmtree(top)
    said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None); good = r.returncode != 0 and said is not None
    return good, f'{kind} {name}: ' + ('build.sh, ' + said[:120] if good else 'NOT REFUSED ' + (r.stdout + r.stderr)[-300:])

if __name__ == '__main__':
    # The build has to be that of these files: every text is the same, and every object is newer than its text.
    for m in TEXT:
        if (here / f'{m}.ml').exists() and (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
        if m != 'run' and not all((built / f'{m}.{e}').exists() and (built / f'{m}.{e}').stat().st_mtime >= (built / f'{m}.ml').stat().st_mtime for e in ('cmi', 'cmx', 'o')): sys.exit(f'{m} is not built to the end: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    work = [(f, k, n, c) for f, k, t in ((vox, 'BOTH', BOTH), (vox, 'CODE', CODE), (tested, 'RUNNER', RUNNER), (tested, 'TESTS', TESTS), (build, 'BUILD', BUILD)) for n, c in t.items() if part in n or part == k]
    # Every text to change is there: seen before the first long run.
    for f, k, n, c in work: f is build or changed(k, n, c)
    with ThreadPoolExecutor(2) as pool:
        done = []
        for good, line in pool.map(lambda w: w[0](*w[1:]), work): done.append(good); print(line, flush=True)
    print(f'{len(done)} mistakes, {sum(done)} rejected as they should be: ' + ', '.join(f'{sum(w[1] == k for w in work)} {k}' for k in ('BOTH', 'CODE', 'RUNNER', 'TESTS', 'BUILD'))); sys.exit(not all(done))

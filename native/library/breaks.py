"""Deliberate mistakes in the blocks, their instances and their uses. Vox has to reject each, with a
proof that fails. Those in a definition have to break a law, the code, an example or an instance. Needs `build.sh` first."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/library'
ORDER = [p for p in (here/'order.txt').read_text().split() if p.startswith('library/')]
PARTS = {p.rsplit('/', 1)[1]: here.parent/f'{p}.ml' for p in ORDER}
CHANGES = {
 # levels: code
 'puts equality on the wrong side': ('levels', 'if at_cut s k then b <= x else b < x', 'if at_cut s k then b < x else b <= x'),
 'gives a missing value the lowest level': ('levels', 'then climb s x 0 else s.missing', 'then climb s x 0 else 0'),
 'does not check the order of the cuts': ('levels', '= Iarray.length s.bounds && in_order s (Iarray.length s.bounds) then', '= Iarray.length s.bounds then'),
 'does not check the number of sides': ('levels', 'if Iarray.length s.above = Iarray.length s.bounds && in_order', 'if in_order'),
 'lets two equal cuts pass': ('levels', '(a < b || (a = b && at_cut', '(a <= b || (a = b && at_cut'),
 'counts one cut too few': ('levels', 'climb s x (k + 1)', 'climb s x k'),
 # levels: definition
 'definition counts the cuts that are not passed': ('levels', 'if passes s x (k - 1) then 1 else 0) else 0', 'if passes s x (k - 1) then 0 else 1) else 0'),
 'definition has cuts in falling order': ('levels', 'item s.bounds k < item s.bounds (k + 1)\n', 'item s.bounds k > item s.bounds (k + 1)\n'),
 # codes
 'reads the table one line off': ('codes', 'let i = c - t.first in\n', 'let i = c - t.first + 1 in\n'),
 'gives an unknown code the answer 0': ('codes', 'Iarray.Refined.get t.answers i else t.other', 'Iarray.Refined.get t.answers i else 0'),
 # rounding and means
 'rounds negative numbers towards 0': ('rounding', 'if r < 0 then q - 1 else q', 'q'),
 'rounds halves down': ('rounding', 'if r + r >= d then', 'if r + r > d then'),
 'rounds negative halves down': ('rounding', 'if r + r < -d then', 'if r + r <= -d then'),
 'swaps the two roundings': ('rounding', 'match how with Down -> Exact.down n d q | Nearest -> Exact.nearest', 'match how with Nearest -> Exact.down n d q | Down -> Exact.nearest'),
 'counts missing values in the mean': ('means', 'if there then n + 1 else n', 'n + 1'),
 'adds missing values to the sum': ('means', 'if there then s + v else s', 's + v'),
 'takes the sum of some for the sum of all': ('means', 'if n = j - i then s else missing', 'if 0 < n then s else missing'),
 'ignores the least number of values': ('means', 'if 0 < n && least <= n then begin', 'if 0 < n then begin'),
 'divides by the number of places': ('means', 'let q = divide how s n in', 'let q = divide how s (if i < j then j - i else 1) in'),
 'allows values that overflow the sum': ('means', '-1_000_000_000_000 <= r.low && r.high <= 1_000_000_000_000\n', '-10_000_000_000_000_000 <= r.low && r.high <= 10_000_000_000_000_000\n'),
 # best
 'takes the last of equal places': ('best', '| First -> i < k\n     |', '| First -> i > k\n     |'),
 'takes the largest key': ('best', 'let q = g k in p < q', 'let q = g k in p > q'),
 'takes the smallest score for the largest': ('best', 'else if u.largest then y < x', 'else if u.largest then x < y'),
 'lets a missing score win': ('best', 'if is_present u.range x && (b < 0', 'if (b < 0'),
 'definition forgets the best so far': ('best', '|| better u score key (n - 1) b then n - 1\n', '|| better u score key b (n - 1) then n - 1\n'),
 # mode
 'gives a tie to the later code': ('mode', 'if v < x then\n', 'if v <= x then\n'),
 'stops at half of the places': ('mode', 'if Iarray.length a < 2 * x then', 'if Iarray.length a <= 2 * x then'),
 'takes the winner for its code': ('mode', 'if w < 0 then missing else get order w\n', 'if w < 0 then missing else w\n'),
 'definition lets a code without votes win': ('mode', 'range = { low = 1;', 'range = { low = 0;'),
 'definition takes the least frequent code': ('mode', 'Best.largest = true', 'Best.largest = false'),
 'counts missing values as present': ('mode', 'if known r a i then votes', 'if i >= 0 then votes'),
 'definition takes the values with the fewest votes': ('mode', '{ Best.largest = true; tie = Best.Smallest_key', '{ Best.largest = false; tie = Best.Smallest_key'),
 # shares
 'takes a percent for a hundredth of one': ('shares', '| Per_ten_thousand -> part * 10_000 | Per_million', '| Per_ten_thousand -> part * 100 | Per_million'),
 'divides by a whole of 0': ('shares', 'if 0 <= part && 0 < whole then begin\n    let n', 'if 0 <= part then begin\n    let n'),
 'allows parts that overflow': ('shares', '| Per_million -> 4_000_000_000_000\n', '| Per_million -> 5_000_000_000_000\n'),
 # what the examples and further laws fix
 'definition rounds the mean down whatever is asked': ('means', 'then rounds how (sum', 'then rounds Down (sum'),
 'takes one of the wanted values for enough': ('means', 'least <= count r a i j then rounds', '1 <= count r a i j then rounds'),
 'gives no scale for two cuts at one bound': ('levels', '(a < b || (a = b && at_cut s (k - 2) && not (at_cut s (k - 1))))', '(a < b)'),
 'refuses every scale': ('levels', '    Some g\n', '    None\n'),
 'takes the missing number for one that the values can give': ('means', '(missing : {m : int | Exact.outside r.low r.high (j - i) m})', '(missing : int)'),
 'takes the missing code for one that is not in the list': ('mode', '(missing : {m : int | not (listed order m (Iarray.length order))})', '(missing : int)'),
 'counts one vote too many': ('mode', 'ghost_ (votes_def a c 0);\n  tally a c 0 0', 'ghost_ (votes_def a c 0);\n  tally a c 0 1'),
 'skips the listed codes': ('mode', 'then s else s + 1', 'then s + 1 else s'),
 'reads the keys in the order of the values': ('mode', '{v : int | v = key i} = get keys i in', '{v : int | v = key i} = get a i in'),
 # pairs
 'looks up the first code twice': ('pairs', 'other = t.other } b\n', 'other = t.other } a\n'),
 'gives an unknown first code the answer 0': ('pairs', 'other = t.other } b\n  else t.other', 'other = t.other } b\n  else 0'),
 'gives an unknown second code the answer 0': ('pairs', 'answers = Iarray.Refined.get t.lines i; other = t.other } b\n', 'answers = Iarray.Refined.get t.lines i; other = 0 } b\n'),
 'definition reads the columns as lines': ('pairs', '| Some l -> Codes.answer l b\n', '| Some l -> Codes.answer l a\n'),
 'definition gives an unknown first code the first line': ('pairs', '  | None -> t.other\n', '  | None -> t.first_a\n'),
 # quotients of sums
 'adds a first value without a second': ('ratios', 'is_known r.top a k && is_known r.bottom b k', 'is_known r.top a k'),
 'divides the second sum by the first': ('ratios', 'let q = divide how top bottom in', 'let q = divide how bottom (if 0 < top then top else 1) in'),
 'gives a quotient for a second sum of 0': ('ratios', '  if 0 < bottom then begin', '  if 0 <= bottom then begin'),
 'allows sums that overflow the share': ('ratios', '&& Exact.covers r.top.high (j - i) (Shares.most u)}', '}'),
 'definition adds places with one value': ('ratios', '= known r.top a k && known r.bottom b k', '= known r.top a k || known r.bottom b k'),
 # instances
 'moves a drought limit': ('instances', 'two_cuts 4_000 6_000 true true', 'two_cuts 4_000 6_500 true true'),
 'moves a drought limit and its contract': ('instances', '= 7_500 && not', '= 7_600 && not'),
 'puts 50% moisture on the wrong side': ('instances', 'two_cuts 5_000 7_500 false false', 'two_cuts 5_000 7_500 true false'),
 'gives two crops no cover in rabi': ('instances', 'let t = if season = 0 then cover_kharif else if season = 1 then cover_rabi', 'let t = if season = 0 then cover_kharif else if season = 1 then cover_zaid'),
 'uses the groups of trees for farmland': ('instances', 'else if theme = 1 then farms', 'else if theme = 1 then trees'),
 'adds three weeks for four': ('instances', 'Means.total_of rain s w (w + 4) (-1)', 'Means.total_of rain s w (w + 3) (-1)'),
 'lists the groups in another order': ('instances', 'let o = [: 1; 2; 3;', 'let o = [: 2; 1; 3;'),
 'rounds the crop share to the nearest': ('instances', 'let q = Shares.share_of Rounding.Down', 'let q = Shares.share_of Rounding.Nearest'),
 # uses
 'takes the deviation from 100 as 99': ('rain_deviation', 'let q = if s = -1 then nothing else s - 100', 'let q = if s = -1 then nothing else s - 99'),
 'adds three weeks': ('rain_deviation', 'let t = Means.total_of rain weeks w (w + 4)', 'let t = Means.total_of rain weeks w (w + 3)'),
 'takes the class of plantation for shrub': ('merged_land_cover', 'usual = 5 then 12 else l)\n\nlet', 'usual = 5 then 13 else l)\n\nlet'),
 'reads the years in reverse of the codes': ('forest_gain', '=\n  Pairs.look_up codes before after', '=\n  Pairs.look_up codes after before'),
 'takes loss for gain': ('forest_loss_and_gain', '=\n  Pairs.look_up codes before after', '=\n  Pairs.look_up codes after before'),
 'counts the pixels with 0': ('yearly_forest_loss', 'Mode.votes_of pixels 1', 'Mode.votes_of pixels 0'),
 'gives no pixel for a figure of 0': ('fire_figures', 'if b < 0 then 0 else get a b', 'if b < 0 then -1 else get a b'),
 'allows any number of pixels': ('fire_figures', 'Iarray.length a <= 40_000}', 'Iarray.length a <= 50_000}'),
 'keeps a tie as trees': ('tree_mask', 'let m = Codes.look_up mask (Mode.mode_of y order (-1))', 'let m = Codes.look_up mask (Mode.mode_of y order 1)'),
 'starts the five classes at 0': ('suitability_class', 'else Levels.level_of five_good score + 1', 'else Levels.level_of five_good score'),
 'has cuts out of order': ('suitability_class', '1_500; 2_500; 3_500', '1_500; 3_500; 2_500'),
 'is one year off': ('prediction_year', 'let y = Best.best_of rule score no_key 129 in\n    if y < 0 then -1 else 1970', 'let y = Best.best_of rule score no_key 129 in\n    if y < 0 then -1 else 1971'),
 'has no longest dry spell of 0': ('dry_spell_figures', 'if b < 0 then -1 else get a b', 'if b < 0 then 0 else get a b'),
 'bounds the dry spells too low': ('dry_spell_figures', 'a 0 n n 10_000_000)', 'a 0 n n 1_000_000)'),
 'counts the wrong digit': ('drought_weeks', 'Mode.votes_of label (48', 'Mode.votes_of label (49'),
 'counts another class than trees': ('tree_share', 'Mode.votes_of map 6', 'Mode.votes_of map 7'),
 # fill
 'lets a missing place pass': ('fill', 'Some v -> ok from v | None -> false) && every', 'Some v -> ok from v | None -> true) && every'),
 'asks only the first place': ('fill', 'None -> false) && every ok a (from + 1) n', 'None -> false)'),
 'lets a place before the first pass': ('fill', '  else 0 <= from\n', '  else true\n'),
 'skips every second place': ('fill', '&& every ok a (from + 1) n\n', '&& every ok a (from + 2) n\n'),
 'takes any place where one fails': ('fill', 'let i = place ok a (k + 1) in', 'let i = k in'),
 'fills with the value of the next place': ('fill', '(put ok n (i - 1) a (f (i - 1)))', '(put ok n (i - 1) a (f (if i < n then i else i - 1)))'),
 'leaves the first place as it was': ('fill', '  if i = 0 then a else fill', '  if i <= 1 then a else fill'),
 'writes no value': ('fill', '  Owned_array.set a i v\n', '  a\n'),
 # spelled
 'lets a row run past the end': ('spelled', 'n <= Iarray.length w - k then k + n', 'n <= Iarray.length w - k + 1 then k + n'),
 'lets a row have a length below 0': ('spelled', '&& 0 <= n && n <= Iarray.length w - k then k + n', '&& n <= Iarray.length w - k then k + n'),
 'forgets the word with the length': ('spelled', 'then next w (k + 1) (item w k) else -1', 'then next w k (item w k) else -1'),
 'lets a list have a length below 0': ('spelled', 'if there w k && 0 <= item w k && item w k <= most', 'if there w k && item w k <= most'),
 'forgets the last thing': ('spelled', 'if n <= 0 then k else', 'if n <= 1 then k else'),
 'does not compare the length of a row': ('spelled', 'there w k && item w k = Iarray.length r && Fill', 'there w k && Fill'),
 'does not compare the length of a list': ('spelled', 'there w k && item w k = Iarray.length a && things', 'there w k && things'),
 'reads every thing at the same place': ('spelled', '&& things_are is one a (j + 1) (one k)\n', '&& things_are is one a (j + 1) k\n'),
 'compares only the first thing': ('spelled', 'None -> false) && things_are is one a (j + 1) (one k)', 'None -> false)'),
 'compares each number with the word before it': ('spelled', '-> item w (k + j) = v', '-> item w (k + j - 1) = v'),
 'reads a row one word late': ('spelled', 'let r = Vox_iarray.slice w (k + 1) (k + 1 + n) in', 'let r = Vox_iarray.slice w k (k + n) in'),
 'keeps the pool for a thing': ('spelled', '    Owned_array.set r j v\n', '    r\n'),
 'reads the second thing where the first is': ('spelled', 'let r = read_things is one read n (j + 1) (one k) a in', 'let r = read_things is one read n (j + 1) k a in'),
 'leaves the length out of the size of a row': ('spelled', 'row_size (r : int iarray) = plus 1 (', 'row_size (r : int iarray) = plus 0 ('),
 'leaves the length out of the size of a list': ('spelled', 'most then plus 1 (things_size size a 0)', 'most then plus 0 (things_size size a 0)'),
 'gives a size for a list that is too long': ('spelled', 'if Iarray.length a <= most then plus', 'if Iarray.length a <= most + 1 then plus'),
 # changes of the reviewer, the same in definition and code where both say it
 'gives the last failing place': [('fill', '    else begin ghost_ (every_def ok a k k); k end\n', '    else if every ok a (k + 1) (Iarray.length a) then begin ghost_ (every_def ok a k k); k end else place ok a (k + 1)\n')],
 'refuses a row of more than 1,000 numbers': [('spelled', 'if there w k then next w (k + 1) (item w k) else -1', 'if there w k && item w k <= 1_000 then next w (k + 1) (item w k) else -1'),
  ('spelled', '= plus 1 (Iarray.length r)', '= if Iarray.length r <= 1_000 then plus 1 (Iarray.length r) else -1')],
 'refuses a row of 3 that starts with 99': [('spelled', 'if there w k then next w (k + 1) (item w k) else -1', 'if there w k && not (item w k = 3 && item w (k + 1) = 99) then next w (k + 1) (item w k) else -1'),
  ('spelled', 'there w k && item w k = Iarray.length r && Fill', 'there w k && not (item w k = 3 && item w (k + 1) = 99) && item w k = Iarray.length r && Fill')],
 'refuses a list of 3 things': [('spelled', 'if there w k && 0 <= item w k &&', 'if there w k && item w k <> 3 && 0 <= item w k &&'),
  ('spelled', '-> there w k && item w k = Iarray.length a &&', '-> there w k && item w k <> 3 && item w k = Iarray.length a &&')],
 'reads a list of twice the limit': [('spelled', 'item w k <= most &&', 'item w k <= 2 * most &&'),
  ('spelled', '|| most <= Iarray.length p}', '|| 2 * most <= Iarray.length p}')],
 'takes three times for the double from place 3 on': [('array_examples', 'let[@def] twice (a : int iarray) (i : int) (v : int) = v = 2 * item a i', 'let[@def] twice (a : int iarray) (i : int) (v : int) = v = (if i > 2 then 3 else 2) * item a i'),
  ('array_examples', '(fun i -> let v = 2 * get a i in ghost_ (twice_def a i v); v) t', '(fun i -> let v = (if i > 2 then 3 * get a i else 2 * get a i) in ghost_ (twice_def a i v); v) t'),
  ('array_examples', 'item b i <> 2 * item a i}', 'item b i <> (if i > 2 then 3 else 2) * item a i}')],
 'refuses a list as long as the limit': ('spelled', 'item w k <= most &&', 'item w k < most &&'),
 # by_key: code
 'adds every line twice': ('by_key', 'let r = v + get values i in', 'let r = v + get values i + get values i in'),
 'skips the last line of a table': ('by_key', '  if i = n then a\n', '  if i >= n - 1 then a\n'),
 'loses the lines with the key 0': ('by_key', '    if 0 <= k && k < m then begin', '    if 0 < k && k < m then begin'),
 'starts every sum at 1': ('by_key', '(item values) k 0); 0) t in', '(item values) k 0); 1) t in'),
 # by_key: definition
 'adds the lines with a smaller key too': ('by_key', 'if key (n - 1) = k then value', 'if key (n - 1) <= k then value'),
 'definition starts at 1': ('by_key', 'value (n - 1) else 0) else 0', 'value (n - 1) else 0) else 1'),
 'counts every line as two': ('by_key', 'fun _ -> 1', 'fun _ -> 2'),
 'takes one key too many for all keys': ('by_key', 'key (n - 1) < m then value', 'key (n - 1) <= m then value'),
 'leaves the key 0 out of all keys': ('by_key', 'if 0 < m then all_keys', 'if 1 < m then all_keys'),
 # by_key: definition and code
 'adds no line after the first 1,000': [('by_key', 'if key (n - 1) = k then value', 'if key (n - 1) = k && n <= 1_000 then value'),
  ('by_key', 'let r = v + get values i in', 'let r = if i < 1_000 then v + get values i else v in')],
 'adds no value below 0': [('by_key', 'if key (n - 1) = k then value', 'if key (n - 1) = k && 0 <= value (n - 1) then value'),
  ('by_key', 'let r = v + get values i in', 'let r = if 0 <= get values i then v + get values i else v in')],
 'adds nothing for a key from 1,000 on': [('by_key', 'if key (n - 1) = k then value', 'if key (n - 1) = k && k < 1_000 then value'),
  ('by_key', 'let r = v + get values i in', 'let r = if k < 1_000 then v + get values i else v in')],
}
def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in PARTS: shutil.copy(f, t)
        for f in PARTS.values(): shutil.copy(f, t)
        for part, a, b in change if isinstance(change, list) else [change] if change else []:
            p = t/f'{part}.ml'; s = p.read_text()
            assert s.count(a) >= 1, f'{name}: the text to change is not there'
            p.write_text(s.replace(a, b, 1))
        for f in PARTS:
            r = subprocess.run([str(here.parent/'areas/voxc'), '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, f + ': ' + r.stdout + r.stderr
    return name, 0, ''
name, code, out = one(('nothing changed', None))
if code: sys.exit('the unchanged files do not compile:\n' + out[:600])
print('accepted    nothing changed')
bad = 0
with ThreadPoolExecutor(3) as pool:
    for name, code, out in pool.map(one, CHANGES.items()):
        ok = code != 0 and 'could not be proved' in out; bad += not ok
        print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, '' if ok else out[:500])
print(f'{len(CHANGES) - bad} of {len(CHANGES)} rejected'); sys.exit(bad > 0)

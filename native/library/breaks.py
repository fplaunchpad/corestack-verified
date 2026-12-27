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
}
def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in PARTS: shutil.copy(f, t)
        for f in PARTS.values(): shutil.copy(f, t)
        if change:
            part, a, b = change; p = t/f'{part}.ml'; s = p.read_text()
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

"""Deliberate mistakes. Vox has to reject each, with a proof that fails. A mistake in a definition that
the code runs, or one in BOTH, can only break a law or an example. Needs `build.sh` first."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/indicators'
ALL = [p.rsplit('/', 1)[1] for p in (here/'order.txt').read_text().split()]
PARTS = [p.split('/')[1] for p in (here/'order.txt').read_text().split() if p.startswith('indicators/')]
VOX = {
 # rounding
 'rounds halves down': ('exact', 'let q = (of_int 2 * a + b) /', 'let q = (of_int 2 * a + b - of_int 1) /'),
 'does not round': ('exact', 'let q = (of_int 2 * a + b) / (of_int 2 * b) in', 'let q = a / b in'),
 'definition rounds halves down': ('exact', '<= of_int 2 * a + b && of_int 2 * a + b < ', '< of_int 2 * a + b && of_int 2 * a + b <= '),
 'takes a quotient that does not fit': ('exact', '(b : {b : positive | of_int (-4_000_000_000_000_000_000) * b <= a && a <= of_int 4_000_000_000_000_000_000 * b})', '(b : positive)'),
 # trend: the code runs the definition
 'counts equal values as a rise': ('tools', 'if item a i < item a j then 1', 'if item a i <= item a j then 1'),
 'takes a fall for a rise': ('tools', 'else if item a j < item a i then -1 else 0', 'else if item a j < item a i then 1 else 0'),
 'leaves out the correction for ties': ('tools', '= Bigint.sub (spread (Means.count r a 0 n)) (ties r a n n)', '= spread (Means.count r a 0 n)'),
 'counts a group once for each value': ('tools', 'known r a (i - 1) && alike r a (item a (i - 1)) (i - 1) = 0 then', 'known r a (i - 1) then'),
 'takes 2t + 6 for 2t + 5': ('tools', 'of_int 2 * of_int t + of_int 5', 'of_int 2 * of_int t + of_int 6'),
 'leaves out the correction for continuity': ('tools', '((size - of_int 1) * (size - of_int 1))', '(size * size)'),
 'takes 1 off a negative S': ('tools', '~- (of_int s) else', '~- (of_int s) + of_int 2 else'),
 'calls equality a trend': ('tools', '* of_int 100_000_000 <= of_int crit * v', '* of_int 100_000_000 < of_int crit * v'),
 'tests four values': ('tools', 'if Means.count r a 0 n < 5 then', 'if Means.count r a 0 n < 4 then'),
 # slope: definition
 'takes the distance 1 for every pair': ('tools', 'steps = q - (p - 1) } :: row', 'steps = 1 } :: row'),
 'sorts from the largest': ('tools', 'if less y x then y ::', 'if less x y then y ::'),
 'takes the sum of the two in the middle': ('tools', '(of_int 2 * (of_int x.steps * of_int y.steps))', '(of_int x.steps * of_int y.steps)'),
 'takes the place after the middle': ('tools', 'nth (sort l) ((m - of_int 1) / of_int 2)', 'nth (sort l) ((m + of_int 1) / of_int 2)'),
 'gives the median, not 100 times it': ('tools', 'Exact.is_r (of_int 100 * of_int x.rise)', 'Exact.is_r (of_int 1 * of_int x.rise)'),
 # slope: code
 'counts the quotients below the spot': ('slope', '(if there && (y - x) * 67_600 <= t then', '(if there && (y - x) * 67_600 < t then'),
 'counts a missing value': ('slope', '(if there && (y - x) * 67_600 <= t then', '(if (y - x) * 67_600 <= t then'),
 'forgets a step': ('slope', 'count_row top r a v q y (p - 1) (t + v)', 'count_row top r a v q y (p - 1) t'),
 'goes to the wrong half': ('slope', 'if count top r a n v <= k then', 'if count top r a n v < k then'),
 'takes any quotient below the spot': ('slope', 'if there && wide <= t && t - (q - (p - 1)) < wide then', 'if there && wide <= t then'),
 'takes the upper one twice': ('slope', 'let x = at_place top r a n (h - 1) low in', 'let x = at_place top r a n h low in'),
 'takes a grid that is too coarse': [('sorted', '67_600', '30_000')],
 'allows values that overflow the products': ('slope', 't <= 100_000_000_000}', 't <= 200_000_000_000}'),
 'allows 300 places': ('slope', 'type length = {n : int | 0 <= n && n <= 260}', 'type length = {n : int | 0 <= n && n <= 300}'),
 # means and shares
 'divides the mean by all years': ('report', 'rain_mean = Means.mean_of Rounding.Nearest water i.rain 0 i.n i.least missing', 'rain_mean = Means.mean_of Rounding.Nearest water i.rain 0 i.n i.n missing'),
 'gives the runoff for the rain': ('report', 'rain_mean = Means.mean_of Rounding.Nearest water i.rain', 'rain_mean = Means.mean_of Rounding.Nearest water i.runoff'),
 'wants more dates for the mean of NDVI': ('report', 'green i.ndvi 0 i.k 1 missing', 'green i.ndvi 0 i.k i.least missing'),
 'ignores the least number of years of rain': ('report', 'if how_many ((both_present kharif) rain) n < least then', 'if how_many ((both_present kharif) rain) n < 1 then'),
 'turns the kharif share round': ('report', 'Shares.Per_ten_thousand rains kharif rain 0 n missing in', 'Shares.Per_ten_thousand rains rain kharif 0 n missing in'),
 'multiplies areas in 63 bits': ('report', 'let q = Exact.r_of (of_int 1_000_000 * of_int sum)', 'let q = Exact.r_of (of_int (Stdlib.( * ) 1_000_000 sum))'),
 'gives a share of 0 without farmland': ('report', 'let q = Bigint.of_int missing in ghost_', 'let q = Bigint.of_int 0 in ghost_'),
 'divides by the farmland of one year': ('report', '(of_int count * of_int farmland) in\n', '(of_int farmland) in\n'),
 'swaps two crops': ('report', 'one_share = land_share_of i.one', 'one_share = land_share_of i.two'),
 # drought, spells, onset
 'gives the mean spell in whole weeks': ('report', 'Rounding.divide Rounding.Nearest (10_000 * s) count', 'Rounding.divide Rounding.Nearest s count'),
 'swaps the first and the last onset': ('report', 'onset_first = onset_at false', 'onset_first = onset_at true'),
 'ignores weeks': ('report', 'i.labels i.n i.least i.weeks i.sure', 'i.labels i.n i.least 5 i.sure'),
 'ignores peak': ('report', 'i.labels i.n i.least i.peak', 'i.labels i.n i.least 0'),
 'takes the least score for the largest': ('report_spec', 'Best.best { Best.largest = true; tie = Best.First; range = r } score', 'Best.best { Best.largest = false; tie = Best.First; range = r } score'),
 'gives April 31 days': ('report_spec', '| 1 | 3 | 5 | 7 | 8 | 10 | 12 -> 31 | 4 | 6', '| 1 | 3 | 4 | 5 | 7 | 8 | 10 | 12 -> 31 | 6'),
 'takes the latest onset for the first': ('report_spec', '{ Best.largest = last; tie', '{ Best.largest = not last; tie'),
 # lists for a trend
 'starts the running total in the second year': ('report', 'Means.total_of change storage 0 (y + 1)', 'Means.total_of change storage (if y > 0 then 1 else 0) (y + 1)'),
 'skips a gap in the running total': ('report_spec', 'v = Means.total change storage 0 (y + 1) missing', 'v = Means.sum change storage 0 (y + 1)'),
 'takes the trend of the change for level 1': ('report', 'else trend totals running i.n i.crit', 'else trend change i.storage i.n i.crit'),
 'ignores drop': ('report', 'else line_of 30_000 crops i.intensity (i.n - i.drop) i.crit', 'else line_of 30_000 crops i.intensity i.n i.crit'),
 'takes every date for by = 1': ('report', 'else line_of 1_000_000 green yearly i.n i.crit in', 'else line_of 1_000_000 green i.ndvi i.k i.crit in'),
 'ignores dates': ('report', 'if 0 < count && i.dates <= count then', 'if 0 < count then'),
 'takes the NDVI of the year before': ('report', 'Rounding.divide Rounding.Nearest (year_sum i (y + 1)) count', 'Rounding.divide Rounding.Nearest (year_sum i y) count'),
 # what is refused
 'refuses nothing': ('report', 'if not (valid i) then None', 'if false then None'),
 'refuses everything': ('report', 'if not (valid i) then None', 'if true then None'),
 'allows 300 dates': ('report_spec', 'between 0 260 i.k', 'between 0 300 i.k'),
 'allows 200 years': ('report_spec', 'between 1 100 i.n', 'between 1 200 i.n'),
 'allows 54 labels': ('report_spec', 'Iarray.length l <= 53', 'Iarray.length l <= 54'),
 # definitions that the code runs

 'counts a year with an unknown week': ('report_spec', '0 < Iarray.length l && Fill.every is_class l 0 (Iarray.length l)', '0 < Iarray.length l'),
 'counts a year without labels as a good one': ('report_spec', '0 < Iarray.length l && Fill.every', 'Fill.every'),
 'takes mild weeks for moderate ones': ('report_spec', 'fun labels weeks y ->\n  known_year labels y && weeks <= weeks_of labels 2 y', 'fun labels weeks y ->\n  known_year labels y && weeks <= weeks_of labels 1 y'),
 'takes more than weeks for at least': ('report_spec', 'known_year labels y && weeks <= weeks_of', 'known_year labels y && weeks < weeks_of'),
 'counts up to 3 drought years': ('report_spec', 'if d < 2 then d else 2', 'if d < 3 then d else 3'),
 'is sure of an unknown year': ('report_spec', 'up_to_two (d + u) <> up_to_two d', 'up_to_two d <> up_to_two d'),
 'turns peak round': ('report_spec', 'else if peak = 0 then largest', 'else if peak = 1 then largest'),
 'gives the last onset as a day number': ('report_spec', 'then missing else item onset (onset_year last onset n)', 'then missing else day_number onset (onset_year last onset n)'),
 'counts the range with both ends': ('report_spec', 'else day_number onset (onset_year true onset n) - day_number', 'else 1 + day_number onset (onset_year true onset n) - day_number'),
 'allows an onset in February': ('report_spec', '0 <= v && between 3 12 (month_of v)', '0 <= v && between 2 12 (month_of v)'),
 'lets the season fall': ('report_spec', '(i = 0 || item season (i - 1) <= v)', '(i = 0 || item season (i - 1) <> v + 5)'),
 # what is refused
 'refuses more than two crops a year': ('report_spec', 'crops : {r : Means.small | r.low = 0 && r.high = 30_000} = let r = { low = 0; high = 30_000 }', 'crops : {r : Means.small | r.low = 0 && r.high = 20_000} = let r = { low = 0; high = 20_000 }'),
 'does not check kharif': ('report_spec', 'list_of water i.kharif i.n && ', ''),
}
# The same mistake in the definition and in the code, at every place. The second definition in `plain*.ml` is
# what stands in the way.
BOTH = {
 'takes 101 times the median': [('tools', 'of_int 100 *', 'of_int 101 *'),
  ('slope', 'of_int 100 *', 'of_int 101 *'),
  ('laws', 'of_int 100 *', 'of_int 101 *'),
  ('plain_slope', 'of_int 100 *', 'of_int 101 *')],
 'takes the share of land in tenths of the unit': [('report_spec', 'of_int 1_000_000 * of_int sum', 'of_int 100_000 * of_int sum'),
  ('report', 'of_int 1_000_000 * of_int sum', 'of_int 100_000 * of_int sum'),
  ('laws', 'of_int 1_000_000 * of_int sum', 'of_int 100_000 * of_int sum')],
 'takes the kharif share in thousandths': [('report_spec', 'Shares.Per_ten_thousand', 'Shares.Per_thousand'),
  ('report', 'Shares.Per_ten_thousand', 'Shares.Per_thousand'),
  ('laws', 'Shares.Per_ten_thousand', 'Shares.Per_thousand')],
 'gives the mean spell in thousandths': [('report_spec', '(10_000 * Means.sum', '(1_000 * Means.sum'),
  ('report', '(10_000 * s)', '(1_000 * s)'),
  ('laws', '(10_000 * Means.sum', '(1_000 * Means.sum')],
 'takes the NDVI of the next year': [('report_spec', 'year_sum i (y + 1)', 'year_sum i (y + 2)'),
  ('report', 'year_sum i (y + 1)', 'year_sum i (y + 2)')],
 'takes the total of the year before': [('report_spec', 'storage 0 (y + 1) missing', 'storage 0 y missing'),
  ('report', 'storage 0 (y + 1) missing', 'storage 0 y missing')],
 'leaves out one year fewer': [('report_spec', '(i.n - i.drop)', '(i.n - i.drop + 1)'),
  ('report', '(i.n - i.drop)', '(i.n - i.drop + 1)'),
  ('laws', '(i.n - i.drop)', '(i.n - i.drop + 1)')],
 'swaps rain and runoff': [('report_spec', 'water i.rain 0 i.n i.least', 'water i.runoff 0 i.n i.least'),
  ('report', 'water i.rain 0 i.n i.least', 'water i.runoff 0 i.n i.least'),
  ('laws', 'water i.rain 0 i.n i.least', 'water i.runoff 0 i.n i.least')],
 'takes one year of rain for enough': [('report_spec', 'how_many ((both_present kharif) rain) n < least', 'how_many ((both_present kharif) rain) n < 1'),
  ('report', 'how_many ((both_present kharif) rain) n < least', 'how_many ((both_present kharif) rain) n < 1'),
  ('laws', 'how_many ((both_present kharif) rain) n < least', 'how_many ((both_present kharif) rain) n < 1')],
}
def text(change):  # a list of one is a change at every place, and not only at the first
    return change if isinstance(change, list) else [change]
def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); changed = {p for p, _, _ in text(change)} if change else set(PARTS); first = min(map(PARTS.index, changed))
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem in ALL and f.stem not in PARTS[first:]: shutil.copy(f, t)
        for p in PARTS[first:]: shutil.copy(here/f'{p}.ml', t)
        for part, a, b in text(change) if change else []:
            p = t/f'{part}.ml'; s = p.read_text(); assert a in s, f'{name}: the text to change is not there'
            p.write_text(s.replace(a, b, -1 if isinstance(change, list) else 1))
        vox = lambda *a: subprocess.run([str(here.parent/'areas/voxc'), *a], cwd=t, capture_output=True, text=True)
        for f in PARTS[first:]:
            r = vox('-c', f + '.ml')
            if r.returncode: return name, 'vox' if any(w in r.stdout + r.stderr for w in ('could not be proved', 'exceeded its resource limit')) else 'error', f + ': ' + r.stdout + r.stderr
        shutil.copy(here/'edges.ml', t); r = vox(*[f'{m}.cmx' for m in ALL], 'edges.ml', '-o', 'edges')
        if r.returncode: return name, 'error', r.stdout + r.stderr
        r = subprocess.run([t/'edges'], capture_output=True, text=True)
        return name, 'run' if r.returncode else 'accepted', r.stdout
if __name__ == '__main__':
    name, by, out = one(('nothing changed', None))
    if by != 'accepted': sys.exit('the unchanged files do not pass:\n' + out[:600])
    print('accepted           nothing changed'); bad = 0
    with ThreadPoolExecutor(3) as pool:
        for want, changes in (('vox', VOX), ('vox', BOTH)):
            for name, by, out in pool.map(one, changes.items()):
                ok = by == want; bad += not ok
                where = out.split(':')[0] if by == 'vox' else out.split('\n')[0]
                print({'vox': 'rejected by Vox   ', 'run': 'fails the examples'}.get(by, by.upper()) + ('' if ok else ' (NOT EXPECTED)'), f'{name} [{where}]' if ok else name + '\n' + out[:400])
    n = len(VOX) + len(BOTH); print(f'{n - bad} of {n} rejected by Vox, {len(BOTH)} of them the same in definition and code'); sys.exit(bad > 0)

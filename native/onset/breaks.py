"""Deliberate mistakes, one at a time. code: only in the program, and Vox has to reject it. rule: the same mistake in the definition and the
program, so that the laws or test.py have to find it. run: in the code that is not proved, for test.py. join: in handover.ml, for Vox.
joined: in its definition and code, for joined_test.py. Needs build.sh, joined.sh. usage: breaks.py [START OF A NAME]"""
import os, shutil, tempfile
from concurrent.futures import ThreadPoolExecutor
from data import *
os.environ.setdefault('VOX', str(root / '.tools/vox/_install/bin/ocamlopt'))
S, K, H, R = 'onset_spec', 'onset_kernel', 'handover', 'run'
def one(f, old, new): return [(f, old, new)]
B = {
 'code: everything is refused': one(K, 'if not (1981 < i.first_season && i.first_season <= i.last && i.last <= 2100) then refuse', 'if true then refuse'),
 'code: another reason': one(K, 'then refuse Pixels', 'then refuse Values'),
 'code: missing rain is not refused': one(K, 'else if not (check_full i.rain size days && check_full i.stations 12 days) then refuse Values', ''),
 'code: a year without a Kerala date is not refused': one(K, 'if not (check_dates i list n) then', 'if false then'),
 'code: no answer': one(K, 'let a = Onsets l in', 'let l : season iarray = [: :] in let a = Onsets l in'),
 'code: 20 rows of the box': one(K, 'let rec (down_of @ total) (i : input) (k : int) (r : int) (c : int) (n : {n : int | 0 <= n && n <= 21})\n    (s : {s : int | s = rain_down i k r c n}) : {s : int | s = rain_down i k r c 21} =\n  if n = 21', 'let rec (down_of @ total) (i : input) (k : int) (r : int) (c : int) (n : {n : int | 0 <= n && n <= 21})\n    (s : {s : int | s = rain_down i k r c n}) : {s : int | s = rain_down i k r c 21} =\n  if n = 20'),
 'code: height for width': one(K, '= (i.across + 20) * (q', '= (i.down + 20) * (q'),
 'code: more than six stations': one(K, 'Kerala -> 6 <=', 'Kerala -> 6 <'), 'code: more than 15 mm': one(K, 'if 15_000 <=', 'if 15_000 <'), 'code: more than 0.5 mm': one(K, '220_500 <= down', '220_500 < down'),
 'code: one wet day': one(K, 'if b && now then d', 'if now then d'), 'code: any two wet days': one(K, 'first_of i w y (d + 1) now', 'first_of i w y (d + 1) (b || now)'),
 'code: from 21 May': one(K, 'first_of i Kerala y 15 (wet_of i Kerala y 14)', 'first_of i Kerala y 14 (wet_of i Kerala y 13)'),
 'code: a fallback counts as rain': one(K, 'else { at = e; dry = true }', 'else { at = e; dry = false }'),
 'code: latitude rounded down': one(K, 'Int.Refined.div (a + 19) 20', 'Int.Refined.div a 20'), 'code: half days rounded down': one(K, 'Int.Refined.div (a + 1) 2', 'Int.Refined.div a 2'),
 'code: the lower median': one(K, 'let u = up_of (a + b - 10) 2', 'let u = up_of (a + a - 10) 2'), 'code: the season has a lag too': one(K, 'let a = ranked_of i r c all lags y', 'let a = ranked_of i r c all lags (y + 1)'),
 'code: the earlier of the two limits': one(K, 'if t < u then u else t', 'if t < u then t else u'), 'code: row and column exchanged': one(K, 'let c : {c : int | c = pixel_col i p} = i.col', 'let c : {c : int | c = pixel_col i p} = i.row'),
 'code: more than half': one(K, 'if Iarray.length i.cells <= 2 * (tally_all', 'if Iarray.length i.cells < 2 * (tally_all'), 'code: one pixel is left out': one(K, 'if p = Iarray.length i.cells then s', 'if p + 1 >= Iarray.length i.cells then s'),
 'code: no leap year': one(K, 'let l = leap_of (1981 + y)', 'let l = 0'), 'code: seasons a year off': one(K, 'let v = half_of i t n j 0', 'let v = half_of i t n 0 0'), 'code: the mark is always rain': one(K, 'if s.on_dry = 0 then Rain', 'if true then Rain'),
 # The same in both.
 'rule: refuses everything': one(S, '| Years -> 1981 <', '| Years -> false && 1981 <') + one(K, 'if not (1981 <', 'if not (false && 1981 <'),
 'rule: one wet day': one(S, '1 <= d && is_wet i w y (d - 1) && is_wet', '1 <= d && is_wet') + one(K, 'if b && now', 'if now'),
 'rule: more than 0.5 mm': one(S, '220_500 <=', '220_500 <') + one(K, '220_500 <=', '220_500 <'), 'rule: more than 15 mm': one(S, 'if 15_000 <=', 'if 15_000 <') + one(K, 'if 15_000 <=', 'if 15_000 <'),
 'rule: seven stations': one(S, 'Kerala -> 6', 'Kerala -> 7') + one(K, 'Kerala -> 6', 'Kerala -> 7'),
 'rule: from 23 May': one(S, 'first i Kerala y 15', 'first i Kerala y 16') + one(K, 'first_of i Kerala y 15 (wet_of i Kerala y 14)', 'first_of i Kerala y 16 (wet_of i Kerala y 15)') + one(K, 'first_is_pair i Kerala y 15', 'first_is_pair i Kerala y 16'),
 'rule: the corner of a row': one(S, '2_000 - (2 * r + 1)', '2_000 - (2 * r)') + one(K, '2_000 - (2 * r + 1)', '2_000 - (2 * r)'),
 'rule: from 9 degrees': one(S, 'latitude r - 400', 'latitude r - 360') + one(K, '(2 * r + 1) - 400', '(2 * r + 1) - 360'),
 'rule: a margin of 4 days': one(S, 'i r c y - 10)', 'i r c y - 8)') + one(K, 'a + b - 10', 'a + b - 8'),
 'rule: the lower median': one(S, 'ranked i r c n (halved (n + 2)) 0', 'ranked i r c n (halved (n + 1)) 0') + one(K, '(halved_of (y + 2))', '(halved_of (y + 1))'),
 'rule: more than half': one(S, 'if Iarray.length i.cells <= 2', 'if Iarray.length i.cells < 2') + one(K, 'if Iarray.length i.cells <= 2', 'if Iarray.length i.cells < 2'),
 'rule: 7 May is a day later': one(S, '127 + leap', '128 + leap') + one(K, 'kerala_day = 127', 'kerala_day = 128') + one(K, 'day = 127 + l + v', 'day = 128 + l + v'),
 'rule: weeks from 18': one(S, '19 + Int', '18 + Int') + one(K, 'week = 19', 'week = 18'),
 'rule: rows and columns of a place exchanged': one(S, 'div v across', 'rem  v across') + one(S, 'Int.Refined.rem v across', 'Int.Refined.div v across')
   + one(K, 'Int.Refined.rem place i.across', 'Int.Refined.div  place i.across') + one(K, 'Int.Refined.div place i.across', 'Int.Refined.rem place i.across')
   + one(K, 'Int.Refined.div v across', 'Int.Refined.rem v across'),
 'rule: a fallback is not marked': one(S, 'else { at = earliest; dry = true }', 'else { at = earliest; dry = false }') + one(K, 'else { at = e; dry = true }', 'else { at = e; dry = false }'),
 'rule: the box a column to the east': one(S, '(c - 10 + (n - 1))', '(c - 9 + (n - 1))') + one(K, '(c - 10 + n)', '(c - 9 + n)') + one(K, '(at + n)', '(at + n + 1)'),
 'run: rows for columns': one(R, 'let row = int () in let col = int () in', 'let col = int () in let row = int () in'), 'run: down for across': one(R, 'let down = int () in let across = int () in', 'let across = int () in let down = int () in'),
 'run: marks exchanged': one(R, 'Rain_and_fallback -> 2 | Fallback -> 3', 'Rain_and_fallback -> 3 | Fallback -> 2'), 'run: Kerala day for the day': one(R, 's.kerala_day; s.day;', 's.day; s.kerala_day;'),
 'join: the week that was given stays': one(H, 'with onset = (O.season_at found j).week', 'with onset = (W.season_at w.seasons j).onset') + one(H, '&& s.onset = week && check', '&& check'),
 'join: the week of the season before': one(H, 'let week = (O.season_at found j).week in\n    ghost_', 'let week = (O.season_at found (j - 1)).week in\n    ghost_'),
 'join: other rain is not refused': one(H, 'if not (same_rain w o (O.year_count o)) then', 'if false then'), 'join: other cells': one(H, '= question w cells d in', '= question w [: 0 :] d in'),
 'join: the weather of the old seasons': one(H, 'Weather_kernel.run (with_seasons w l)', 'Weather_kernel.run w'), 'join: other bounds': one(H, '&& same_numbers s.high t.high (Iarray.length s.high)\n    && s.onset = week', '&& s.onset = week'),
 'joined: the image of the day before': one(H, '(1981 + y) d - 1', '(1981 + y) d - 2'), 'joined: the year before': one(H, '366 * (1981 + y -', '366 * (1980 + y -'),
 'joined: no day is compared': one(H, '(y - 1) 112', '(y - 1) 0'), 'joined: rows for columns': one(H, 'row = w.site.rain.row; col = w.site.rain.col', 'row = w.site.rain.col; col = w.site.rain.row'),
}
def attempt(item):
    name, edits = item; kind = name.split(':')[0]; far = kind.startswith('join'); src = OUT / 'joined' if far else OUT
    with tempfile.TemporaryDirectory(dir=OUT) as d:
        d = pathlib.Path(d)
        for f in src.glob('*'):
            if f.suffix in ('.cmi', '.cmx', '.o', '.ml'): shutil.copy(f, d)
        text = {m: (here / f'{m}.ml').read_text() for m in {f for f, *_ in edits}}
        for f, old, new in edits:
            if old not in text[f]: return f'no such text: {old[:50]}'
            text[f] = text[f].replace(old, new, 1)
        for m, t in text.items(): (d / f'{m}.ml').write_text(t)
        def vox(*a): return subprocess.run([str(OUT / 'voxc'), '-O3', *a], cwd=d, capture_output=True, text=True)
        for m in ['handover'] if far else {'run': []}.get(kind, ['onset_spec', 'onset_laws', 'onset_kernel']):
            r = vox('-c', f'{m}.ml')
            if r.returncode: return ('laws' if m == 'onset_laws' else 'proof', None) if 'could not be proved' in r.stderr and kind != 'run' else 'does not compile: ' + r.stderr[-300:]
        if kind in ('code', 'join'): return 'accepted'
        if far:
            order = [l.name for l in sorted(src.glob('*.cmx'), key=lambda f: f.stat().st_mtime) if l.stem not in ('areas', 'run', 'edges', 'read', 'joined')]
            r = vox('areas.cmx', *order, 'read.cmx', 'joined.ml', '-o', 'joined'); assert not r.returncode, r.stderr
            r = subprocess.run([sys.executable, str(here / 'joined_test.py'), str(d / 'joined')], capture_output=True, text=True)
        else:
            r = vox(*[f'{m}.cmx' for m in ('values', 'rounding', 'indices_spec', 'filled', 'onset_spec', 'onset_laws', 'onset_kernel')], 'run.ml', '-o', 'run'); assert not r.returncode, r.stderr
            r = subprocess.run([sys.executable, str(here / 'test.py'), str(d / 'run'), str(d)], capture_output=True, text=True)
        return ('test', None) if r.returncode and ('WRONG' in r.stdout or 'AssertionError' in r.stderr) else 'not found ' + r.stderr[-300:]
if __name__ == '__main__':
    todo = [x for x in B.items() if x[0].startswith(sys.argv[1] if sys.argv[1:] else '')]; n = {}
    with ThreadPoolExecutor(2) as pool:
        for (name, _), r in zip(todo, pool.map(attempt, todo)):
            if isinstance(r, tuple): k = name.split(':')[0], r[0]; n[k] = n.get(k, 0) + 1
            else: print('NOT FOUND', name, r)
    print(f'{sum(n.values())} of {len(todo)} mistakes found', {' by '.join(k): v for k, v in n.items()}); sys.exit(sum(n.values()) != len(todo))

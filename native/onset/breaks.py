"""Deliberate mistakes, one at a time. code: only in the program, and Vox has to reject it. rule: the same mistake in the definition, the
program and the steps of the proofs, so that the laws or test.py have to find it. run: in the code that is not proved, for test.py. join: in handover.ml, for Vox.
joined: in its definition and code, for joined_test.py. Needs build.sh, joined.sh. usage: breaks.py [START OF A NAME]"""
import os, shutil, tempfile
from concurrent.futures import ThreadPoolExecutor
from data import *
os.environ.setdefault('VOX', str(root / '.tools/vox/_install/bin/ocamlopt'))
S, L, K, H, R, J = 'onset_spec', 'onset_laws', 'onset_kernel', 'handover', 'run', 'joined'
def one(f, old, new): return [(f, old, new)]
def both(old, new, *rest): return [(S, old, new), *rest]
B = {
 'code: everything is refused': one(K, 'if not (1981 < i.first_season && i.first_season <= i.last && i.last <= 2100) then refuse', 'if true then refuse'),
 'code: another reason': one(K, 'then refuse Pixels', 'then refuse Values'),
 'code: missing rain is not refused': one(K, 'else if not (check_full i.rain size days && check_full i.stations 12 days) then refuse Values', ''),
 'code: days of the stations are not looked at': one(K, 'check_days i.rain_days days && check_days i.station_days days', 'check_days i.rain_days days'),
 'code: a year without a Kerala date is not refused': one(K, 'if not (check_dates i n dates n) then', 'if false then'),
 'code: no answer': one(K, 'let a = Onsets l in', 'let l : season list = [] in let a = Onsets l in'),
 'code: the first season is left out': one(K, '(i.first_season - 1981) in\n        let a', '(i.first_season - 1981 + 1) in\n        let a'),
 'code: 20 rows of the box': one(K, 's = rain_down i k r c 21} =\n  if n = 21', 's = rain_down i k r c 21} =\n  if n = 20'),
 'code: the box a column to the east': one(K, 'read_of i.rain k (at + n)', 'read_of i.rain k (at + n + 1)'),
 'code: height for width': one(K, '= (i.across + 20) * (q', '= (i.down + 20) * (q'),
 'code: more than six stations': one(K, 'Kerala -> 6 <=', 'Kerala -> 6 <'), 'code: more than 15 mm': one(K, 'if 15_000 <=', 'if 15_000 <'), 'code: more than 0.5 mm': one(K, '220_500 <= down', '220_500 < down'),
 'code: one wet day': one(K, 'if b && now then d', 'if now then d'), 'code: any two wet days': one(K, 'first_of i w y (d + 1) now', 'first_of i w y (d + 1) (b || now)'),
 'code: Kerala without the day before': one(K, 'first_of i Kerala y 15 (wet_of i Kerala y 14)', 'first_of i Kerala y 15 true'), 'code: the day before the earliest is dry': one(K, 'y e (wet_of i (Cell (r, c)) y (e - 1))', 'y e false'),
 'code: from 21 May': one(K, 'first_of i Kerala y 15 (wet_of i Kerala y 14)', 'first_of i Kerala y 14 (wet_of i Kerala y 13)'),
 'code: a fallback counts as rain': one(K, 'else { at = e; dry = true }', 'else { at = e; dry = false }'), 'code: the fallback is 31 August': one(K, 'else { at = e; dry = true }', 'else { at = 116; dry = true }'),
 'code: latitude rounded down': one(K, 'Int.Refined.div (a + 19) 20', 'Int.Refined.div a 20'), 'code: half days rounded down': one(K, 'Int.Refined.div (a + 1) 2', 'Int.Refined.div a 2'),
 'code: the lower median': one(K, 'v.lags y (halved_of (y + 2)) 0', 'v.lags y (halved_of (y + 1)) 0'), 'code: the season has a lag too': one(K, 'let a = ranked_of i v.r v.c n v.lags y', 'let a = ranked_of i v.r v.c n v.lags (y + 1)'),
 'code: the first year is left out of the median': one(K, 'lags_count i r c m v n 0 l 0', 'lags_count i r c m v n 1 l 0'), 'code: lags from the date of the first year': one(K, 'let k = date_at i n 0 dates y in\n    let v', 'let k = date_at i n 0 dates 0 in\n    let v'),
 'code: the earlier of the two limits': one(K, 'if v.days < u then u else v.days', 'if v.days < u then v.days else u'), 'code: row and column exchanged': one(K, 'let c : {c : int | c = pixel_col i p} = i.col', 'let c : {c : int | c = pixel_col i p} = i.row'),
 'code: more than half': one(K, 'if Iarray.length i.cells <= 2 * (tally_all', 'if Iarray.length i.cells < 2 * (tally_all'), 'code: one pixel is left out': one(K, '  | [] -> s\n  | f :: rest ->\n', '  | [] -> s\n  | _ :: [] -> s\n  | f :: rest ->\n'),
 'code: every fourth year is a leap year': one(K, ' && (Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0) then 1 else 0', ' then 1 else 0'), 'code: seasons a year off': one(K, 'let l = onsets_of i n y k 0', 'let l = onsets_of i n (if y = 1 then 1 else y - 1) k 0'), 'code: the mark is always rain': one(K, 'if s.on_dry = 0 then Rain', 'if true then Rain'),
 'code: stops when the first season has no rain': one(K, 'let a = Onsets l in', 'let a = (match l with s :: _ when s.mark = Fallback -> failwith "no rain" | _ -> Onsets l) in'),
 'code: never ends with more than one season': one(K, 'let (onset @ total) (i : input) : {a : answer | right i a} =', 'let rec (onset @ total) (i : input) : {a : answer | right i a} =\n  if i.first_season < i.last then onset i else'),
 'code: never ends for a last year that is a leap year': one(K, 'let (onset @ total) (i : input) : {a : answer | right i a} =', 'let rec (onset @ total) (i : input) : {a : answer | right i a} =\n  if Int.Refined.rem i.last 4 = 0 then onset i else'),
 # The same in both, and in the steps of the proofs in onset_laws.ml. The statements of the laws stay.
 'rule: refuses everything': both('| Years -> 1981 <', '| Years -> false && 1981 <', (K, 'if not (1981 <', 'if not (false && 1981 <')),
 'rule: one wet day': both('1 <= d && is_wet i w y (d - 1) && is_wet', '1 <= d && is_wet', (K, 'if b && now', 'if now')),
 'rule: more than 0.5 mm': both('220_500 <=', '220_500 <', (K, '220_500 <=', '220_500 <')), 'rule: more than 15 mm': both('if 15_000 <=', 'if 15_000 <', (K, 'if 15_000 <=', 'if 15_000 <')),
 'rule: seven stations': both('Kerala -> 6', 'Kerala -> 7', (K, 'Kerala -> 6', 'Kerala -> 7')), 'rule: the last station is not counted': both('wet_stations i (image y d) 12', 'wet_stations i (image y d) 11', (K, 'stations_of i k 12', 'stations_of i k 11')),
 'rule: from 23 May': both('first i Kerala y 15', 'first i Kerala y 16', (K, 'first_of i Kerala y 15 (wet_of i Kerala y 14)', 'first_of i Kerala y 16 (wet_of i Kerala y 15)'), (K, 'first_is_pair i Kerala y 15', 'first_is_pair i Kerala y 16'), (L, 'first_is_pair i Kerala y 15;', 'first_is_pair i Kerala y 16;')),
 'rule: the north side of a row': both('2_000 - (2 * r + 1)', '2_000 - (2 * r)', (K, '2_000 - (2 * r + 1)', '2_000 - (2 * r)')),
 'rule: from 9 degrees': both('latitude r - 400', 'latitude r - 360', (K, '(2 * r + 1) - 400', '(2 * r + 1) - 360'), (L, 'least_20 (latitude r - 400)', 'least_20 (latitude r - 360)')),
 'rule: a margin of 4 days': both('i r c y - 10)', 'i r c y - 8)', (K, 'a + b - 10', 'a + b - 8'), (L, 'least_2 (twice_usual i r c y - 10); let m = up (twice_usual i r c y - 10) 2', 'least_2 (twice_usual i r c y - 8); let m = up (twice_usual i r c y - 8) 2')),
 'rule: the season has a lag too': both('up (twice_usual i r c y - 10)', 'up (twice_usual i r c (y + 1) - 10)', (K, 'twice_usual_def i v.r v.c y', 'twice_usual_def i v.r v.c (y + 1)'), (K, 'v.lags y (halved_of (y + 1))', 'v.lags (y + 1) (halved_of  (y + 2))'), (K, 'v.lags y (halved_of (y + 2))', 'v.lags (y + 1) (halved_of (y + 3))'),
   (L, 'usual i r c y;', 'usual i r c (y + 1);'), (L, 'least_2 (twice_usual i r c y - 10); let m = up (twice_usual i r c y - 10) 2', 'least_2 (twice_usual i r c (y + 1) - 10); let m = up (twice_usual i r c (y + 1) - 10) 2')),
 'rule: the smaller of travel and usual lag': both('larger (travel r)', 'smaller (travel r)', (K, 'larger_def v.days u', 'smaller_def v.days u'), (K, 'if v.days < u then u else v.days', 'if v.days < u then v.days else u'), (L, 'larger_def (travel r) m', 'smaller_def (travel r) m'), (L, 'larger (travel r) m', 'smaller (travel r) m')),
 'rule: the lower median': both('ranked i r c n (halved (n + 2)) 0', 'ranked i r c n (halved (n + 1)) 0', (K, '(halved_of (y + 2))', '(halved_of (y + 1))'), (L, 'ranked_from i r c n h 0', 'ranked_from i r c n g 0'), (L, 'let b = ranked i r c n h 0', 'let b = ranked i r c n g 0'), (L, 'let b : int = ranked i r c n (halved (n + 2)) 0', 'let b : int = ranked i r c n (halved (n + 1)) 0')),
 'rule: more than half': both('if Iarray.length i.cells <= 2', 'if Iarray.length i.cells < 2', (K, 'if Iarray.length i.cells <= 2', 'if Iarray.length i.cells < 2')),
 'rule: 7 May is a day later': both('127 + leap', '128 + leap', (K, 'kerala_day = 127', 'kerala_day = 128'), (K, 'day = 127 + leap + v', 'day = 128 + leap + v'), (K, '(127 + leap_of', '(128 + leap_of')),
 'rule: weeks from 18': both('19 + Int', '18 + Int', (K, 'week = 19', 'week = 18')),
 'rule: rows and columns of a place exchanged': both('Int.Refined.div v across', 'Int.Refined.rem  v across', (S, 'Int.Refined.rem v across', 'Int.Refined.div v across'),
   (K, 'Int.Refined.rem place i.across', 'Int.Refined.div  place i.across'), (K, 'Int.Refined.div place i.across', 'Int.Refined.rem place i.across'), (K, 'Int.Refined.div v across', 'Int.Refined.rem v across')),
 'rule: columns from the east': both('i.col + col_in i.across (item i.cells p)', 'i.col + (i.across - 1 - col_in i.across (item i.cells p))', (K, 'i.col + Int.Refined.rem place i.across', 'i.col + (i.across - 1 - Int.Refined.rem place i.across)')),
 'rule: a fallback is not marked': both('else { at = earliest; dry = true }', 'else { at = earliest; dry = false }', (K, 'else { at = e; dry = true }', 'else { at = e; dry = false }')),
 'rule: an earliest day after 31 August has rain': both('then { at = 116; dry = true }', 'then { at = 116; dry = false }', (K, 'then { at = 116; dry = true }', 'then { at = 116; dry = false }')),
 'rule: marks exchanged': both('if on_dry = 0 then Rain else if on_dry = on then Fallback', 'if on_dry = 0 then Fallback else if on_dry = on then Rain', (K, 'if s.on_dry = 0 then Rain else if s.on_dry = s.on then Fallback', 'if s.on_dry = 0 then Fallback else if s.on_dry = s.on then Rain')),
 'rule: no fallback is counted on the day': both('(if f.at = v && f.dry then 1 else 0)', '(if f.at = v && f.dry && v < 0 then 1 else 0)', (K, 'if f.at = v && f.dry then s.on_dry + 1', 'if f.at = v && f.dry && v < 0 then s.on_dry + 1')),
 'rule: only fallbacks by the day are counted': both('t.dry_all + (if f.dry then', 't.dry_all + (if f.at <= v && f.dry then', (K, 'dry_all = (if f.dry then', 'dry_all = (if f.at <= v && f.dry then')),
 'rule: the Kerala day is always 22 May': both('day_of_year (1981 + y) (kerala i y)', 'day_of_year (1981 + y) 15', (K, 'day_of_year_def (1981 + y) k;', 'day_of_year_def (1981 + y) 15;'), (K, 'kerala_day = 127 + leap + k', 'kerala_day = 127 + leap + 15'), (L, 'leap_day_def (1981 + y); tally_range', 'day_of_year_def (1981 + y) 15; leap_day_def (1981 + y); tally_range')),
 'rule: the box a column to the east': both('(c - 10 + (n - 1))', '(c - 9 + (n - 1))', (K, '(c - 10 + n)', '(c - 9 + n)'), (K, '(at + n)', '(at + n + 1)')),
 'rule: 20 columns of the box': both('(r - 10 + (n - 1)) c 21 else 0', '(r - 10 + (n - 1)) c 20 else 0', (K, 'n <= 21})\n    (s : {s : int | s = rain_across i k r c n}) : {s : int | s = rain_across i k r c 21} =\n  if n = 21', 'n <= 20})\n    (s : {s : int | s = rain_across i k r c n}) : {s : int | s = rain_across i k r c 20} =\n  if n = 20'), (K, 'in 21 - n]', 'in 20 - n]')),
 'rule: rows of the image as long as its columns': both('((i.across + 20) * (r - (i.row - 10))', '((i.down + 20) * (r - (i.row - 10))', (K, 'a = (i.across + 20) * (r - (i.row - 10)) + (c - i.col)}', 'a = (i.down + 20) * (r - (i.row - 10)) + (c - i.col)}'),
   (K, 'let at : {a : int | a = (i.across + 20) * (q - (i.row - 10)) + (c - i.col)} = (i.across + 20) *', 'let at : {a : int | a = (i.down + 20) * (q - (i.row - 10)) + (c - i.col)} = (i.down + 20) *')),
 'rule: rain over 10 mm is refused': both('<= 2_000_000 &&', '<= 10_000 &&', (K, 'v <= 2_000_000', 'v <= 10_000')),
 'rule: rows south of the pole are taken': both('i.row <= 2_790 - i.down', 'i.row <= 3_590 - i.down', (K, 'i.row <= 2_790 - i.down && 10', 'i.row <= 3_590 - i.down && 10'), (K, 'i.row <= 2_790 - i.down', 'i.row <= 3_590 - i.down')),
 'rule: the days of the stations are not looked at': both('dated i.rain_days (117 * year_count i) && dated i.station_days (117 * year_count i)', 'dated i.rain_days (117 * year_count i)', (K, 'check_days i.rain_days days && check_days i.station_days days', 'check_days i.rain_days days')),
 'run: rows for columns': one(R, 'let row = int () in let col = int () in', 'let col = int () in let row = int () in'), 'run: down for across': one(R, 'let down = int () in let across = int () in', 'let across = int () in let down = int () in'),
 'run: marks exchanged': one(R, 'Rain_and_fallback -> 2 | Fallback -> 3', 'Rain_and_fallback -> 3 | Fallback -> 2'), 'run: Kerala day for the day': one(R, 's.kerala_day; s.day;', 's.day; s.kerala_day;'),
 'join: other rain is not refused': one(H, 'if not (same_rain w o (O.year_count o)) then', 'if false then'), 'join: other cells': one(H, '= question w cells d in\n      if', '= question w [: 0 :] d in\n      if'),
 'join: no cells beside the weather': one(H, 'let a = Weather (found, l, x) in ghost_ (is_answer_def w d cells a); say cells a', 'let a = Weather (found, l, x) in ghost_ (is_answer_def w d [: :] a); say [: :] a'),
 'join: the week that was given stays': one(H, 'with onset = week_at found j', 'with onset = (W.season_at w.seasons j).onset') + one(H, '&& s.onset = week && check', '&& check'),
 'join: the week of the season before': one(H, 'let week = week_at found j in', 'let week = week_at found (j - 1) in'),
 'join: the weather of the old seasons': one(H, 'Weather_kernel.run (with_seasons w l)', 'Weather_kernel.run w'), 'join: other bounds': one(H, '&& same_numbers s.high t.high (Iarray.length s.high)\n    && s.onset = week', '&& s.onset = week'),
 'join: only the last year is compared': one(H, '(1981 + (y - 1) < w.first_rain || same_days', '(y < O.year_count o || 1981 + (y - 1) < w.first_rain || same_days'),
 'join: the first year is not compared': one(H, '1981 + (y - 1) < w.first_rain ||', '1981 + (y - 1) <= w.first_rain ||'),
 'join: the image of the day before': one(H, '(1981 + y) d - 1', '(1981 + y) d - 2'), 'join: the year before': one(H, '366 * (1981 + y - w.first_rain) + O.day', '366 * (1980 + y - w.first_rain) + O.day'), 'join: no day is compared': one(H, 'same_days w o (y - 1) 112)', 'same_days w o (y - 1) 0)'),
 'joined: rows for columns': one(H, 'row = w.site.rain.row; col = w.site.rain.col', 'row = w.site.rain.col; col = w.site.rain.row'),
 'joined: a wrong week goes into the array, and the check stops the program': one(H, 'with onset = week_at found j }', 'with onset = week_at found (j - 1) }'),
 'joined: marks exchanged': one(J, 'Rain_and_fallback -> "2" | Fallback -> "3"', 'Rain_and_fallback -> "3" | Fallback -> "2"'), 'joined: stations and rain name the same days': one(H, 'station_days = d.station_days; last', 'station_days = d.rain_days; last'),
}
REFUSED = 'could not be proved', 'expected to be total', 'cannot be total'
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
        for m in ['handover'] if far else {'run': [], 'code': ['onset_kernel']}.get(kind, ['onset_spec', 'onset_laws', 'onset_meaning', 'onset_kernel']):
            r = vox('-c', f'{m}.ml')
            if r.returncode: return (m, None) if any(q in r.stderr for q in REFUSED) and kind != 'run' else f'{m} does not compile: ' + r.stderr[-300:]
        if kind in ('code', 'join'): return 'accepted'
        if far:
            order = [l.name for l in sorted(src.glob('*.cmx'), key=lambda f: f.stat().st_mtime) if l.stem not in ('areas', 'run', 'edges', 'read', 'joined')]
            r = vox('areas.cmx', *order, 'read.cmx', 'joined.ml', '-o', 'joined'); assert not r.returncode, r.stderr
            r = subprocess.run([sys.executable, str(here / 'joined_test.py'), str(d / 'joined')], capture_output=True, text=True)
        else:
            r = vox(*[f'{m}.cmx' for m in ('values', 'rounding', 'indices_spec', 'listed', 'onset_spec', 'onset_laws', 'onset_kernel')], 'run.ml', '-o', 'run'); assert not r.returncode, r.stderr
            r = subprocess.run([sys.executable, str(here / 'test.py'), str(d / 'run'), str(d)], capture_output=True, text=True)
        return ('test', None) if r.returncode and ('WRONG' in r.stdout or any(q in r.stderr for q in ('AssertionError', 'CalledProcessError'))) else 'not found ' + r.stderr[-300:]
if __name__ == '__main__':
    todo = [x for x in B.items() if x[0].startswith(sys.argv[1] if sys.argv[1:] else '')]; n = {}
    with ThreadPoolExecutor(2) as pool:
        for (name, _), r in zip(todo, pool.map(attempt, todo)):
            if isinstance(r, tuple): k = name.split(':')[0], r[0]; n[k] = n.get(k, 0) + 1
            else: print('NOT FOUND', name, r)
            if '-v' in sys.argv: print(name, '|', r, flush=True)
    print(f'{sum(n.values())} of {len(todo)} mistakes found', {' by '.join(k): v for k, v in n.items()}); sys.exit(sum(n.values()) != len(todo))

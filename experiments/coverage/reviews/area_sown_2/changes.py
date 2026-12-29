"""Forty changes to the area sown of area-sown-v2. Usage: changes.py COPY [NUMBER ...]. COPY has `native` and a link `.tools`.
An edit is (files, old, new, how many times or None for any number above 0); white space in `old` may be any white space, so that the
wrapped copies of statements in the build scripts are found too."""
import os, pathlib, re, subprocess, sys, shutil, json, time
from concurrent.futures import ThreadPoolExecutor
PS, PK, PL, WS = 'whole/pixel_spec.ml', 'whole/pixel_kernel.ml', 'whole/pixel_laws.ml', 'whole/build.sh'
SS, SM, SF, SK, SB, SG = 'source/whole/source_spec.ml', 'source/whole/sown_meaning.ml', 'source/whole/source_facts.ml', 'source/whole/source_kernel.ml', 'source/whole/build.sh', 'source/whole/source_meaning.ml'
EM, EB, CE = 'source/season/season_meaning.ml', 'source/season/build.sh', 'source/season/certain.ml'
FM, FB, GF, GB = 'source/drought/full_meaning.ml', 'source/drought/build.sh', 'source/grounded/grounded_facts.ml', 'source/grounded/build.sh'
CP, CB = 'completions/sown_percent.ml', 'completions/build.sh'
DS, DK = 'drought/drought_spec.ml', 'drought/drought_kernel.ml'
W, SW, SE, DR, CO = 'whole', 'source_whole', 'season', 'drought', 'completions'
code, both, alike = 'code', 'both', 'alike'
def missing(cond_ps, cond_ss, cond_k, cond_a, cond_z, keep):
    """A season has no areas when the condition holds. [cond_a]: in terms of a.common; [cond_z]: of zone_of; [keep]: the opposite, for the laws with join."""
    return [(PS, 'part_area maps ground j Common <= 0 then -1', cond_ps + ' then -1', 2), (SS, 'part_area s cm2 j Common <= 0 then -1', cond_ss + ' then -1', 2),
      (PK, 'if t.#all <= 0 then { sown = -1', f'if {cond_k} then {{ sown = -1', 1),
      ((SM, SB), '(sown_area s cm2 j = -1) = (a.common = 0) && (usual_area s cm2 j = -1) = (a.common = 0)', f'(sown_area s cm2 j = -1) = ({cond_a}) && (usual_area s cm2 j = -1) = ({cond_a})', 1),
      ((SM, SB), 'if zone_of s cm2 j <= 0 then -1', f'if {cond_z} then -1', 2),
      ((SF, SB, FM, FB, EM, EB), 'if a.common = 0 then -1', f'if {cond_a} then -1', 2),
      ((PL, WS), '{u : unit | sown_area maps ground j = Season_spec.sown8 areas j && usual_area maps ground j = Season_spec.kharif_sum areas 8}', f'{{u : unit | not ({keep}) || (sown_area maps ground j = Season_spec.sown8 areas j && usual_area maps ground j = Season_spec.kharif_sum areas 8)}}', 1),
      ((PL, WS), '{u : unit | sown_area maps ground j = 8 * f.kharif_area}', f'{{u : unit | not ({keep}) || sown_area maps ground j = 8 * f.kharif_area}}', 1)]
C = {
 # the code alone
 1: (code, 'takes code 14 as data in the year of the season', [(PK, 'if v < 1 || 13 < v then common_row', 'if v < 1 || 14 < v then common_row', 1)], [W]),
 2: (code, 'works out the season of 2026 and later on the land of 2025', [(PK, 'land_of_season maps ground j all', 'land_of_season maps ground (if j > 8 then 8 else j) all', 1)], [W]),
 3: (code, 'exchanges the area sown and the usual area', [(PK, 'sown = l.sown; usual = l.usual }', 'sown = l.usual; usual = l.sown }', 1)], [W]),
 4: (code, 'gives the common land for all land', [(PK, 'common = t.#all; land_ = all }', 'common = t.#all; land_ = t.#all }', 1)], [W]),
 5: (code, 'takes the weekly classes of the season with the land of whole classes', [(PK, 'labels = Drought_kernel.all_weeks season 25 0;', 'labels = Drought_kernel.all_weeks d.season 25 0;', 1)], [W]),
 6: (code, 'looks at seven of the eight years', [(PK, 'gain_of maps r c p 8 in', 'gain_of maps r c p 7 in', 1)], [W]),
 7: (code, 'gives the common land of the seasons in another order', [(SK, 'compared = d.compared }', 'compared = List.rev d.compared }', 1)], [SW]),
 8: (code, 'hands on crops that were refused', [(PK, 'if c.accepted && d.known then { read', 'if d.known then { read', 1)], [W]),
 9: (code, 'says that a year is too large by the land with data', [(SK, '100_000_000_000_000 < up areas (n - 1) 14', '100_000_000_000_000 < up areas (n - 1) 13', 1)], [SW]),
 10: (code, 'gives no crops for exactly eight maps, for the weather', [(SK, 'if not (Season_join.weather_is_good x m) then', 'if m < 9 || not (Season_join.weather_is_good x m) then', 1)], [SW]),
 11: (code, 'refuses exactly eight maps', [(PK, 'Iarray.length maps < 1 then refused', 'Iarray.length maps < 1 || Iarray.length maps = 8 then refused', 1)], [W]),
 12: (code, 'gives never before large', [(CP, 'if now > 50_000_000_000_000 then begin ghost_ (is_found_def i (Large i.season)); Large i.season end else if eight = 0 then begin ghost_ (is_found_def i Never); Never end',
      'if eight = 0 then begin ghost_ (is_found_def i Never); Never end else if now > 50_000_000_000_000 then begin ghost_ (is_found_def i (Large i.season)); Large i.season end', 1)], [CO]),
 13: (code, 'takes the common land without the year of the season', [(CP, '1 <= v && v <= 13 && check_data i r k 8)', '0 <= v && check_data i r k 8)', 1)], [CO]),
 14: (code, 'marks a class with a missing share as certain', [(CE, 'let y : {y : season | y === worst x} = worst x in', 'let y : {y : season | y === worst x} = { (worst x) with sown = x.sown; usual = x.usual } in', 1)], [SE]),
 # definition and code
 15: (both, 'class 13 is no data', [(PS, 'has_data (code : int) = 1 <= code && code <= 13', 'has_data (code : int) = 1 <= code && code <= 12', 1), (PK, 'if v < 1 || 13 < v', 'if v < 1 || 12 < v', 2)], [W, SW]),
 16: (both, 'class 9 counts as kharif', [(PS, 'code = 8 || code = 10 || code = 11', 'code = 8 || code = 9 || code = 10 || code = 11', 1), (PK, 'v = 8 || v = 10 || v = 11', 'v = 8 || v = 9 || v = 10 || v = 11', 2)], [W]),
 17: (both, 'the usual area is missing when it is 0', [(PS, 'then -1 else sown_years maps ground j 8', 'then -1 else if sown_years maps ground j 8 = 0 then -1 else sown_years maps ground j 8', 1), (PK, 'usual = t.#eight; beside }', 'usual = (if t.#eight = 0 then -1 else t.#eight); beside }', 1)], [W, SW]),
 18: (both, 'the common land does not ask for data in the year of the season', [(PS, 'data_before maps 8 r c && has_data (code_at maps j r c)', 'data_before maps 8 r c && 1 <= code_at maps j r c && code_at maps j r c <= 14', 1), (PK, 'if v < 1 || 13 < v then common_row', 'if v < 1 || 14 < v then common_row', 1)], [W]),
 19: (both, 'all land is that of the first year', [(PS, 'a.land_ = inside maps ground j && 0 <=', 'a.land_ = inside maps ground 0 && 0 <=', 1), (PK, 'let all = Season_join.add areas j 14 in', 'let all = Season_join.add areas 0 14 in', 1)], [W]),
 20: (both, 'no areas for a common land of up to 1,000,000 cm2', [(PS, 'part_area maps ground j Common <= 0 then -1', 'part_area maps ground j Common <= 1_000_000 then -1', 2), (PK, 'if t.#all <= 0 then', 'if t.#all <= 1_000_000 then', 1)], [W]),
 21: (both, 'the eight years are those before the season from 2026 on', [(PS, 'then -1 else sown_years maps ground j 8', 'then -1 else sown_years maps ground j 8 - (if 9 <= j then part_area maps ground j (Sown 0) - part_area maps ground j (Sown 8) else 0)', 1), (PK, 'usual = t.#eight; beside }', 'usual = t.#eight - (if 9 <= j then common_part maps ground j 0 - common_part maps ground j 8 else 0); beside }', 1)], [W]),
 22: (both, 'the percent is one of the mean of seven years', [(CP, '80_000Z', '70_000Z', None)], [CO]),
 23: (both, 'exactly 5,000 km2 is too large', [(CP, 'sown i j <= 50_000_000_000_000\n', 'sown i j < 50_000_000_000_000\n', 1), (CP, 'if a > 50_000_000_000_000', 'if a >= 50_000_000_000_000', 1), (CP, 'if now > 50_000_000_000_000', 'if now >= 50_000_000_000_000', 1)], [CO]),
 24: (both, 'a usual area of 0 is a certain one', [(CE, 'no_share (x : season) = x.sown < 0 || x.usual <= 0', 'no_share (x : season) = x.sown < 0 || x.usual < 0', 1)], [SE]),
 25: (both, 'more than 5,000 km2 is a year that is too large', [((SS, SK), '100_000_000_000_000 <', '50_000_000_000_000 <', None)], [SW]),
 26: (both, 'all land is the land with data', [(SS, 'a.land_ = zone_of s cm2 j && 0 <=', 'a.land_ = total Land_spec.Land s cm2 j && 0 <=', 1), (PS, 'a.land_ = inside maps ground j && 0 <=', 'a.land_ = inside maps ground j - land_of maps ground j 14 && 0 <=', 1),
      (PK, 'let beside = { common = t.#all; land_ = all }', 'let beside = { common = t.#all; land_ = all - land_of maps ground j 14 }', 1)], [W, SW]),
 27: (both, 'exactly 75 percent is moderate', [(DS, '4 * sown <= 3 * usual', '4 * sown < 3 * usual', 1), (DK, '4 * sown <= 3 * usual', '4 * sown < 3 * usual', 1)], [W, SW]),
 28: (both, 'the sown area is given 8 times in square metres and the usual area not', [(PS, 'else 8 * part_area maps ground j (Sown j)', 'else part_area maps ground j (Sown j)', 1), (PK, 'sown = 8 * t.#sown;', 'sown = t.#sown;', 1)], [W]),
 # everywhere alike
 29: (alike, 'a season from 2033 on has no areas', missing('part_area maps ground j Common <= 0 || 16 <= j', 'part_area s cm2 j Common <= 0 || 16 <= j', 't.#all <= 0 || 16 <= j', 'a.common = 0 || 16 <= j', 'zone_of s cm2 j <= 0 || 16 <= j', 'j < 16'), [W, SW, SE, DR]),
 30: (alike, 'a common land of up to 100 cm2 is none', missing('part_area maps ground j Common <= 100', 'part_area s cm2 j Common <= 100', 't.#all <= 100', 'a.common <= 100', 'zone_of s cm2 j <= 100', '100 < part_area maps ground j Common'), [W, SW, SE, DR]),
 31: (alike, 'a common land of more than 5,000 km2 has no areas', missing('(part_area maps ground j Common <= 0 || 50_000_000_000_000 < part_area maps ground j Common)', '(part_area s cm2 j Common <= 0 || 50_000_000_000_000 < part_area s cm2 j Common)', 't.#all <= 0 || 50_000_000_000_000 < t.#all', '(a.common = 0 || 50_000_000_000_000 < a.common)', '(zone_of s cm2 j <= 0 || 50_000_000_000_000 < zone_of s cm2 j)', 'part_area maps ground j Common <= 50_000_000_000_000'), [W, SW, SE, DR]),
 32: (alike, 'class 13 is no data for the area sown', [(PS, 'has_data (code : int) = 1 <= code && code <= 13', 'has_data (code : int) = 1 <= code && code <= 12', 1), (PK, 'if v < 1 || 13 < v', 'if v < 1 || 12 < v', 2), (SM, 'says_class (v : int) = 0 < v && v < 14', 'says_class (v : int) = 0 < v && v < 13', 1)], [W, SW, SE, DR]),
 33: (alike, 'three crops are not kharif', [(PS, 'code = 8 || code = 10 || code = 11', 'code = 8 || code = 10', 1), (PK, 'v = 8 || v = 10 || v = 11', 'v = 8 || v = 10', 2), (SM, '7 < v && v < 12 && not (v = 9)', '7 < v && v < 11 && not (v = 9)', 1),
      ((PL, WS), 'land_of maps ground k 8 + land_of maps ground k 10 + land_of maps ground k 11', 'land_of maps ground k 8 + land_of maps ground k 10', 1)], [W, SW]),
 34: (alike, 'a usual area of 0 counts as a severe sign', [((DS, DK), 'if sown < 0 || usual <= 0 then 0', 'if sown < 0 || usual < 0 then 0', 1), (EM, '(m = 2) = (0 <= sown && 0 < usual', '(m = 2) = (0 <= sown && 0 <= usual', 1), (EM, '(1 <= m) = (0 <= sown && 0 < usual && Bigint.( < ) a (Bigint.mul 85Z (Bigint.of_int usual)))', '(1 <= m) = (0 <= sown && ((sown = 0 && usual = 0) || 0 < usual && Bigint.( < ) a (Bigint.mul 85Z (Bigint.of_int usual))))', 1),
      (CE, 'x.usual <= 0', 'x.usual < 0', 2)], [W, SW, SE, DR]),
 35: (alike, 'more than 5,000 km2 has no crops and drought', [((SS, SK, SF, GF, GB, 'source/season/classes_spec.ml', 'source/season/classes_kernel.ml'), '100_000_000_000_000 <', '50_000_000_000_000 <', 0), (EM, '(Bigint.mul 10_000Z (Bigint.mul 1_000_000Z 10_000Z))', '(Bigint.mul 5_000Z (Bigint.mul 1_000_000Z 10_000Z))', 1)], [W, SW, SE, DR]),
 36: (alike, 'exactly 85 percent is moderate', [((DS, DK), '20 * sown < 17 * usual', '20 * sown <= 17 * usual', 1), (SG, '20 * sown < 17 * usual', '20 * sown <= 17 * usual', 1), (EM, 'Bigint.( < ) a (Bigint.mul 85Z', 'Bigint.( <= ) a (Bigint.mul 85Z', 1),
      (CP, '800Z * season < 85Z * eight', '800Z * season <= 85Z * eight', 1), (CP, 'else if q < 8_500 then level = 1 else level = 0', 'else if q < 8_500 then level = 1 else if q = 8_500 then level <= 1 && 0 <= level else level = 0', 1)], [W, SW, SE, DR, CO]),
 37: (alike, 'pixels from the 401st of a row on are never common', [(CP, 'data_before i r k 8 && has_data (value_at i i.season r k)', 'k < 400 && data_before i r k 8 && has_data (value_at i i.season r k)', 1), (CP, '1 <= v && v <= 13 && check_data i r k 8)', 'k < 400 && 1 <= v && v <= 13 && check_data i r k 8)', 1),
      (CP, 'is_class i 7 r k && is_class i i.season r k', 'is_class i 7 r k && is_class i i.season r k && k < 400', 1)], [CO]),
 38: (alike, 'a season from 2033 on is refused', [(CP, '8 <= n && 0 <= i.season && i.season < n', '8 <= n && 0 <= i.season && i.season < n && i.season < 16', 2), (CP, 'i.season < 0 || n <= i.season', 'i.season < 0 || n <= i.season || 16 <= i.season', 2)], [CO]),
 39: (alike, 'a season without a usual area is certain', [(CE, 'x.usual <= 0', 'x.usual < 0', 2)], [SE, DR]),
 40: (alike, 'the land sown in 2024 is left out of the usual land of a later season than 2032', [(CP, 'if 0 < n then sown_in i (n - 1) + sown i (n - 1) else 0', 'if 0 < n then sown_in i (n - 1) + (if n = 8 && 16 <= i.season then 0 else sown i (n - 1)) else 0', 1),
      (CP, 'else eight_years space i c (n + 1) (s + a)', 'else eight_years space i c (n + 1) (s + (if n = 7 && 16 <= i.season then 0 else a))', 1),
      (CP, 'let[@def] upto (i : input) (n : int) (j : int) : Bigint.t = if j < n then', 'let[@def] upto (i : input) (n : int) (j : int) : Bigint.t = if j < n && not (j = 7 && 16 <= i.season) then', 1),
      (CP, 'upto i n j = (if j < n then land_of i j else 0Z) && upto i (n - 1) j = (if j < n - 1 then', 'upto i n j = (if j < n && not (j = 7 && 16 <= i.season) then land_of i j else 0Z) && upto i (n - 1) j = (if j < n - 1 && not (j = 7 && 16 <= i.season) then', 1),
      (CP, 'land_of i 6 + land_of i 7', 'land_of i 6 + (if Stdlib.( <= ) 16 i.season then 0Z else land_of i 7)', 1),
      (CP, 'let rec (same_sums @ total) (i : {i : input | accepted i}) (h : {h : input | accepted h && ', 'let rec (same_sums @ total) (i : {i : input | accepted i}) (h : {h : input | accepted h && i.season = h.season && ', 1)], [CO]),
}
def apply(native, edits):
    for files, old, new, times in edits:
        rx = re.compile(r'\s+'.join(re.escape(w) for w in old.split()) + (r'\s*?\n' if old.endswith('\n') else ''))
        for f in ([files] if isinstance(files, str) else files):
            p = native/f; text = p.read_text(); n = len(rx.findall(text))
            want = 1 if times is None else times
            # a list of files: each has to have it at least once, but with 0 it may have none
            assert (n >= want if not isinstance(files, str) or times is None else n == want), f'{f}: {n} times: {old[:70]}'
            p.write_text(rx.sub(lambda m: new, text))
SCRIPT = {W: ['whole/build.sh'], SW: ['source/whole/build.sh'], SE: ['source/season/build.sh', 'source/season/certain.sh'], DR: ['source/drought/build.sh'], CO: ['completions/build.sh']}
def one(copy, n, work):
    kind, what, edits, builds = C[n]; d = work/str(n); shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
    subprocess.run(['cp', '-cRP', copy/'native', d/'native'], check=True); shutil.rmtree(d/'native/build', ignore_errors=True); (d/'.tools').symlink_to((copy/'.tools').resolve())
    try: apply(d/'native', edits)
    except AssertionError as e: return n, 'NOT APPLIED', str(e)
    if n == 21:   # the change needs a function for the area of one year
        p = d/'native/whole/pixel_kernel.ml'; t = p.read_text(); i = t.index('(* The land of a season in the way')
        p.write_text(t[:i] + '''let (common_part @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps}) (k : int) : {a : int | a = part_area maps ground j (Sown k)} = part_area maps ground j (Sown k)\n''' + t[i:])
    out = []
    for b in builds:
        for s in SCRIPT[b]:
            args = ['base', 'sown', 'land'] if b == CO else []
            r = subprocess.run(['bash', d/'native'/s], capture_output=True, text=True); err = r.stdout + r.stderr; (d/(b + '_' + pathlib.Path(s).stem + '.log')).write_text(err)
            if r.returncode:
                m = re.search(r'File "([^"]+)", line (\d+)[^\n]*\n(?:(?!Warning|File ).*\n)*?Error[^\n]*(?:\n[^\n]+){0,3}', err)
                return n, f'rejected in {s}', (m.group(0)[-420:] if m else err[-400:])
        out.append(b)
    return n, 'ACCEPTED', ' '.join(out)
if __name__ == '__main__':
    copy = pathlib.Path(sys.argv[1]).resolve(); work = pathlib.Path(os.environ.get('WORK', copy.parent/'mut')); todo = [int(a) for a in sys.argv[2:]] or list(C)
    with ThreadPoolExecutor(2) as pool:
        for n, r, how in pool.map(lambda n: one(copy, n, work), todo):
            print(n, C[n][0], C[n][1], '|', r, '|', ' '.join(how.split())[:600], flush=True)
            if 'rejected' in r: shutil.rmtree(work/str(n)/'native', ignore_errors=True)

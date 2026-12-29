"""Section 4 on real tables of Chintamani. REAL: 2,676 water bodies (swb), 114 watersheds (crop_intensity, drought, deltaG_well_depth). The program's answer is compared with a join by dictionaries here."""
import os
import json, pathlib, subprocess, time, statistics as st
H = pathlib.Path(os.environ['OUT']); RUN = H/'work/prog/grids'; T = H/'real'; P = os.environ['REPO']+'/native/build/pipelines/'
L = lambda f: [x['properties'] for x in json.load(open(P+f))['features']]
w = L('A/swb.surface_waterbodies_chik_ballapur_chintamani.json'); ci = L('B/crop_intensity.chik_ballapur_chintamani_intensity.json'); dr = L('B/drought.chik_ballapur_chintamani_drought.json'); wd = L('B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json')
tx = lambda s: [-1] if s is None else [len(s), *map(ord, s)]
s = lambda v: None if v is None or v == 'NA' else str(v)
def table(rows, key, cols): return [len(cols), *(n for c in cols for n in tx(c)), len(rows), *(n for r in rows for n in (*tx(s(r[key])), len(cols), *(m for c in cols for m in tx(s(r[c])))))]
def ask(join, twice, clash, first, *more):
    q = [4, join, twice, clash, *table(*first), len(more), *(n for t in more for n in ([0] if t is None else [1, *table(*t)]))]
    (T/'jin').write_text(' '.join(map(str, q)) + '\n'); t = time.time(); subprocess.run([str(RUN), str(T/'jin'), str(T/'jout')], check=True, capture_output=True); a = list(map(int, (T/'jout').read_text().split())); t = time.time() - t
    if a[0]: return a, t
    i = 1
    def text():
        nonlocal i; n = a[i]; i += 1
        if n < 0: return None
        v = ''.join(map(chr, a[i:i+n])); i += n; return v
    def num():
        nonlocal i; i += 1; return a[i-1]
    cols = [text() for _ in range(num())]; rows = []
    for _ in range(num()): k = text(); v = [text() for _ in cols]; d = [text() for _ in range(num())]; rows.append((k, dict(zip(cols, v)), d))
    return (cols, rows), t
A = ['UID', 'area_ored', 'id', 'on_drainage_line']; C = ['area_in_ha', 'id', 'cropping_intensity_2024']; D = ['area_in_ha', 'id', 'avg_dryspell']
(cols, rows), t = ask(0, 1, 1, (w, 'mws_uid_list', A), (ci, 'uid', C), (dr, 'uid', D), (wd, 'uid', ['area_in_ha', 'weighted_avg_yeild']))
K = {r['uid']: r for r in ci}; want = [r for r in w if s(r['mws_uid_list']) in K]; ok = [r['UID'] for r in want] == [v['UID'] for _, v, _ in rows] and all(v['cropping_intensity_2024'] == s(K[k]['cropping_intensity_2024']) for k, v, _ in rows)
gone = [r for r in w if s(r['mws_uid_list']) not in K]; many = [r for r in gone if '|' in str(r['mws_uid_list'])]
ar = lambda l: (len(l), round(st.mean(r['area_ored'] for r in l), 3), round(st.median(r['area_ored'] for r in l), 3), round(sum(r['area_ored'] for r in l)))
print(f'water bodies with the figures of their watershed, inner, last: {len(rows)} lines of {len(w)}, right by dictionaries: {ok}, {t:.1f} s; lines with a column in doubt {sum(bool(d) for *_, d in rows)} ({sorted({x for *_, d in rows for x in d})})')
print('  (number, mean, median, sum of area_ored) all', ar(w), 'kept', ar(want), 'gone', ar(gone), f'of those gone with several watersheds in the key: {len(many)}, e.g.', repr(many[0]['mws_uid_list']) if many else None)
print('  the id given with last:', rows[0][1]['id'], ' of the watershed; of the water body:', want[0]['id'])
cs = [r for r in w if s(r['census_id'])]; print('second table: water bodies found in the census', ar(cs))
(cols, rows), t = ask(0, 1, 1, (w, 'UID', ['area_ored']), (cs, 'UID', ['census_id', 'water_spread_area_of_water_body'])); print(f'inner with these by UID: {len(rows)} lines, {t:.1f} s; share of all bodies {len(rows)/len(w):.1%}, of the area {sum(float(v["area_ored"]) for _, v, _ in rows)/sum(r["area_ored"] for r in w):.1%}, mean area {st.mean(float(v["area_ored"]) for _, v, _ in rows):.2f} and not {st.mean(r["area_ored"] for r in w):.2f}')
dup = [r for r in ci] ; a, t = ask(1, 1, 1, (ci, 'uid', C), (w, 'mws_uid_list', A)); print('watersheds first, their water bodies second, refuse:', a); (c2, r2), t = ask(1, 0, 1, (ci, 'uid', C), (w, 'mws_uid_list', A)); s1 = sum(r['area_in_ha'] for r in ci); s2 = sum(float(v['area_in_ha']) for _, v, _ in r2); print(f'  all, left: {len(r2)} lines from {len(ci)}; area_in_ha summed over the lines {s2:.0f} ha and not {s1:.0f}')
big = sorted(w, key=lambda r: -r['area_ored'])[:20]; print('of the 20 largest water bodies, lost:', sum(s(r['mws_uid_list']) not in K for r in big))

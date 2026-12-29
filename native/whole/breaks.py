"""Deliberate mistakes in the way from pixels to figures. Vox has to reject each, with a proof that fails.
Those in a definition have to break a law or the code.
Those under FOUND are in the definition, the code and the laws, and the examples of edges.ml have to find them. Needs `whole/build.sh` first."""
import pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/whole'
WHOLE = (here/'order.txt').read_text().split()
P, PL, K, T, L, W, A = 'pixel_kernel', 'pixel_laws', 'land_kernel', 'land_tree', 'land_laws', 'land_spec', 'whole'
CHANGES = {
 # class areas
 'swaps the areas of classes 8 and 9': (P, 'let #{ Zone_kernel.a = a7; b = a8; c = a9 }', 'let #{ Zone_kernel.a = a7; b = a9; c = a8 }'),
 'takes the raster code 15 for land without data': (P, 'Zone_kernel.totals z ground 13 14 0', 'Zone_kernel.totals z ground 13 15 0'),
 'gives land without data as class 13': (P, 'at 13 = t.a13 && at 14 = t.a14', 'at 13 = t.a14 && at 14 = t.a13'),
 'does not look for code 0': (P, 'whole = (unused = 0)', 'whole = true'),
 'does not check a class in the array': (P, 'at 6 = t.a6 && at 7 = t.a7 in', 'at 6 = t.a6 in'),
 'does not check the array': (P, 'if t.fine && check_years areas maps ground m 0 t.years then', 'if t.fine then'),
 'takes the pixels of the year before': (P, 'let t = year maps ground j in', 'let t = year maps ground (if j > 0 then j - 1 else j) in'),
 'does not ask for an area for each row': (P, 'if Iarray.length ground <> Iarray.length z then nothing', 'if false then nothing'),
 'hands on drought classes that were refused': (P, 'if d.ok && 0 <= all && rest.known then', 'if 0 <= all && rest.known then'),
 'gives the drought of the first year for all': (P, 'let d = Season_join.drought areas x m j in', 'let d = Season_join.drought areas x m 0 in'),
 # pixels from the maps
 'takes a pixel outside as one without data': (P, 'Zone_kernel.code (0 <= v) v &&', 'Zone_kernel.code true v &&'),
 'starts each row one pixel late': (P, 'check_rows z raw width (r + 1) (from + width)', 'check_rows z raw width (r + 1) (from + width + 1)'),
 'does not check the pixels': (P, 'check_maps maps raws width 0 && check_ground', 'check_ground'),
 'does not check the area of a pixel': (P, 'check_maps maps raws width 0 && check_ground ground given 0', 'check_maps maps raws width 0'),
 # pixels to parts
 'loses the last pixel of a row': (T, 'if 0 <= c && c < Iarray.length row then\n    let t : tree', 'if 0 <= c && c < Iarray.length row - 1 then\n    let t : tree'),
 'loses the first row': (T, 'years_parts (rows_parts t x z j 0)', 'years_parts (rows_parts t x z j 1)'),
 'loses the last year': (T, 'if 0 <= j && j < Iarray.length x.maps then\n    let i', 'if 0 <= j && j < Iarray.length x.maps - 1 then\n    let i'),
 'counts a pixel twice': (T, 'then insert t (land_at x row r c) j p else t', 'then insert (insert t (land_at x row r c) j p) (land_at x row r c) j p else t'),
 'leaves out pixels without data': (T, 'if counts (Zone.pixel row c) then insert t', 'if counts (Zone.pixel row c) && Zone.pixel row c < 14 then insert t'),
 'gives a pixel the soil of the next column': (T, 'then insert t (land_at x row r c) j p', 'then insert t (land_at x row r (c + 1)) j p'),
 'puts land of any gradient together': (T, '&& a.soil = b.soil && a.gradient = b.gradient', '&& a.soil = b.soil'),
 'adds an area to the wrong year': (T, 'a :: add rest (j - 1) p', 'a :: add rest j p'),
 'replaces an area where it should add': (T, 'if j <= 0 then (a + p) :: rest', 'if j <= 0 then p :: rest'),
 'lets a part grow without a bound': (T, 'if same l q.land_ && area_in q.areas j + p <= 2_000_000_000_000 then\n      Node', 'if same l q.land_ then\n      Node'),
 'loses the left half of the tree': (T, '| Node (a, q, b) -> listed a (q :: listed b rest)', '| Node (_, q, b) -> q :: listed b rest'),
 # parts to terrain
 'does not check the parts': (K, '|| not (check_parts l qs (Iarray.length l.kind))', ''),
 'does not check the soil of a part': (K, '&& get l.soil (n - 1) = q.land_.soil', ''),
 'does not check the areas of a part': (K, '&& check_areas l q.areas (n - 1) l.years', ''),
 'reads areas year by year': (K, 'get l.area (l.years * i + (j - 1)) = a', 'get l.area (l.years * (j - 1) + i) = a'),
 'does not look for code 0 in the runoff': (K, '|| not (check_codes x 0)', ''),
 'lets the weather run past the maps': (K, '14 * f + 5 > first_of (years - 1) 3 ||', ''),
 'does not check the choice for water': (K, '|| l.water_runs_off <> x.water_runs_off', ''),
 'takes water as holding all rain': (A, 'let x = pixels_of dry soil gradient water_runs_off in', 'let x = pixels_of dry soil gradient false in'),
 'swaps soil and gradient': (A, 'let x = pixels_of dry soil gradient water_runs_off in', 'let x = pixels_of dry gradient soil water_runs_off in'),
 'gives water for pixels that were not read': (A, 'if dry.read && check_shape soil', 'if check_shape soil'),
 'gives crops for pixels that were not read': (P, 'if not read || not r.held', 'if not r.held'),
 'says that pixels were read when they were not': (P, 'let refused = { read; ', 'let refused = { read = true; '),
 'does not check the shape of the soil': (A, 'check_shape soil height width 0 && ', ''),
 'does not check the shape of the slope': (A, ' && check_shape gradient height width 0 then', ' then'),
 'checks the shape with rows and columns swapped': (A, 'check_shape soil height width 0', 'check_shape soil width height 0'),
 'takes a pixel without an area': (P, '&& 1 <= get given r && check_ground', '&& check_ground'),
 'swaps the two choices for water': (A, 'on = water dry soil gradient true height', 'on = water dry soil gradient false height'),
 'gives an accepted balance without its days': (K, 'land_ = l; balance = b }', 'land_ = l; balance = { b with runoff = Iarray.of_list [] } }'),
 'gives an accepted balance without its rain': (K, 'land_ = l; balance = b }', 'land_ = l; balance = { b with rain = Iarray.of_list [] } }'),
 'gives land without its soil': (K, 'accepted = true; land_ = l;', 'accepted = true; land_ = { l with soil = Iarray.of_list [] };'),
 'marks an accepted balance as refused': (K, 'land_ = l; balance = b }', 'land_ = l; balance = { b with accepted = false } }'),
 'marks accepted crops as refused': (P, 'accepted = true; maps; ground; crops = c;', 'accepted = true; maps; ground; crops = { c with accepted = false };'),
 # definitions of the land
 'definition takes code 13 for land without data': (W, 'if code = 14 then 0 else code', 'if code = 13 then 0 else code'),
 'definition counts pixels outside': (W, '1 <= code && code <= 14', '1 <= code && code <= 15'),
 'definition gives land without data a runoff': (W, 'if l.kind = 0 then 0 else Day.scs', 'Day.scs'),
 # the area sown and the usual area, in the code
 'common land without the year of the season': (P, 'if v < 1 || 13 < v then common_row', 'if false then common_row'),
 'common land of the first seven years': (P, 'let g = gain_of maps r c p 8 in', 'let g = gain_of maps r c p 7 in'),
 'a year without data counts as not sown': (P, 'if v < 1 || 13 < v then -1', 'if v < 1 || 13 < v then gain_of maps r c p (n - 1)'),
 'the usual area over all land': (P, 'if g < 0 then common_row maps j r p row (c + 1) all sown eight', 'if g < 0 then common_row maps j r p row (c + 1) all sown (eight + p)'),
 'the area sown over all land': (P, 'if g < 0 then common_row maps j r p row (c + 1) all sown eight', 'if g < 0 then common_row maps j r p row (c + 1) all (if v = 8 || v = 10 || v = 11 then sown + p else sown) eight'),
 'class 9 for 8 in the year of the season': (P, '(if v = 8 || v = 10 || v = 11 then sown + p else sown) (eight', '(if v = 9 || v = 10 || v = 11 then sown + p else sown) (eight'),
 'class 9 for 8 in the eight years': (P, 'else if v = 8 || v = 10 || v = 11 then a + p else a', 'else if v = 9 || v = 10 || v = 11 then a + p else a'),
 'class 13 as no data': (P, 'if v < 1 || 13 < v then -1', 'if v < 1 || 12 < v then -1'),
 'the first pixel of a row is not compared': (P, 'let t = common_row maps j r p row 0 0 0 0 in', 'let t = if Iarray.length row = 0 then #{ all = 0; sown = 0; eight = 0 } else common_row maps j r p row 1 0 0 0 in'),
 'the eight years of the pixel beside it': (P, 'let v = code_of maps (n - 1) r c in', 'let v = code_of maps (n - 1) r (c + 1) in'),
 'the first row is not compared': (P, '  common_rows maps ground j 0 0 0 0', '  if height maps j = 0 then #{ all = 0; sown = 0; eight = 0 } else common_rows maps ground j 1 0 0 0'),
 'the area sown is not taken 8 times': (P, 'sown = 8 * t.#sown; usual', 'sown = t.#sown; usual'),
 'the two areas are exchanged': (P, 'sown = 8 * t.#sown; usual = t.#eight; beside', 'sown = t.#eight; usual = 8 * t.#sown; beside'),
 'no common land counts as nothing sown': (P, 'then { sown = -1; usual = -1; beside }', 'then { sown = 0; usual = 0; beside }'),
 'only the area sown is missing': (P, 'then { sown = -1; usual = -1; beside }', 'then { sown = -1; usual = 0; beside }'),
 'the common land given as all land': (P, '{ common = t.#all; land_ = all }', '{ common = all; land_ = all }'),
 'all land without the pixels without data': (P, 'let all = Season_join.add areas j 14 in', 'let all = Season_join.add areas j 13 in'),
 'the common land of the first season for all': (P, 'let l = land_of_season maps ground j all in', 'let l = land_of_season maps ground 0 all in'),
 'the area sown of whole classes': (P, '{ d.season with sown = l.sown; usual = l.usual }', '{ d.season with usual = l.usual }'),
 'the usual area of whole classes': (P, '{ d.season with sown = l.sown; usual = l.usual }', '{ d.season with sown = l.sown }'),
 'the classes of the areas of whole classes': (P, 'labels = Drought_kernel.all_weeks season 25 0', 'labels = d.labels'),
 # definitions
 'definition has other crops as kharif': ('pixel_spec', 'code = 8 || code = 10', 'code = 9 || code = 10'),
 'definition has class 0 as data': ('pixel_spec', '1 <= code && code <= 13', '0 <= code && code <= 13'),
 'definition has no data as data': ('pixel_spec', '1 <= code && code <= 13', '1 <= code && code <= 14'),
 'definition leaves out the year of the season': ('pixel_spec', 'data_before maps 8 r c && has_data (code_at maps j r c)', 'data_before maps 8 r c'),
 'definition leaves out the eight years': ('pixel_spec', 'data_before maps 8 r c && has_data (code_at maps j r c)', 'has_data (code_at maps j r c)'),
 'definition has seven years in the common land': ('pixel_spec', 'data_before maps 8 r c &&', 'data_before maps 7 r c &&'),
 'definition has seven years in the usual area': ('pixel_spec', 'then -1 else sown_years maps ground j 8', 'then -1 else sown_years maps ground j 7'),
 'definition counts sown land outside the common land': ('pixel_spec', 'is_common maps j r c && (match q with Common -> true | Sown k -> is_kharif (code_at maps k r c))', 'match q with Common -> is_common maps j r c | Sown k -> is_kharif (code_at maps k r c)'),
 'definition leaves out land without data': ('pixel_spec', 'Zone_laws.below z ground 15', 'Zone_laws.below z ground 14'),
 'definition takes the land of the year after': (W, 'day_in x rain (year_of d 0)', 'day_in x rain (year_of d 0 + 1)'),
}
# Changes of the definition, the code and the laws together, which Vox accepts. The examples of edges.ml have to find them.
FOUND = {
 'the season of 2026 needs data in 2025 too': [('pixel_spec', 'data_before maps 8 r c && has_data (code_at maps j r c)', 'data_before maps 8 r c && has_data (code_at maps j r c) && (j <> 9 || has_data (code_at maps 8 r c))'),
  (P, '      if g < 0 then common_row', '      let w = code_of maps 8 r c in ghost_ (has_data_def w);\n      if g < 0 || (j = 9 && (w < 1 || 13 < w)) then common_row'),
  (PL, '(k : {k : int | 0 <= k && k < 8}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}', '(k : {k : int | 0 <= k && k < 9}) -> (r : int) -> (c : int) -> {u : unit | alike maps j k r c}'),
  (PL, 'then all_data maps j r c 8 full else', 'then begin all_data maps j r c 8 full; full 8 r c; alike_def maps j 8 r c end else')],
 'a season after 2027 has no area sown and no usual area': [('pixel_spec', 'Common <= 0 then -1 else', 'Common <= 0 || 10 < j then -1 else'), (P, 'if t.#all <= 0 then', 'if t.#all <= 0 || 10 < j then'),
  (PL, 'let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j &&', 'let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j <= 10 &&'),
  (PL, 'let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j &&', 'let (kharif_agrees @ total) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j <= 10 &&')],
}
def one(item, link=False):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in WHOLE: shutil.copy(f, t)
        for f in WHOLE: shutil.copy(here/f'{f}.ml', t)
        for part, a, b in change if link else [change] if change else []:
            p = t/f'{part}.ml'; s = p.read_text()
            assert s.count(a) >= 1, f'{name}: the text to change is not there'
            p.write_text(s.replace(a, b) if link else s.replace(a, b, 1))
        for f in WHOLE:
            r = subprocess.run([str(here.parent/'areas/voxc'), '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, f + ': ' + r.stdout + r.stderr
        if link:
            shutil.copy(here/'edges.ml', t); objects = [m.split('/')[-1] + '.cmx' for m in [*(here.parent/'join/order.txt').read_text().split(), *WHOLE]]
            r = subprocess.run([str(here.parent/'areas/voxc'), '-O3', '-I', '+unix', 'unix.cmxa', 'areas.cmx', *objects, 'edges.ml', '-o', 'edges'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, r.stdout + r.stderr
            return name, 0, ', '.join(re.findall('WRONG ([^:]*)', subprocess.run([t/'edges'], capture_output=True, text=True).stdout))
    return name, 0, ''
name, code, out = one(('nothing changed', None))
if code: sys.exit('the unchanged files do not compile:\n' + out[:600])
print('accepted    nothing changed'); bad = 0
with ThreadPoolExecutor(2) as pool:
    for name, code, out in pool.map(one, CHANGES.items()):
        ok = code != 0 and 'could not be proved' in out; bad += not ok
        print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, '' if ok else out[:700])
    missed = 0
    for name, code, out in pool.map(lambda c: one(c, True), FOUND.items()):
        ok = code == 0 and out; missed += not ok; print('found      ' if ok else 'NOT FOUND  ', name, f'[{out[:300]}]')
print(f'{len(CHANGES) - bad} of {len(CHANGES)} rejected, {len(FOUND) - missed} of {len(FOUND)} found by the examples'); sys.exit(bad + missed > 0)

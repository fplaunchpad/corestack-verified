"""Mistakes on purpose, one at a time, on a copy of the files: breaks.py [code|both|run] [name...]. Needs build.sh first.
`code`: in the proved code alone. Vox has to reject each, or test.py has to find it where the program only stops.
`both`: in the definition, and in the code where it says the same. The proofs or test.py have to find it.
`run`: in the parts that read and write, which are not proved. test.py has to find it."""
import pathlib, re, shutil, subprocess, sys, tempfile; from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; out = native / 'build/source_drought'
python = native.parent / '.tools/venv/bin/python'; new = [*(here / 'order.txt').read_text().split(), 'through']
S, K, T, R = 'full_spec.ml', 'full_kernel.ml', 'through.ml', 'run.ml'
CODE = {
 'years without data are not looked at': [(K, 'match gap pixels.seen here with', 'match (None : int option) with')],
 'the pixel after the one without data is named': [(K, 'refused [: :] old (Not_seen k)', 'refused [: :] old (Not_seen (k + 1))')],
 'the years with data taken as cropland': [(K, 'let w = sky_of g p pixels.cropland old in', 'let w = sky_of g p pixels.seen old in')],
 'the years with data given as the number of map pixels': [(K, 'least pixels.known here', 'least pixels.seen here')],
 'the greatest number for the least': [(K, '= if v < m then v else m in', '= if v < m then m else v in')],
 'the classes with no onset': [(K, 'let j = joined_of g p pixels.cropland l in', 'let j = joined_of g p pixels.cropland old in')],
 'the two records of rain are not compared': [(K, 'if not (H.same_rain v o (O.year_count o)) then', 'if false then')],
 'other rain for every watershed': [(K, 'if not (H.same_rain v o (O.year_count o)) then', 'if true then')],
 'fractions are not looked at': [(K, 'if not (all_binary g.covers 8) then', 'if false then')],
 'an array of library code not compared': [(K, 'if are_seasons g l then l else', 'if true then l else')],
 'the names for every fault of the files': [(K, 'refused cells l (No_files f)', 'refused cells l (No_files (Not Names))')],
 'the names for a row without an area': [(K, '| Not_ready f -> ghost_ (refusal_right_def g p { pixels; seasons = l; cells; answer = Refused (No_files f) } (No_files f)); refused cells l (No_files f)',
     '| Not_ready _ -> refused cells l (No_files (Not Names))')],
 'another reason for a watershed without a name': [(K, 'refused cells l (No_files (Not Names))', 'refused cells l Other_rain')],
 'the rain cells of the cropland for the onset': [(K, 'K.rows_of s region window Every 0', 'K.rows_of s region window Crop 0')],
 'the number of pixels not looked at': [(K, 'if not (Bigint.( <= ) 1Z (W.length every) && Bigint.( <= ) (W.length every) 100_000Z) then weather Pixels else ', '')],
 'onsets left out': [(K, 'here; onsets; weather = x', 'here; onsets = []; weather = x')],
 'the place in the outline without the projection': [(K, 'let region = Cells_spec.flat_region s.degree s.region in let window', 'let region = s.region in let window')],
 'the first pixel of a row left out': [(K, 'then row_of s region w r 0', 'then row_of s region w r 1')],
 'pixels outside the outline looked at': [(K, 'if Areas.Outline_answer.has w y x then', 'if true then')],
 # A stop is not excluded, so these are for the tests.
 'stops for nine seasons': [(K, 'let old = blank g in', 'let old = blank g in if 8 < Iarray.length old then failwith "too many";')],
 'seasons a year later, which are not taken': [(K, 'year = 2017 + j', 'year = 2018 + j')],
}
two = lambda a, b, *fs: [(f, a, b) for f in fs]
BOTH = {
 'seven years with data are enough': [(S, 'Values.item seen k = 8', '7 <= Values.item seen k'), (S, 'Values.item z.pixels.seen k = 8', '7 <= Values.item z.pixels.seen k'),
     (K, 'Values.item seen k = 8', '7 <= Values.item seen k'), (K, 'Values.get seen k = 8', '7 <= Values.get seen k')],
 'years without data do not matter': [(S, 'all_seen z.pixels.seen (spots i.site) && ', ''), (K, 'match gap pixels.seen here with', 'match (None : int option) with')],
 'nine maps for the cropland': two('first_maps g.covers 8', 'first_maps g.covers 9', S),
 'the maps before the second': [(S, "raster = t.raster } :: first_maps rest (n - 1)", "raster = t.raster } :: first_maps rest (n - 2)")],
 'west and north exchanged': two('left = binary_of f.left; top = binary_of f.top', 'left = binary_of f.top; top = binary_of f.left', S),
 'width and height exchanged': two('wide = binary_of f.wide; high = binary_of f.high', 'wide = binary_of f.high; high = binary_of f.wide', S),
 'the exponent a step higher': two('Binary (m, e) -> { m; e }', 'Binary (m, e) -> { m; e = e + 1 }', S),
 'the cropland on the part of the rain': two('grid = g.grid; images = g.images }', 'grid = g.grid; images = g.rain_part }', S),
 'the images begin a row later': two('images = g.images; rain = g.rain_part', 'images = { g.images with row = g.images.row + 1 }; rain = g.rain_part', S),
 'NDWI for NDVI': two('ndvi = g.ndvi', 'ndvi = g.ndwi', S), 'ET and PET exchanged': two('et = g.et; pet = g.pet', 'et = g.pet; pet = g.et', S),
 'evapotranspiration by the years of the greenness': two('first_water = g.first_water', 'first_water = g.first_green', S),
 'NDVI for NDWI': two('ndwi = g.ndwi', 'ndwi = g.ndvi', S), 'NDVI for clear': two('clear = g.clear', 'clear = g.ndvi', S),
 'the greenness by the years of evapotranspiration': two('first_green = g.first_green', 'first_green = g.first_water', S),
 'rain by the years of the greenness': two('first_rain = g.first_rain', 'first_rain = g.first_green', S),
 'rain for evapotranspiration': two('et = p.et;', 'et = p.rain;', S), 'maps in the files after the first only': two('covers = g.covers; soil', 'covers = (match g.covers with [] -> [] | _ :: l -> l); soil', S),
 'cloudy years always count': two('cloudy_years = g.cloudy_years', 'cloudy_years = true', S), 'one year is always enough': two('least = g.least', 'least = 1', S),
 'soil and slope exchanged': two('soil = p.soil; slope = p.slope', 'soil = p.slope; slope = p.soil', S),
 'evapotranspiration for rain': two('name = p.climate; rain = p.rain', 'name = p.climate; rain = p.et', S),
 'the climate takes the name of the watershed': two('name = p.climate;', 'name = p.name;', S),
 'the week of the year before': two('36 + (n - 1)', '35 + (n - 1)', S), 'seasons from 2018': two('W.one_a_year l 2017', 'W.one_a_year l 2018', S) + two('year = 2017 + j', 'year = 2018 + j', K),
 'the place a column further': two('Cells_spec.place s.images r c :: spots_row', 'Cells_spec.place s.images r (c + 1) :: spots_row', S) + two('Cells_spec.place s.images r c :: next', 'Cells_spec.place s.images r (c + 1) :: next', K),
 # The statement says less: full_meaning.ml has to see it.
 'the onset of the classes is not stated': two('&& weeks_in (question g p z) z.seasons (Iarray.length z.seasons)\n', '', S),
 'the onsets beside the classes are not stated': two(' && O.right (question g p z) (Onsets f.onsets)', '', S),
 'the rain cells are not stated': two('are_seasons g z.seasons && cells_right g p z\n  && all_seen', 'are_seasons g z.seasons && all_seen', S),
 'one record of rain is not stated': [(S, '&& H.same_rain i (question g p z) (O.year_count (question g p z)) && O.right', '&& O.right')],
 'the cropland is not stated': two('all_binary g.covers 8 && C.right (maps_of g) (Pixels z.pixels) && are_seasons', 'all_binary g.covers 8 && are_seasons', S),
 'binary numbers are not stated': two('all_binary g.covers 8 && C.right (maps_of g) (Pixels z.pixels) && are_seasons', 'C.right (maps_of g) (Pixels z.pixels) && are_seasons', S),
 'the seasons are not stated': two('(Pixels z.pixels) && are_seasons g z.seasons && cells_right', '(Pixels z.pixels) && cells_right', S),
 'the least number may be less': two('none_below known l n && one_has known l n', 'none_below known l n', S), 'the least number may be more': two('none_below known l n && one_has known l n', 'one_has known l n', S),
 'the classes are not stated': two('&& J.is_answer (joined_of g p z.pixels.cropland z.seasons) (Answer (f.lists, f.weather, Figures f.figures))', '', S),
 'any onset is refused rightly': two('&& not (O.satisfies (question g p z) c)', '', S), 'any images are refused rightly': two('&& not (W.satisfies i c)', '', S),
 'any maps are refused rightly': two('No_cropland c -> not (C.satisfies (maps_of g) c)', 'No_cropland _ -> true', S), 'fractions are always a reason': two('Fractions -> not (all_binary g.covers 8)', 'Fractions -> true', S),
 'any pixel is without data': two(' && not (Values.item z.pixels.seen k = 8)', '', S), 'any files are refused rightly': two('No_files f -> G.refusal_right (files_of g p) f', 'No_files _ -> true', S),
 'any rain is other rain': two('\n    && not (H.same_rain i (question g p z) (O.year_count (question g p z)))', '', S),
}
RUN = {
 'rain and stations exchanged': [(T, '{ H.rain; stations;', '{ H.rain = stations; stations = rain;')],
 'ET and PET exchanged': [(T, 'et = r.et; pet = r.pet', 'et = r.pet; pet = r.et')], 'the first record for every case': [(T, 'incr calls;', '')],
 'the cropland of another case kept': [(T, 'when at = k && maps == covers', 'when at < k || maps == covers')],
 'the outline not taken': [(T, 'outline = i.outline', 'outline = []')], 'soil and slope exchanged': [(T, 'soil = i.soil; slope = i.slope', 'soil = i.slope; slope = i.soil')],
 'the name of the watershed for the climate': [(T, 'climate = i.climate.name', 'climate = i.name')], 'the row without an area is the one after it': [(T, 'no area, size: %d" r', 'no area, size: %d" (r + 1)')], 'marks exchanged': [(T, 'Rain -> 1 | Rain_and_fallback -> 2', 'Rain -> 2 | Rain_and_fallback -> 1')],
 'the day of Kerala twice': [(T, 's.year s.kerala_day s.day', 's.year s.kerala_day s.kerala_day')], 'the rain cells given as cropland': [(T, '(numbers f.lists.crop)', '(numbers f.lists.cells)')],
 'rain and normal exchanged': [(T, '(numbers x.rain) (numbers x.normal)', '(numbers x.normal) (numbers x.rain)')], 'the days of the stations not read': [(T, 'station_days })', 'station_days = rain_days })')],
 'a binary number read as another': [(R, 'Binary (m, if m = 0 then 0 else e)', 'Binary (m, if m = 0 then 0 else e + 1)')],
}
def change(path, a, b):
    """Puts [b] for [a], wherever the lines of the file are broken."""
    s = path.read_text(); n = re.sub(r'\s+'.join(map(re.escape, a.split())), lambda _: b.strip(), s)
    assert n != s, f'{path.name}: {a} is not there'; path.write_text(n)
def vox(where, *a): return subprocess.run([str(native / 'areas/voxc'), '-O3', *a], cwd=where, capture_output=True, text=True)
def build(changes):
    """What finds the changes, or None. The finished stages are taken as they are compiled."""
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for f in out.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in (*new, 'run'): (t / f.name).symlink_to(f)
        (t / 'vendor').symlink_to(out / 'vendor')
        for m in new: shutil.copy(here / f'{m}.ml', t)
        shutil.copy(out / 'run.ml', t)
        for f, a, b in changes: change(t / f, a, b)
        for m in new:
            r = vox(t, '-c', m + '.ml'); text = r.stdout + r.stderr
            if r.returncode: return ('proof' if 'could not be proved' in text else 'ERROR'), m, text
        r = vox(t, *(out / 'link').read_text().split())
        if r.returncode: return 'ERROR', 'run', r.stdout + r.stderr
        r = subprocess.run([str(python), str(here / 'test.py'), '200', '1', str(t / 'run')], capture_output=True, text=True)
        if not r.returncode: return None
        return ('test', 'an answer differs', '') if 'differ: [' in r.stdout else ('test', 'the program stops', '') if 'assert r.returncode == 0' in r.stderr \
            else ('ERROR', 'test.py', r.stderr[-400:])
def main():
    kinds, only = sys.argv[1:2] or ['code', 'both', 'run'], sys.argv[2:]; bad = 0; r = build([])
    if r: sys.exit(f'the unchanged files fail: {r}')
    with ThreadPoolExecutor(2) as pool:
        for kind in kinds:
            table = {k: v for k, v in {'code': CODE, 'both': BOTH, 'run': RUN}[kind].items() if not only or k in only}; count = {}
            def safe(c):
                try: return build(c)
                except AssertionError as e: return 'ERROR', str(e), ''
            for name, r in zip(table, pool.map(safe, table.values())):
                good = r is not None and r[0] != 'ERROR'; bad += not good; count[r and r[0]] = count.get(r and r[0], 0) + 1
                print(f'{kind}: {name}:', 'NOT FOUND' if r is None else f'{r[0]}, {r[1]}' + ('' if good else r[2][:600]), flush=True)
            print(f'{kind}: {len(table)} changes, found by', count)
    print('not found or in error:', bad); sys.exit(bad > 0)
main()

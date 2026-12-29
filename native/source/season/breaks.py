"""Mistakes on purpose, one at a time, on a copy of the files: python3 breaks.py [code|both|run|joined] [name...].
Needs build.sh first, and `joined` needs joined.sh and prepare.py.
`code`: in the proved code alone. Vox has to reject each.
`both`: in the definition, and in the code where it says the same. The proofs, the known answers or test.py have to find it.
`run`: in the program that reads the files, which is not proved. The known answers or test.py have to find it.
`joined`: in joined.ml, in code or definition. The proofs or joined_test.py have to find it."""
import pathlib, re, shutil, subprocess, sys, tempfile; from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; out = native / 'build/source_season'
python = native.parent / '.tools/venv/bin/python'
order = [(here / f'{m}.ml').resolve() for m in (here / 'order.txt').read_text().split()]; names = [f.name for f in order]
CS, CK, WS, WL, WK, SH, FS, FK, R = 'cells_spec.ml', 'cells_kernel.ml', 'weather_spec.ml', 'weather_laws.ml', 'weather_kernel.ml', 'shared_season.ml', 'classes_spec.ml', 'classes_kernel.ml', 'read.ml'
SP, IW, IG, DS, DK, HO = 'indices_spec.ml', 'indices_water.ml', 'indices_green.ml', 'drought_spec.ml', 'drought_kernel.ml', 'handover.ml'     # finished stages
KNOWN = 'if v = -15_010 || v = -15_000 then 1 else 0'
CODE = {
 'refuses everything': [(WK, 'match fault i with\n  | Some c -> refused c',
     'match fault i with\n  | Some c -> refused c\n  | None when true -> refused Years')],
 'a wrong reason': [(WK, 'then refused Pixels', 'then refused Cells')],
 'figures for a place that the images do not reach around': [(WK, 'else if not (satisfies i Reach) then Some Reach ', '')],
 'settings not looked at': [(WK, 'else if not (satisfies i Settings) then Some Settings ', '')],
 'length of the lists not looked at': [(WK,
     'if not (Bigint.( <= ) 1Z n && Bigint.( <= ) n 100_000Z) then refused Pixels\n    else ', '')],
 'a cell that is not there': [(WK, 'else if not (none_missing every) then refused Cells\n', '')],
 'the record of the year before': [(WK, 'let t0 = read_for i l j in', 'let t0 = read_for i l (if 0 < j then j - 1 else j) in')],
 'rain a week late': [(WK, 'rain_of t.rain t.first_rain t.cells (19 + (m - 18))',
     'rain_of t.rain t.first_rain t.cells (20 + (m - 18))')],
 'weeks out of season are dry': [(WK, 'rain_small t (m - 18) q); q\n      end else -1\n    | Week_normal',
     'rain_small t (m - 18) q); q\n      end else 0\n    | Week_normal')],
 'SPI in thousandths': [(WK, 'Low -> -15_010', 'Low -> -1_501')], 'an SPI that is not decided is known': [(WK, KNOWN, KNOWN.replace('v = -15_010 || v = -15_000', 'v <> 0'))],
 'a low SPI is not known': [(WK, KNOWN, KNOWN.replace('v = -15_010 || ', ''))], 'known from the season before': [(WK, 'let p = 22 * j + m in', 'let p = (if 0 < j then 22 * j - 22 else 0) + m in')],
 'SPI of the next window': [(WK, 't.cells (19 + k) n in', 't.cells (20 + k) n in')], 'SPI of the year before': [(WK, 't.cells (19 + k) n in', 't.cells (19 + k) (n - 1) in')],
 'not decided given as missing': [(WK, 'Missing -> 0 | Open -> -1_000_000', 'Missing -> 0 | Open -> 0')],
 'VCI and MAI exchanged': [(WK, 'vci = numbers Greenness; mai = numbers Moist', 'vci = numbers Moist; mai = numbers Greenness')],
 'rain and normal exchanged': [(WK, 'rain = numbers Week_rain; normal = numbers Week_normal',
     'rain = numbers Week_normal; normal = numbers Week_rain')],
 'cropland and cells exchanged': [(WK, 'crop = Cells_kernel.array_of (list Crop); cells = Cells_kernel.array_of every',
     'crop = Cells_kernel.array_of every; cells = Cells_kernel.array_of (list Crop)')],
 'the last season left out': [(WK, '= seasons g l kind years in', '= seasons g l kind (years - 1) in')],
 'two windows exchanged': [(WK, 'f 5; f 6; f 7;', 'f 6; f 5; f 7;')],
 'the season put in front': [(WK, 'Iarray.append a c', 'Iarray.append c a')],
 'an array of library code not compared': [(CK, 'if check a l 0 then a else', 'if true then a else')],
 'a column further east': [(CK, 'let x = s.images.col + c in', 'let x = s.images.col + c + 1 in')],
 'the first pixel of a row left out': [(CK, 'then row_of s region w which r 0', 'then row_of s region w which r 1')],
 'other land taken as cropland': [(CK,
     'if Values.get s.cropland (place s.images r c) = 1 then place s.images r c :: rest else rest',
         'place s.images r c :: rest')],
 'the outline not projected': [(WK, 'let region = flat_region s.degree s.region in', 'let region = s.region in')],
 'maps of other years': [(FK, 'if not (same_years i.maps i.weather.seasons 0) then', 'if false then')],
 'classes for other weather': [(FK, 'Pixel_kernel.run (values i.maps) i.width i.ground x in',
     'Pixel_kernel.run (values i.maps) i.width i.ground { x with rain = x.normal } in')],
 'classes for another watershed': [(FK, 'weather = x; pixels = r }', 'weather = { x with onset = x.vci }; pixels = r }')],
 'no land for any watershed': [(FK, 'else if not (good_sizes i) then begin', 'else if true then begin')],
 'maps that do not fit are taken': [(FK, 'else if not (good_sizes i) then begin', 'else if false then begin')],
 'too large when a class is severe': [(FK, 'if r.accepted then begin', 'if r.accepted && not (List.exists (fun (d : Season_join.drought) -> List.mem 3 d.labels) r.drought) then begin'),
     (FK, '| None -> wrong ()', '| None -> let a = No_land (Large 0) in ghost_ (is_answer_def i a); a')],
 'the names are not compared': [(FK, 'if not (same_name i.name i.weather.name) then', 'if false then')],
 'maps of another watershed for good ones': [(FK, 'if not (same_name i.name i.weather.name) then', 'if true then')],
 'the year after the one that is too large': [(FK, 'then Some j\n', 'then Some (j + 1)\n')],
 # A stop is not excluded, so these are for the tests.
 'good classes are held back by a stop': [(FK, 'if r.accepted then begin', 'if false then begin')],
 'stops for more than 50 pixels': [(WK, 'let g : fit = i in', 'if Bigint.( < ) 50Z n then failwith "too many"; let g : fit = i in')],
 'stops from the ninth season on': [(WK, 'let g : fit = i in', 'if 8 < count i.seasons then failwith "too many"; let g : fit = i in')],
}
two = lambda a, b, *fs: [(f, a, b) for f in fs]
BOTH = {
 'no cosine': [(CS, 'p.x * great () * cosine (p.y * turn () / degree)', 'p.x * great () * one ()')],
     'three terms of the series': two('Stdlib.( < ) k 12', 'Stdlib.( < ) k 3', CS),
 'latitude and longitude exchanged': [(CS,
     '{ x = p.x * great () * cosine (p.y * turn () / degree) / (degree * one ()); y = p.y * great () / degree }',
         '{ x = p.y * great () * cosine (p.x * turn () / degree) / (degree * one ()); y = p.x * great () / degree }')],
 'an earth of 6,378,137 m': two('111195051976652323058Z', '111319490793273572647Z', CS),
     'rain columns from Greenwich': two('180Z * c', '0Z * c', CS),
 'rain rows from 60 north': two('50Z * great ()', '60Z * great ()', CS), 'ten rain cells to a degree': two('20Z *', '10Z *', CS),
 'rain cell of the pixel next to it': [(CS, '| Every -> cell_under s (s.images.row + r) (s.images.col + c)',
     '| Every -> cell_under s (s.images.row + r) (s.images.col + c + 1)'), (CK, '| Every -> cell_under s y x',
         '| Every -> cell_under s y (x + 1)')],
 'a row further south': [(CS, 'belongs s.grid region (s.images.row + r)', 'belongs s.grid region (s.images.row + r + 1)'), (CK,
     'let y = s.images.row + r in', 'let y = s.images.row + r + 1 in'), (CK, 'cell_under s y x', 'cell_under s (y - 1) x')],
 'cells of the cropland only': [(CS, '| Every -> cell_under s (s.images.row + r) (s.images.col + c) :: rest',
     '| Every -> if Values.item s.cropland (place s.images r c) = 1 then cell_under s (s.images.row + r) (s.images.col + c) :: rest else rest'), (CK, '| Every -> cell_under s y x :: rest', '| Every -> if Values.get s.cropland (place s.images r c) = 1 then cell_under s y x :: rest else rest')],
 'an SPI that is not decided is known': [(WS, 'Low | Not_low -> 1 | Missing | Open -> 0', 'Low | Not_low | Open -> 1 | Missing -> 0'),
     (WK, KNOWN, KNOWN.replace('v = -15_010 || v = -15_000', 'v <> 0'))],
 'SPI of the season before': [(WS, 'verdict_in (read_for i l j) m', 'verdict_in (read_for i l (if 0 < j then j - 1 else j)) m'), (WK, 'let t0 = read_for i l j in', 'let t0 = read_for i l (match kind with Index -> if 0 < j then j - 1 else j | _ -> j) in'),
     (WK, 'season_reads i l j;', 'season_reads i l j; season_reads i l (match kind with Index -> if 0 < j then j - 1 else j | _ -> j);')],
 'not decided given as missing': two('Missing -> 0 | Open -> -1_000_000', 'Missing -> 0 | Open -> 0', WS, WK),
 'SPI in thousandths': two('Low -> -15_010', 'Low -> -1_501', WS, WK) + two('v = -15_010', 'v = -1_501', WK), 'at -1.5 is under it': two('Not_low -> -15_000', 'Not_low -> -15_001', WS, WK) + two('v = -15_000', 'v = -15_001', WK),
 'one year for all seasons': [(WS, '{ year = s.year; first_green', '{ year = first i; first_green')],
     'weeks a place too early': [(WS, 'Rain (m - 18) q', 'Rain (m - 19) q')],
 
 'cloudy years always count': two('cloudy_years = i.cloudy_years', 'cloudy_years = true', WS),
     'ET and PET exchanged': two('et = i.et; pet = i.pet', 'et = i.pet; pet = i.et', WS),
 'years in any order': [(WS, '(season_at l (n - 1)).year = year + (n - 1) && one_a_year', 'one_a_year')],
     'seven seasons are enough': two('8 <= count i.seasons', '7 <= count i.seasons', WS),
 'no season has to be good': two('good_seasons i.seasons (count i.seasons)', 'good_seasons i.seasons 0', WS),
     'no matter what the images reach': two('Reach -> reached i.site', 'Reach -> true', WS),
 'reach a pixel further than the images': [(CS, 's.images.down s.images.across\n', '(s.images.down + 1) s.images.across\n')],
 'no matter what cells there are': two('Cells -> none_missing (listed i.site Every)', 'Cells -> true', WS),
     'no matter what the cropland says': [(WS, ' && Indices_season.all_in i.site.cropland 0 1 (Iarray.length i.site.cropland)',
         '')],
 'no matter whether clear is there': [(WS,
     '    && Indices_season.has_images i.clear 23 i.first_green (last i) (size i.site.images)\n', '')],
         'no pixel is enough': two('Bigint.( <= ) 1Z', 'Bigint.( <= ) 0Z', WS, WK),
 'no matter what year a map is of': [(FS, 'm.year = (season_at s j).year && ', '')],
     'maps may be fewer': two('[] -> j = Iarray.length s |', '[] -> true |', FS),
 'nothing said of the SPI': [(SH, 'Drought_spec.low_spi s.spi (n - 1) = low_spi t (n - 1) && Drought_spec', 'Drought_spec'), (SH,
     'scanty s.rain s.normal k || low_spi t k', 'scanty s.rain s.normal k')],
 'MAI of 50% is moderate': two('2 * e <= p then 2', '2 * e < p then 2', SH), 'VCI of the wrong limit': two('4_000 then 2',
     '4_100 then 2', SH), 'the onset does not count': two('(s.onset <= k\n', '(0 <= s.onset\n', SH),
 # The statement says less: season_meaning.ml has to see it.
 'the classes are not stated': [(SH, ' && windows_right (read_for i l j) s 22\n\n', '\n\n')], 'the last window is not stated': [(SH, 'windows_right (read_for i l j) s 22\n\n', 'windows_right (read_for i l j) s 21\n\n')],
 'the weeks are not stated': [(SH, ' && weeks_right (read_for i l j) s 25 &&', ' &&')],
 'only the first year is stated': [(FS, 'is_drought i l maps ground d j && are_droughts i l maps ground rest (j + 1) m', 'is_drought i l maps ground d j')],
 'the labels are not stated': [(FS, 'Pixel_kernel.same d.labels (Season_spec.labels d.season) && ', '')],
 # Said a second time in season_meaning.ml.
 'rain cell under the south side of a pixel': [(CS, 'let y : number = centre_y s.grid r in', 'let h : number = s.grid.half_height in let y : number = Bigint.( - ) (centre_y s.grid r) h in')],
 'rain cell by x without the cosine': [(CS, 'let c : number = cosine (y * turn () / great ()) * great () in', 'let c : number = one () * great () in')],
 'rows and columns of the rain exchanged': [(CS, 'place s.rain (q - s.rain.row) (k - s.rain.col) else -1', 'place s.rain (k - s.rain.col) (q - s.rain.row) else -1')],
 'evapotranspiration by the years of the greenness': two('first_water = i.first_water', 'first_water = i.first_green', WS),
 'NDWI taken for NDVI': two('ndvi = i.ndvi; ndwi = i.ndwi', 'ndvi = i.ndwi; ndwi = i.ndwi', WS), 'cells read as cropland': two('crop = l.crop; cells = l.cells;', 'crop = l.cells; cells = l.cells;', WS),
 'the onset a week later': [(WS, 'Set_in -> q = (season_at i.seasons j).onset', 'Set_in -> q = (season_at i.seasons j).onset + 1')],
 '40% of the normal in four weeks is not scanty': two('5 * r <= 2 * n', '5 * r < 2 * n', DS, DK), 'half the normal is dry': two('2 * r < n', '2 * r <= n', DS, DK),
 '85% of the usual land is moderate': two('20 * sown < 17 * usual', '20 * sown <= 17 * usual', DS, DK), '75% is moderate': two('4 * sown <= 3 * usual', '4 * sown < 3 * usual', DS, DK),
 'the usual area of the common land of 2017': [(FS, 'd.season.usual = Pixel_spec.usual_area maps ground j', 'd.season.usual = Pixel_spec.usual_area maps ground 0')],
 'the area sown of the year before': [(FS, 'd.season.sown = Pixel_spec.sown_area maps ground j', 'd.season.sown = Pixel_spec.sown_area maps ground (j - 1)')],
 'the contract does not say how much was compared': [(FS, '&& Pixel_spec.are_compared f.pixels.compared f.pixels.maps f.pixels.ground 0 (count i.weather.seasons)', '')],
 'severe needs only two indicators': two('2 <= at_least 2 a b c && at_least 1 a b c = 3', '2 <= at_least 2 a b c', DS), 'a missing SPI counts as low': two('Low -> true | Not_low | Missing | Open -> false', 'Low | Missing -> true | Not_low | Open -> false', SH),
 # Limits.
 'a day with more than 200 mm is missing': two('if 0 <= v && v <= 2_000_000 then v', 'if 0 <= v && v <= 200_000 then v', SP, IW),
 'codes of evapotranspiration are read as numbers': two('32_700', '32_767', SP, IW), 'an index over 0.95 is missing': two('if -10_000 <= v && v <= 10_000 then v', 'if -10_000 <= v && v <= 9_500 then v', SP, IG),
 'at most 10,000 pixels': two('100_000Z', '10_000Z', WS, WK), 'at most 1,000 rows and columns': two('<= 10_000', '<= 1_000', CS), 'images begin before row 1,000,000': two('p.row <= 1_000_000', 'p.row < 1_000_000', CS),
 'week 0 is no onset': two('-1 <= s.onset &&', '-1 <= s.onset && s.onset <> 0 &&', WS), 'week 53 is no onset': two('s.onset <= 53', 's.onset <= 52', WS), 'rain from 1950 on': two('1900 <= i.first_rain', '1950 <= i.first_rain', WS),
 'up to 2099': two('last i <= 2100', 'last i <= 2099', WS), 'up to 79 seasons': two('count i.seasons <= 80', 'count i.seasons <= 79', WS),
 'names of the same length': two(' && same_bytes a b (Text.size a)', '', FS), 'names that begin alike': two('Text.size a = Text.size b && ', '', FS), 'no names': two('1 <= Text.size a && ', '', FS),
 'maps of up to 1,000 rows': two('Iarray.length i.ground <= 40_000', 'Iarray.length i.ground <= 1_000', FS), 'over 1,000 km2 is too large': two('100_000_000_000_000 <', '10_000_000_000_000 <', FS, FK), 'land outside counts': two('if 0 <= Join_spec.cell v', 'if -1 <= Join_spec.cell v', FS),
}
RUN = {
 'sown printed for usual': [('run.ml', 'd.season.sown d.season.usual', 'd.season.sown d.season.sown')],
 'the common land printed for all land': [('run.ml', 'numbers [a.common; a.land_]', 'numbers [a.common; a.common]')],
 'onset and year exchanged': [(R, 'let year = int () in let onset = int () in', 'let onset = int () in let year = int () in')], 'ET and PET exchanged': [(R,
         'let et = images () in let pet = images () in', 'let pet = images () in let et = images () in')],
 'latitude first': [(R, 'let x = coordinate () in let y = coordinate () in',
     'let y = coordinate () in let x = coordinate () in')], 'degrees in another unit': [(R,
         'degree = Areas.Outline_exact.degree ()', 'degree = Bigint.( * ) 2Z (Areas.Outline_exact.degree ())')],
 'parts taken as holes': [(R, 'let region = many (int ()) (fun () -> many (int ()) (fun () -> many (int ()) corner)) in',
     'let region = [List.concat (many (int ()) (fun () -> many (int ()) (fun () -> many (int ()) corner)))] in')],
 'rows and columns exchanged': [(R, 'let row = int () in let col = int () in let down = int () in let across = int () in',
     'let col = int () in let row = int () in let across = int () in let down = int () in')],
 'NDVI taken for clear': [(R, 'clear = r.clear', 'clear = r.ndvi')], 'the name of the maps not read': [(R, '{ name = of_maps; weather', '{ name; weather')], 'years of the maps not read': [(R,
     '{ Classes_spec.year; values }', '{ Classes_spec.year = min year 2017; values }')],
}
J = 'joined.ml'
# Takes the drought figures away from a right answer and gives this reason.
DROP = 'let r : Source_spec.answer = (match Source_kernel.run f with Figures g -> Figures { g with dry = None; no_dry = %s } | q -> q) in'
JOINED = {
 'the weather that was given': [(J, 'let r = Source_kernel.run f in', 'let r = Source_kernel.run i.files in')],
     'the outline beside the images': [(J, 'let w = sky_of i in', 'let w = i.sky in')],
 'other years': [(J, 'else if not (same_years i) then', 'else if false then')], 'lists of nothing': [(J, 'let a = Answer (l, x, r) in',
     'let a = Answer ({ l with crop = l.cells }, x, r) in')],
 'refuses everything': [(J, 'else if not (same_years i) then', 'else if true then')],
 'another name for every watershed': [(J, 'if not (Source_spec.same_name i.files.name i.sky.name) then', 'if true then')],
 'the names are not compared': [(J, 'if not (Source_spec.same_name i.files.name i.sky.name) then', 'if false then')],
 'the names are not in the statement': [(J, 'same_years i && Source_spec.same_name i.files.name i.sky.name && are_lists', 'same_years i && are_lists'), (J, 'if not (Source_spec.same_name i.files.name i.sky.name) then', 'if false then')],
 'drought is left out with no reason': [(J, 'let r = Source_kernel.run f in', DROP % 'None')],
 'drought is left out for the weather': [(J, 'let r = Source_kernel.run f in', DROP % 'Some Weather')],
 'drought is left out as too large': [(J, 'let r = Source_kernel.run f in', DROP % 'Some (Zone 0)')],
 'only the first season is stated': [(J, 'is_exact i l j d.season && all_exact i l rest (j + 1) m', 'is_exact i l j d.season')],
 'defined with the outline beside the images': [(J, 'region = Source_spec.region_of i.files.outline', 'region = s.region')],
     'defined with another unit': [(J, 'Shared_whole.Exact.degree ()', 'Areas.Outline_exact.degree ()')],
 'defined for images of any year': [(J, 'first i.sky = 2017 && ', '')], 'defined for any number of seasons': [(J,
     ' && Source_spec.years_of i.files.covers = count i.sky.seasons', '')],
 'defined for the season after': [(J, 'is_exact i l j d.season', 'is_exact i l (j + 1) d.season')],
}
def build_joined(changes):
    top = native / 'build/source_joined'
    with tempfile.TemporaryDirectory(dir=top) as t:
        t = pathlib.Path(t)
        for f in top.glob('*.cm[ix]'): (t / f.name).symlink_to(f)
        for f in [*top.glob('*.o')]: (t / f.name).symlink_to(f)
        (t / 'vendor').symlink_to(top / 'vendor')
        for m in ('joined', 'through', 'run'):
            for e in ('.cmi', '.cmx', '.o'): (t / (m + e)).unlink(missing_ok=True)
            shutil.copy(top / f'{m}.ml', t)
        for f, a, b in changes: change(t / f, a, b)
        for m in ('joined', 'through'):
            r = vox(t, '-c', m + '.ml')
            if r.returncode: return ('proof' if 'could not be proved' in r.stderr else 'ERROR'), m, r.stderr
        r = vox(t, *(top / 'link').read_text().split())
        if r.returncode: return 'ERROR', 'run', r.stderr
        r = subprocess.run([str(python), str(here / 'joined_test.py'), str(t / 'run'), 'refusals'], capture_output=True,
            text=True)
        return ('test', f"joined_test.py ({r.stdout.count('WRONG')})", '') if 'WRONG' in r.stdout else ('ERROR',
            'joined_test.py', r.stderr[-400:]) if r.returncode else None
def change(path, a, b):
    """Puts [b] for [a], wherever the lines of the file are broken."""
    s = path.read_text(); n = re.sub(r'\s+'.join(map(re.escape, a.split())), lambda _: b.strip(), s)
    assert n != s, f'{path.name}: {a} is not there'; path.write_text(n)
def vox(where, *a): return subprocess.run([str(native / 'areas/voxc'), '-O3', *a], cwd=where, capture_output=True, text=True)
base = [f'{m}.cmx' for m in re.findall(r'\S+', ' '.join(['values', 'rounding', *(pathlib.Path(m).name
    for m in (native / 'join/order.txt').read_text().split()), *(m for m in (native / 'whole/order.txt').read_text().split()
        if m != 'whole'),
    *(pathlib.Path(m).name for m in (native / 'indices/order.txt').read_text().split() if m.startswith(('indices/', 'gamma/')))]))]
def build(changes):
    """What finds the changes, or None. What comes before the first changed file is taken as it is compiled."""
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t); every = [m[:-4] + '.ml' for m in base] + names; first = min([every.index(f) for f, _, _ in changes if f in every], default=len(every))
        for m in ['areas.cmx', *(n[:-3] + '.cmx' for n in every[:first])]:
            for e in ('.cmi', '.cmx', '.o'): (t / m).with_suffix(e).symlink_to((out / m).with_suffix(e))
        for f in [*(out / f for f in every[first:len(base)]), *order, here / 'read.ml', here / 'run.ml', here / 'edges.ml']: shutil.copy(f, t)
        for f, a, b in changes: change(t / f, a, b)
        for f in every[first:]:
            r = vox(t, *(['-w', '-228'] if f[:-3] + '.cmx' in base else []), '-c', f); text = r.stdout + r.stderr
            if r.returncode:
                return ('proof' if 'could not be proved' in text else 'not total' if 'expected to be total' in text
                    or 'cannot be total' in text else 'ERROR'), f, text
        r = vox(t, '-c', 'read.ml')
        if r.returncode: return 'ERROR', 'read.ml', r.stdout + r.stderr
        for f in ('run', 'edges'):
            r = vox(t, '-I', '+unix', 'unix.cmxa', 'areas.cmx', *base, *(n[:-3] + '.cmx' for n in names), 'read.cmx', f + '.ml',
                '-o', f)
            if r.returncode: return 'ERROR', f, r.stdout + r.stderr
        found = []; r = subprocess.run([str(t / 'edges')], capture_output=True, text=True)
        if r.returncode:
            found.append(f"known answers ({sum(l.startswith('wrong') for l in r.stdout.splitlines())})" if 'wrong:' in r.stdout
                else 'known answers (stopped)')
        # The second program is slower, and only asked when the known answers are right.
        r = None if found else subprocess.run([str(python), str(here / 'test.py'), '120', '1', str(t / 'run')], capture_output=True, text=True)
        if r and r.returncode:
            found.append('second program' if 'differ: [' in r.stdout else 'second program (stopped)'
                if 'CalledProcessError' in r.stderr else 'ERROR in test.py ' + r.stderr[-300:] + r.stdout[-300:])
        if not found and subprocess.run([str(t / 'edges'), 'sizes'], capture_output=True).returncode: found.append('known answers of the largest size')
        return ('test', ' and '.join(found), '') if found else None
def main():
    only = sys.argv[2:]; kinds = sys.argv[1:2] or ['code', 'both', 'run', 'joined']; bad = 0
    r = build_joined([]) if kinds == ['joined'] else build([])
    if r: sys.exit(f'the unchanged files fail: {r}')
    with ThreadPoolExecutor(2) as pool:
        for kind in kinds:
            table = {k: v for k, v in {'code': CODE, 'both': BOTH, 'run': RUN, 'joined': JOINED}[kind].items() if not only
                or k in only}; count = {}
            for name, r in zip(table, pool.map(build_joined if kind == 'joined' else build, table.values())):
                good = r is not None and 'ERROR' not in r[0] + r[1]; bad += not good
                count[r and r[0]] = count.get(r and r[0], 0) + 1
                print(f'{kind}: {name}:', 'NOT FOUND' if r is None else f'{r[0]}, {r[1]}' + ('' if good else r[2][:600]),
                    flush=True)
            print(f'{kind}: {len(table)} changes, found by', count)
    print('not found or in error:', bad); sys.exit(bad > 0)
main()

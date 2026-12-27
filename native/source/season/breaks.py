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
CODE = {
 'refuses everything': [(WK, 'match fault i with\n  | Some c -> refused c',
     'match fault i with\n  | Some c -> refused c\n  | None when true -> refused Years')],
 'a wrong reason': [(WK, 'then refused Pixels', 'then refused Cells')],
 'figures for a place that the images do not reach around': [(WK, 'else if not (satisfies i Reach) then Some Reach ', '')],
 'bounds not looked at': [(WK, 'else if not (satisfies i Bounds) then Some Bounds ', '')],
 'length of the lists not looked at': [(WK,
     'if not (Bigint.( <= ) 1Z n && Bigint.( <= ) n 100_000Z) then refused Pixels\n    else ', '')],
 'a cell that is not there': [(WK, 'else if not (none_missing every) then refused Cells\n', '')],
 'the record of the year before': [(WK, 'let t0 = read_for i l j in', 'let t0 = read_for i l (if 0 < j then j - 1 else j) in')],
 'rain a week late': [(WK, 'rain_of t.rain t.first_rain t.cells (19 + (m - 18))',
     'rain_of t.rain t.first_rain t.cells (20 + (m - 18))')],
 'weeks out of season are dry': [(WK, 'rain_small t (m - 18) q); q\n      end else -1\n    | Week_normal',
     'rain_small t (m - 18) q); q\n      end else 0\n    | Week_normal')],
 'SPI in thousandths': [(WK, 'Low -> -15_010', 'Low -> -1_501')], 'an SPI that is not decided is known': [(WK,
     'Low | Not_low -> 1 | Missing | Open -> 0', 'Low | Not_low | Open -> 1 | Missing -> 0')],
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
 'no land although there are figures': [(FK, 'if r.accepted then begin', 'if false then begin'), (FK, 'No_land in',
     'Other_years in')],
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
 'an SPI that is not decided is known': two('Low | Not_low -> 1 | Missing | Open -> 0',
     'Low | Not_low | Open -> 1 | Missing -> 0', WS, WK),
 'not decided given as missing': two('Missing -> 0 | Open -> -1_000_000', 'Missing -> 0 | Open -> 0', WS, WK),
 'SPI in thousandths': two('Low -> -15_010', 'Low -> -1_501', WS, WK), 'at -1.5 is under it': two('Not_low -> -15_000',
     'Not_low -> -15_001', WS, WK),
 'one year for all seasons': [(WS, '{ year = s.year; first_green', '{ year = first i; first_green')],
     'weeks a place too early': [(WS, 'Rain (m - 18) q', 'Rain (m - 19) q')],
 'bounds of the first season for all': [(WS, 'g_low = s.low; g_high = s.high',
     'g_low = (season_at i.seasons 0).low; g_high = (season_at i.seasons 0).high')],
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
}
RUN = {
 'sown printed for usual': [('run.ml', 'd.season.sown d.season.usual', 'd.season.sown d.season.sown')],
 'bounds exchanged': [(R, 'let low = ints () in let high = ints () in let onset',
     'let high = ints () in let low = ints () in let onset')], 'ET and PET exchanged': [(R,
         'let et = images () in let pet = images () in', 'let pet = images () in let et = images () in')],
 'latitude first': [(R, 'let x = coordinate () in let y = coordinate () in',
     'let y = coordinate () in let x = coordinate () in')], 'degrees in another unit': [(R,
         'degree = Areas.Outline_exact.degree ()', 'degree = Bigint.( * ) 2Z (Areas.Outline_exact.degree ())')],
 'parts taken as holes': [(R, 'let region = many (int ()) (fun () -> many (int ()) (fun () -> many (int ()) corner)) in',
     'let region = [List.concat (many (int ()) (fun () -> many (int ()) (fun () -> many (int ()) corner)))] in')],
 'rows and columns exchanged': [(R, 'let row = int () in let col = int () in let down = int () in let across = int () in',
     'let col = int () in let row = int () in let across = int () in let down = int () in')],
 'NDVI taken for clear': [(R, 'clear = r.clear', 'clear = r.ndvi')], 'years of the maps not read': [(R,
     '{ Classes_spec.year; values }', '{ Classes_spec.year = min year 2017; values }')],
}
J = 'joined.ml'
JOINED = {
 'the weather that was given': [(J, 'let r = Source_kernel.run f in', 'let r = Source_kernel.run i.files in')],
     'the outline beside the images': [(J, 'let w = sky_of i in', 'let w = i.sky in')],
 'other years': [(J, 'if not (same_years i) then', 'if false then')], 'lists of nothing': [(J, 'let a = Answer (l, x, r) in',
     'let a = Answer ({ l with crop = l.cells }, x, r) in')],
 'refuses everything': [(J, 'if not (same_years i) then', 'if true then')],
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
    *(pathlib.Path(m).name for m in (native / 'indices/order.txt').read_text().split() if m.startswith('indices/'))]))]
def build(changes):
    """What finds the changes, or None. What comes before the first changed file is taken as it is compiled."""
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t); first = min([names.index(f) for f, _, _ in changes if f in names], default=len(names))
        for m in ['areas.cmx', *base, *(n[:-3] + '.cmx' for n in names[:first])]:
            for e in ('.cmi', '.cmx', '.o'): (t / m).with_suffix(e).symlink_to((out / m).with_suffix(e))
        for f in [*order, here / 'read.ml', here / 'run.ml', here / 'edges.ml']: shutil.copy(f, t)
        for f, a, b in changes: change(t / f, a, b)
        for f in names[first:]:
            r = vox(t, '-c', f); text = r.stdout + r.stderr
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
        r = subprocess.run([str(python), str(here / 'test.py'), '240', '1', str(t / 'run')], capture_output=True, text=True)
        if r.returncode:
            found.append('second program' if 'differ: [' in r.stdout else 'second program (stopped)'
                if 'CalledProcessError' in r.stderr else 'ERROR in test.py ' + r.stderr[-300:] + r.stdout[-300:])
        return ('test', ' and '.join(found), '') if found else None
def main():
    only = sys.argv[2:]; kinds = sys.argv[1:2] or ['code', 'both', 'run', 'joined']; bad = 0
    r = build_joined([]) if kinds == ['joined'] else build([])
    if r: sys.exit(f'the unchanged files fail: {r}')
    with ThreadPoolExecutor(3) as pool:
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

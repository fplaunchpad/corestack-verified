"""Deliberate mistakes in the joins between the stages. Vox has to reject each, with a proof that fails.
Those in a definition have to break a law or the code. Needs `join/build.sh` first."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/join'
JOIN = ['join_spec', 'join_laws', 'join_kernel', 'water_join', 'season_spec', 'season_join']
K, W, S = 'join_kernel', 'water_join', 'season_join'
CHANGES = {
 # what goes where
 'gives runoff to the balance as rain': (W, 'Balance_kernel.run r q et', 'Balance_kernel.run q r et'),
 'gives rain to the balance twice': (W, 'Balance_kernel.run r q et', 'Balance_kernel.run r r et'),
 'returns rain as runoff': (W, 'rain = r; runoff = q', 'rain = r; runoff = r'),
 'swaps dry and wet ground': (K, 'Kernel.watershed_day rain y.dry y.average y.wet', 'Kernel.watershed_day rain y.wet y.average y.dry'),
 'swaps vegetation and moisture': (S, 'spi; vci; mai; sown', 'spi; vci = mai; mai = vci; sown'),
 'swaps rain and normal rain': (S, 'rain; normal; spi; vci', 'rain = normal; normal = rain; spi; vci'),
 'swaps sown and usual land': (S, 'mai; sown; usual }', 'mai; sown = usual; usual = sown }'),
 # units
 'takes the gradient in millionths': (K, 'Int.Refined.div (gradient + 50) 100 else', 'gradient else'),
 'rounds the gradient down': (K, 'Int.Refined.div (gradient + 50) 100', 'Int.Refined.div gradient 100'),
 'takes the rain index in ten-thousandths': (S, 'then milli_of (get x.spi i)', 'then get x.spi i'),
 'rounds the rain index towards 0': (S, '- (Int.Refined.div (9 - x) 10)', '- (Int.Refined.div (0 - x) 10)'),
 'forgets the factor of 8': (S, 'else 8 * k', 'else k'),
 # codes
 'takes a single other crop as kharif': (K, '| 9 -> if s = 1', '| 9 -> if s = 0'),
 'gives plantation the cover of shrub': (K, '| 5 | 12 -> 2\n  | 6 | 13 -> 0', '| 5 | 12 | 13 -> 2\n  | 6 -> 0'),
 'takes land without a soil code as A': (K, 'else if soil = 0 then 3', 'else if soil = 0 then 0'),
 'takes soils 11 to 14 one group off': (K, 'then soil - 11', 'then soil - 10'),
 'counts land without data': (K, 'if get l.kind i = 0 then 0\n', 'if get l.kind i = -7 then 0\n'),
 'reads double crops for other crops': (S, 'other = class_at areas j 9', 'other = class_at areas j 10'),
 'reads the land without data one class off': (S, 'gap = class_at areas j 14', 'gap = class_at areas j 13'),
 'leaves double crops out of kharif': (S, 'then a + b + c else -2', 'then a + c else -2'),
 'hides land without data from drought': (S, 'if class_at areas j 14 = 0 && 0 < all', 'if class_at areas j 14 >= 0 && 0 < all'),
 'takes a year without land as a year without crops': (S, '= 0 && 0 < all then begin', '= 0 then begin'),
 'hides the land without data': (W, 'no_data = no_data.areas', 'no_data = []'),
 # dates
 'starts November a day late': (K, 'then a + 123', 'then a + 124'),
 'starts March by the days of a common year': (K, 'then b - 122', 'then a + 243'),
 'has a leap day a year early': (K, 'Int.Refined.div (j + 1) 4 in', 'Int.Refined.div (j + 2) 4 in'),
 'starts the balance a day early': (W, 'Kernel.rain_of rain (k + 5) && check', 'Kernel.rain_of rain (k + 4) && check'),
 'takes the land of the year before': (K, 'let y = layer l j s n in', 'let y = layer l (j - 1) s n in let j = if j > 0 then j - 1 else j in'),
 'reads areas year by year': (K, 'get l.area (l.years * i + j)', 'get l.area (l.years * j + i)'),
 'leaves out a season': (K, '(season l n rain e j 1 (season l n rain e j 2 next))', '(season l n rain e j 2 next)'),
 'starts the season a week early': (S, 'get all (52 * j + 18 + (w - 1)) && check', 'get all (52 * j + 17 + (w - 1)) && check'),
 'takes the onset as counted from the season': (S, 'else v - 19', 'else v'),
 'takes the windows of the next year': (S, 'get all (22 * j + (w - 1)) && check', 'get all (22 * (j + 1) + (w - 1)) && check'),
 # missing checks
 'does not check the land of a season': (K, '&& Iarray.length y.ground = n && check y l j s n', '&& Iarray.length y.ground = n'),
 'lets a missing runoff be any number': (W, 'get q k = v', 'Balance_kernel.day q k = v'),
 'lets a missing rain be any number': (W, 'get r k = Kernel', 'Balance_kernel.day r k = Kernel'),
 'does not check the range of the rain': (W, '|| not (all_within rain (-1) 2_000_000 0)', ''),
 'does not check the length of the soils': (W, '|| Iarray.length l.soil <> n', ''),
 'does not check the codes of the land': (W, '|| not (all_known l 0)', ''),
 'does not check the weather': (S, '|| not (weather_is_good x years)', ''),
 'does not check the year': (S, '|| j >= years', ''),
 'does not check the areas': (S, 'if areas_are_good areas m && r.fine', 'if r.fine'),
 'does not check the runoff it hands on': (W, '&& check_runoff q l n rain 0 m a.days', ''),
 'does not check the weather it hands on': (S, '&& check_weeks rain x.rain j 25 && ', '&& '),
 # definitions
 'definition has March start in a common year': ('join_spec', 'july (j + 1) - 122', 'july j + 244'),
 'definition has no leap days': ('join_spec', 'then 5 + 365 * j + Int.Refined.div (j + 1) 4', 'then 5 + 365 * j'),
 'definition rounds the rain index up': ('season_spec', 'Int.Refined.div (9 - x) 10', 'Int.Refined.div (0 - x) 10'),
 'definition leaves triple crops out of kharif': ('season_spec', '+ class_area areas j 11 else', 'else'),
}
def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in JOIN: shutil.copy(f, t)
        for f in JOIN: shutil.copy(here/f'{f}.ml', t)
        if change:
            part, a, b = change; p = t/f'{part}.ml'; s = p.read_text()
            assert s.count(a) >= 1, f'{name}: the text to change is not there'
            p.write_text(s.replace(a, b, 1))
        for f in JOIN:
            r = subprocess.run([str(here.parent/'areas/voxc'), '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, f + ': ' + r.stdout + r.stderr
    return name, 0, ''
name, code, out = one(('nothing changed', None))
if code: sys.exit('the unchanged files do not compile:\n' + out[:600])
bad = 0
with ThreadPoolExecutor(6) as pool:
    for name, code, out in pool.map(one, CHANGES.items()):
        ok = code != 0 and 'could not be proved' in out; bad += not ok
        print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, '' if ok else out[:500])
print(f'{len(CHANGES) - bad} of {len(CHANGES)} rejected'); sys.exit(bad > 0)

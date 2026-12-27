"""Mistakes on purpose, one at a time, on a copy of the files.
`code`: in the code alone. Vox has to reject each.
`both`: the same mistake in the definition and in the code. The laws, the known answers or second.py have to find it."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; out = native / 'build/indices'
order = [native / f'{m}.ml' for m in (here / 'order.txt').read_text().split()]
S, G, W, L, I, H = (f'indices_{n}.ml' for n in ('spec', 'green', 'water', 'laws', 'season', 'handover'))
CODE = {
 '3 days are enough': [(G, 'if b - a >= 4 then', 'if b - a >= 3 then')],
 'cloudy images among the clear': [(G, '(max_of clear w)', '(max_of clear v)')],
 'cloud mask not used': [(G, 'if c <> -1_000_000 then c else v.#any in', 'v.#any in')],
 'cloudy years always count': [(G, 'b <> -1_000_000 && (r.cloudy_years || c <> -1_000_000) in', 'b <> -1_000_000 in')],
 'number of years not checked': [(G, '&& r.least <= s.n && s.least < s.most then', '&& s.least < s.most then')],
 'higher of the two indices': [(G, 'if s.#q < t.#q || (s.#q = t.#q && s.#exact)', 'if s.#q > t.#q || (s.#q = t.#q && s.#exact)')],
 'always sure': [(G, 'let sure = rest + (if t.m = 0 then 0 else t.m - 1) < d in', 'let sure = true in')],
 '2100 is a leap year': [(G, '(Int.Refined.rem year 100 <> 0 || Int.Refined.rem year 400 = 0)', 'true')],
 'wrong cloud bit': [(G, 'Int.Refined.div q 1024', 'Int.Refined.div q 512')],
 'bands exchanged': [(G, 'divide Nearest (10_000 * (n - b))', 'divide Nearest (10_000 * (b - n))')],
 'last year of the range left out': [(G, 'if n = r.season then s', 'if n + 1 >= r.season then s')],
 'ET of a pixel without PET': [(W, '(if 0 < t then #{ et = e; pet = t } else #{ et = 0; pet = 0 })', '#{ et = e; pet = t }')],
 'composite a day early': [(W, 'Int.Refined.div (d + n - 1) 8', 'Int.Refined.div (d + n) 8')],
 'MAI to the nearest': [(W, 'divide Down (- (10_000 * e)) p', 'divide Nearest (- (10_000 * e)) p')],
 'missing rain is -1 um': [(W, 'if a < 0 || b < 0 then -1 else a + b', 'if a < 0 then -1 else a + b')],
 'week a day short': [(W, 'let b = start l (w + m) in', 'let b = start l (w + m) - 1 in')],
 'two wet years': [(W, '3 <= r.wet', '2 <= r.wet')],
 'one limit for both sides': [(W, 'else if 66_807_202 * season', 'else if 66_807_201 * season')],
 'bounds of G exchanged': [(W, '(if rain then high else 0)', '(if rain then low else 0)')],
 'low SPI handed over at the limit': [(W, 'Low -> -1_501', 'Low -> -1_500')],
 'week late': [(I, 'let q = rain_of i.rain i.first_rain i.cells (19 + w)', 'let q = rain_of i.rain i.first_rain i.cells (20 + w)')],
 'crossed bounds taken': [(I, '&& check_ordered i.g_low i.g_high 22', '')],
 'refuses everything': [(I, 'if is_good i then begin', 'if false && is_good i then begin')],
 'VCI and MAI exchanged': [(I, 'rain; normal; spi; vci; mai; sown', 'rain; normal; spi; vci = mai; mai = vci; sown')],
}
BOTH = {
 '3 days are enough': [(S, '4 <= overlap', '3 <= overlap'), (G, 'if b - a >= 4 then', 'if b - a >= 3 then')],
 'cloudy years always count': [(S, 'best r x j p <> -1_000_000 && (r.cloudy_years || highest r x true j p 38 <> -1_000_000)', 'best r x j p <> -1_000_000'),
    (G, 'b <> -1_000_000 && (r.cloudy_years || c <> -1_000_000) in', 'b <> -1_000_000 in')],
 'number of years not checked': [(S, '&& r.least <= years r x p (r.season + 1) && a < b', '&& a < b'), (G, '&& r.least <= s.n && s.least < s.most then', '&& s.least < s.most then')],
 'NDVI twice': [(S, '(condition r ndwi p)', '(condition r ndvi p)'), (G, 'condition_of r ndwi p', 'condition_of r ndvi p')],
 'bands exchanged': [(S, '10_000 * (n - b)', '10_000 * (b - n)'), (G, '10_000 * (n - b)', '10_000 * (b - n)')],
 'mixed cloud is clear': [(S, 'Int.Refined.rem q 4 = 3', 'Int.Refined.rem q 4 = 2'), (G, 'Int.Refined.rem q 4 = 3', 'Int.Refined.rem q 4 = 2')],
 'no leap day in 2000': [(S, '|| Int.Refined.rem year 400 = 0', ''), (G, '|| Int.Refined.rem year 400 = 0', '')],
 'weeks from 4 March': [(S, '64 + l +', '63 + l +'), (G, '64 + l +', '63 + l +')],
 'composite a day early': [(S, 'Int.Refined.div (d - 1) 8', 'Int.Refined.div d 8'), (W, 'Int.Refined.div (d + n - 1) 8', 'Int.Refined.div (d + n) 8')],
 'ET of a pixel without PET': [(S, '0 < over_days pet', '0 <= over_days pet'), (W, '0 < over_days pet', '0 <= over_days pet'),
    (W, '(if 0 < t then #{ et = e; pet = t } else #{ et = 0; pet = 0 })', '#{ et = e; pet = t }')],
 'MAI to the nearest': [(S, 'rounds Down', 'rounds Nearest'), (W, 'divide Down', 'divide Nearest'), (W, 'stays Down', 'stays Nearest')],
 'MAI up to 900%': [(S, '10 * p < e', '9 * p < e'), (W, '10 * p < e', '9 * p < e')],
 'missing rain is 0': [(S, 'v <= 2_000_000 then v else -1', 'v <= 2_000_000 then v else 0'), (W, 'v <= 2_000_000 then v else -1', 'v <= 2_000_000 then v else 0')],
 'rain down': [(S, 'rounds Nearest s k q', 'rounds Down s k q'), (W, 'divide Nearest s k', 'divide Down s k')],
 'two wet years': [(S, '3 <= wet', '2 <= wet'), (W, '3 <= r.wet', '2 <= r.wet')],
 'dry years not in H': [(S, '1_000_000_000 * dry +', '0 * dry +'), (W, '1_000_000_000 * dry +', '0 * dry +')],
 'limit of -1.4': [(f, a, b) for f in (S, W, L) for a, b in (('66_807_201', '80_756_659'), ('66_807_202', '80_756_660'))],
 'not low handed over as low': [(S, 'Not_low -> -1_500', 'Not_low -> -1_501'), (W, 'Not_low -> -1_500', 'Not_low -> -1_501')],
 'all a week late': [(I, '19 + w', '20 + w'), (H, '19 + k', '20 + k')],
 'onset 25 taken': [(I, '(-1) i.onset 24', '(-1) i.onset 25')],
 'copy always fails': [(I, 'if same rain rains 0 &&', 'if false && same rain rains 0 &&')],
}
def build(changes, run):
    """The file that Vox rejects, or which test fails, or None. `run` also links and runs the tests."""
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t)
        for f in order: shutil.copy(f, t)
        for f in ('run.ml', 'edges.ml'): shutil.copy(here / f, t)
        for f, a, b in changes:
            s = (t / f).read_text(); assert a in s, f'{f}: {a} is not there'; (t / f).write_text(s.replace(a, b))
        for f in order:
            r = subprocess.run([str(native / 'areas/voxc'), '-c', '-O3', f.name], cwd=t, capture_output=True, text=True); text = r.stdout + r.stderr
            if r.returncode: return ('proof' if 'could not be proved' in text else 'ERROR'), f.name, text
        if not run: return None
        for f in ('run', 'edges'):
            r = subprocess.run([str(native / 'areas/voxc'), '-O3', *[f'{o.stem}.cmx' for o in order], f + '.ml', '-o', f], cwd=t, capture_output=True, text=True)
            if r.returncode: return 'ERROR', f, r.stdout + r.stderr
        found = []
        r = subprocess.run([str(t / 'edges')], capture_output=True, text=True)
        if r.returncode: found.append(f"known answers ({sum(l.startswith('wrong') for l in r.stdout.splitlines())})")
        r = subprocess.run([sys.executable, str(here / 'test.py'), '150', str(t / 'run')], capture_output=True, text=True)
        if r.returncode: found.append('second program')
        return ('test', ' and '.join(found), '') if found else None
def main():
    only = sys.argv[2:]; kinds = sys.argv[1:2] or ['code', 'both']; bad = 0
    r = build([], True)
    if r: sys.exit(f'the unchanged files fail: {r}')
    with ThreadPoolExecutor(4) as pool:
        for kind in kinds:
            table = {k: v for k, v in (CODE if kind == 'code' else BOTH).items() if not only or k in only}
            for name, r in zip(table, pool.map(lambda c: build(c, kind == 'both'), table.values())):
                good = r is not None and r[0] != 'ERROR'; bad += not good
                print(f'{kind}: {name}:', 'NOT FOUND' if r is None else f'{r[0]}, {r[1]}' + ('' if good else r[2][:600]), flush=True)
    print('not found or in error:', bad); sys.exit(bad > 0)
main()

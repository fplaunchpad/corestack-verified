"""Large questions, and one more of each list than the rule allows: long_lines.py FOLDER. The answers are those of model.py, or a refusal that is given here."""
import math, os, pathlib, random, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
from fractions import Fraction as F
bad = done = 0; r = random.Random(5); M = None; FOLDER = ''; U = e.E18 - 11; SPOT = e.point(77 * U + 123_456_789, 17 * U + 98_765, U)
K, ROW = math.floor(model.bounds(F(SPOT[1], U), F(SPOT[2], U))[0]), math.floor(240 * (90 - F(SPOT[2], U)) - F(1, 2))        # a place with the largest unit, so with long numbers
def one(name, q, *want):
    global bad, done
    done += 1; want = want or model.pet(q)
    with tempfile.TemporaryDirectory(prefix='places-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(e.text(q) + '\n'); start = time.time()
        p = subprocess.run([str(pathlib.Path(FOLDER).resolve() / 'image_places_pet'), i, o], capture_output=True, timeout=900, env=os.environ | {'OCAMLRUNPARAM': 'l=1024k'}); took = time.time() - start; got = o.read_text().strip() if o.exists() else ''
    good = (p.returncode, p.stdout) == (0, b'done\n') and e.text(want) == got; bad += not good
    print(f'{"" if good else "WRONG "}{name}: {len(q):,} numbers, {took:.1f} s' + ('' if good else f' {p.returncode} {p.stderr[:80]!r} {got[:200]} and not {str(want)[:200]}'), flush=True)
def shots(n, gaps, size=4, step=8, span=8): return [(step * i, r.randint(1, span), [M if gaps and r.random() < .4 else r.randint(0, 32_700) for _ in range(size)]) for i in range(n)]
def main():
    here = (K, ROW, 2, 2); all_ = e.one(0, 8000)
    for days in (0, 1):
        for gaps in (0, 1): one(f'1,000 images in one window, {"with" if gaps else "without"} gaps, days {days}', e.ask(SPOT, here, *shots(1000, gaps), w=all_, days=days, a=e.G, b=7))
    one('1,000 windows of 366 days, 1,000 images with gaps', e.ask(SPOT, here, *shots(1000, 1), w=e.steps(0, 7992, 8, 366), days=1, least=366))
    # Each window has 366 images, so 366,000 values are added.
    one('1,000 windows with 366 images each', e.ask(SPOT, here, *shots(1000, 1, step=1, span=1), w=e.steps(0, 999, 1, 366), days=1))
    one('1,000 images of 60 by 60 numbers', e.ask(SPOT, (K - 20, ROW - 20, 60, 60), *shots(1000, 1, 3600), w=all_)); one('10 images of 400 by 400', e.ask(SPOT, (K - 200, ROW - 300, 400, 400), *shots(10, 1, 160_000), w=all_))
    one('1,001 images', e.ask(SPOT, here, *shots(1001, 1), w=all_), e.SIZE); one('1,001 windows', e.ask(SPOT, here, *shots(9, 1), w=e.steps(0, 1000, 1, 1)), e.SIZE)
    one('a number of 100,000 digits', e.ask(e.point(0, 10 ** 100_000), here), e.POSITION); one('a grid whose column has 100,000 digits', e.ask(e.grid(0, 0, 1, 1, 10 ** 100_000, 0), here), e.POSITION)
if __name__ == '__main__':
    FOLDER = sys.argv[1]; sys.set_int_max_str_digits(0); main(); print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

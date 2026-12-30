"""The largest questions that the rule allows, and one more of some: long_lines.py FOLDER. The answers are those of model.py, or those that are given here where the numbers
were chosen for an answer that is known."""
import pathlib, random, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
bad = done = 0; r = random.Random(5); M = None; FOLDER = ''; G, DAY, E18 = e.G, e.DAY, e.E18
def one(name, q, *want):
    global bad, done
    done += 1; want = want or model.et(q)
    with tempfile.TemporaryDirectory(prefix='places-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(e.text(q) + '\n'); start = time.time()
        p = subprocess.run([str(pathlib.Path(FOLDER).resolve() / 'image_places_month_et'), i, o], capture_output=True, timeout=1800); took = time.time() - start; got = o.read_text().strip() if o.exists() else ''
    good = (p.returncode, p.stdout) == (0, b'done\n') and e.text(want) == got; bad += not good
    print(f'{"" if good else "WRONG "}{name}: {len(q):,} numbers, {took:.1f} s' + ('' if good else f' {p.returncode} {p.stderr[:80]!r} {got[:200]} and not {str(want)[:200]}'), flush=True)
def scene(k): return r.randrange(k * DAY), [r.randint(0, 65_535) for _ in range(8)]
def image(t, n): return t, [[r.choice((M, r.randint(-99, 99), r.randint(-E18, E18))) for _ in range(n)] for _ in range(17)]
def grown(n):
    """A tree of 2 n + 1 nodes: each split has a leaf on one side."""
    return [k for i in range(n) for k in ((r.randint(0, 25), r.randint(-G, G), 2 * i + 1, 2 * i + 2), r.randint(-G, G))] + [7]
def main():
    some = [grown(20) for _ in range(9)]; india = dict(spot=e.INDIA, block=e.NEAR); wide = dict(spot=e.INDIA, block=e.FOURS, degree=1); hours = 3 * e.HOUR
    one('400 scenes, 5,000 weather images', e.ask([scene(625) for _ in range(400)], [image(hours * i, 4) for i in range(5000)], some, w=[1, 1970, 1, 21, 0, 0], **india))
    one('400 scenes of one day, 5,000 weather images of it', e.ask([scene(1) for _ in range(400)], [image(40_000_000 + i, 4) for i in range(5000)], some, **india))
    one('a year of 73 scenes, 2,920 weather images, whole degrees', e.ask([scene(365) for _ in range(73)], [image(hours * i, 64) for i in range(2920)], some, w=[1, 1970, 1, 12, 0, 0], a=G, b=7, **wide))
    n = 400 * 400; last = e.put(n, (399, 7 * G), (398, 7 * G)); one('a block of 400 by 400 cells, 2 images', e.ask([(0, e.S)], [(t, [last] * 17) for t in (0, 1)], spot=e.at('100.25', '59.875'), block=(722, 120, 400, 400), **{k: v for k, v in e.shows(3, 7 * G).items()}), 0, 4, 0, 1, 1)
    one('1,000 trees', e.ask([scene(1) for _ in range(9)], [image(4 * 10 ** 7, 4)], [grown(30) for _ in range(1000)], **india)); one('1,001 trees', e.ask(trees=[[1]] * 1001), e.TREE)
    one('a tree of 99,999 nodes', e.ask([scene(1)], [image(4 * 10 ** 7, 4)], [grown(49_999)], **india)); one('a tree of 100,001 nodes', e.ask(trees=[grown(50_000)]), e.TREE)
    one('1,000 windows', e.ask([scene(1000) for _ in range(400)], [image(DAY * i, 4) for i in range(1000)], some, w=e.steps(0, 1000, 1, 366), **india))
    one('401 scenes', e.ask([(0, e.S)] * 401), e.SIZE); one('5,001 images', e.ask(weather=[e.image(i, {}) for i in range(5001)]), e.SIZE)
    huge = 10 ** 100_000; one('a longitude of 100,000 digits', e.ask(spot=(huge, 0)), e.POSITION); one('a stored number of 100,000 digits', e.ask(weather=[e.image(0, {3: [huge]})]), e.WEATHER); one('a time of 100,000 digits', e.ask([(huge, e.S)]), e.TIME)
if __name__ == '__main__': FOLDER = sys.argv[1]; sys.set_int_max_str_digits(0); main(); print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

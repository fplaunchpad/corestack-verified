"""Large questions, and one more of each list than the rule allows: long_lines.py FOLDER. The answers are those of model.py, or those that are given here where the numbers were
chosen for an answer that is known."""
import math, pathlib, random, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
bad = done = 0; r = random.Random(5); M = None; FOLDER = ''; E15 = e.E15
def one(name, q, *want):
    global bad, done
    done += 1; want = want or model.day(q)
    with tempfile.TemporaryDirectory(prefix='places-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(e.text(q) + '\n'); start = time.time()
        p = subprocess.run([str(pathlib.Path(FOLDER).resolve() / 'image_places_day'), i, o], capture_output=True, timeout=1800); took = time.time() - start; got = o.read_text().strip() if o.exists() else ''
    good = (p.returncode, p.stdout) == (0, b'done\n') and e.text(want) == got; bad += not good
    print(f'{"" if good else "WRONG "}{name}: {len(q):,} numbers, {took:.1f} s' + ('' if good else f' {p.returncode} {p.stderr[:80]!r} {got[:200]} and not {str(want)[:200]}'), flush=True)
def coast(n, x, y, size, seed):
    """A ring of [n] corners around (x, y), at 0.8 to 1 times [size] degrees, with a rough edge as that of a real zone. It goes round once, so it does not cross itself."""
    s = random.Random(seed); rough = [s.random() for _ in range(64)]; out = []
    for i in range(n):
        a = 2 * math.pi * i / n; b = 64 * i / n; k = int(b); far = size * (.8 + .19 * (rough[k] * (k + 1 - b) + rough[(k + 1) % 64] * (b - k)) + .005 * s.random()); out.append((round((x + far * math.cos(a)) * E15), round((y + far * math.sin(a)) * E15)))
    return [[out]]
def main():
    # Zones and a tehsil of the size of the real ones: 77,601 corners is the largest of the 20 zones.
    one8 = [(8, [[1_000]])]; tehsil = coast(5_000, 78, 13, .3, 1); large = coast(77_601, 78, 13, 6, 2); hollow = [large[0] + coast(4_000, 78, 13, .5, 3)[0]]
    one('a zone of 77,601 corners around an area of 5,000', e.ask(area=tehsil, zones=[(8, large)]), 0, 1_000, 0, 8)
    one('the area lies in a hole of the zone', e.ask(area=tehsil, zones=[(8, hollow)]), 0, M, 1, M)
    one('the area lies across the edge of the zone', e.ask(area=coast(5_000, 83.4, 13, .8, 4), zones=[(8, large)]), 0, 1_000, 0, 8)
    one('an area beside the zone, in its rectangle', e.ask(area=coast(5_000, 78 + 5.5, 13 + 5.5, .3, 5), zones=[(8, large)]), 0, M, 1, M)
    twenty = [(z, coast(r.choice((580, 5_000, 20_000, 40_000)), 70 + 2 * z, r.choice((-20, 45)), 6, z)) for z in range(20, 39)]
    one('19 far zones and then the largest', e.ask(area=tehsil, zones=[*twenty, (8, large)]), 0, 1_000, 0, 8)
    one('100 zones with holes around the area', e.ask(area=coast(500, 78, 13, .3, 6), zones=[*((z, [coast(1_000, 78, 13, 6, z)[0][0:1] + coast(1_000, 78, 13, .5, z)[0]]) for z in range(1, 101) if z != 8), (8, coast(1_000, 78, 13, .2, 7))]), 0, 1_000, 0, 8)
    one('1,000,000 corners', e.ask(area=e.AREA, zones=[(3, e.square(20, 20, 30, 30)), (8, [[[(9 * E15, 9 * E15)] * 999_992]])]), 0, 1_000, 0, 8); one('1,000,001 corners', e.ask(area=e.AREA, zones=[(8, [[[(9 * E15, 9 * E15)] * 999_997]])]), e.SIZE)
    # The block with 100 images, of which the last one that counts has a number.
    n = 400 * 40; last = e.put(n, (0, 7 * e.G)); images = [e.image(e.T0 + i, {k: last if i == 99 else [M] * n for k in range(17)}, n) for i in range(100)]
    one('100 images of 400 by 40 cells', e.ask(e.FINE, (720, 359, 400, 40), images, **e.shows(9, 7 * e.G)), 0, 4, 0, 8)
    small = [e.image(e.T0 + 1000 * i, {k: [M if r.random() < .3 else r.randint(-e.E18, e.E18) for _ in range(64)] for k in range(17)}, 64) for i in range(100)]
    big = lambda n: [(r.randint(0, 25), r.randint(-e.E18, e.E18), 2 * i + 1, 2 * i + 2) if 2 * i + 2 < n else r.randint(-e.G, e.G) for i in range(n)]
    one('100 images with gaps, and 1,000 trees of 999 nodes', e.ask(e.INDIA, e.FOURS, small, degree=1, code=1, leave=1, bands=(9, 8, 7, 6, 5, 4, 3, 2), forests=[(8, [big(999) for _ in range(1000)])], a=e.G, b=7))
    # A tree goes down one step at a time: 49,999 splits, and all go to the second node.
    deep = [k for i in range(49_999) for k in ((9, -1, 2 * i + 1, 2 * i + 2), 5)] + [70]; one('a tree of 99,999 nodes, 49,999 steps deep', e.ask(forests=[(8, [deep])]), 0, 70, 0, 8)
    flat = lambda k: big(2 * k + 1); one('a tree of 99,999 nodes', e.ask(forests=[(8, [flat(49_999)])])); one('a tree of 100,001 nodes', e.ask(forests=[(8, [flat(50_000)])]), e.TREE); one('10 texts of 1,999 nodes', e.ask(forests=[(8, [e.forest.text_of([(9, 0, *n[2:]) if isinstance(n, tuple) else 5 for n in big(1_999)]) for _ in range(10)])]), 0, 5, 0, 8)
    one('a longitude of 100,000 digits', e.ask(e.point(10 ** 100_000, 0)), e.POSITION); one('a corner of 100,000 digits', e.ask(area=[[[(0, 10 ** 100_000)]]]), e.OUTLINE); one('a number of 100,000 digits', e.ask(weather=[e.image(e.T0, {3: [10 ** 100_000]})]), e.WEATHER)
if __name__ == '__main__':
    FOLDER = sys.argv[1]; sys.set_int_max_str_digits(0); sys.setrecursionlimit(10 ** 6); main(); print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

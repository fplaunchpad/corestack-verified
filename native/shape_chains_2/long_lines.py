"""Large questions, and the ends of the ranges of the lengths: long_lines.py FOLDER [all]. The answers are worked out from the words where numbers stand behind the
question, and else are those of model.py. A run that takes longer than ten minutes is ended and is wrong. It prints the time and the memory of each. With `all` three more follow, two of them with
10,000,000 regions, which need 4 GB each and a minute."""
import os, pathlib, random, signal, sys, tempfile, threading, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
bad = done = 0; r = random.Random(5); D, M = e.D, None; FOLDER = ''
def one(name, q, *want):
    global bad, done
    done += 1; want = want or model.shape_chains(q)
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(e.text(q) + '\n'); size = i.stat().st_size; n = len(q); q.clear(); start = time.time()
        pid = os.posix_spawn(str(pathlib.Path(FOLDER).resolve() / 'shape_chains_2'), ['shape_chains_2', str(i), str(o)], os.environ, file_actions=[(os.POSIX_SPAWN_OPEN, 1, os.devnull, os.O_WRONLY, 0)])
        stop = threading.Timer(600, os.kill, (pid, signal.SIGKILL)); stop.start(); _, code, used = os.wait4(pid, 0); stop.cancel(); took = time.time() - start; got = o.read_text().rstrip('\n') if o.exists() else ''
    good = code == 0 and got == e.text(want); bad += not good; big = used.ru_maxrss / (2 ** 20 if sys.platform == 'darwin' else 2 ** 10)
    print(f'{"" if good else "WRONG "}{name}: {n:,} numbers, {size / 10 ** 6:.1f} MB, {took:.1f} s, {big:,.0f} MB' + ('' if good else f' {code} {got[:200]} and not {str(want)[:200]}'), flush=True)
def grid(n): return [(i % 180 + 1, e.rect(i % 20, i // 20, i % 20 + 1, i // 20 + 1)) for i in range(n)]
def works(n): return [((r.randint(0, 20 * D), r.randint(0, 10 * D)), f'{r.randint(2015, 2024)}-{r.randint(1, 12)}-{r.randint(1, 28)}', r.choice(('Plantation', 'Household Livelihood', 'SWC - Landscape level impact', 'none'))) for _ in range(n)]
def main(all_):
    for n in (10 ** 6, 10 ** 6 + 1): one(f'{n:,} works without anything', e.ask([], [(M, M, M)] * n), *([0, 0, n, 0, 0, 0, 0, n] if n == 10 ** 6 else [e.SIZE]))
    for first, last in ((2017, 2022), (1950, 2049)):
        for shared in (0, 1): one(f'200 regions, 2,000 works, {first} to {last}, shared {shared}', e.ask(grid(200), works(2000), first, last, 1, shared, 10))
    one('100,000 regions without a part', e.ask([(i + 1, []) for i in range(10 ** 5)], [((0, 0), '2019-1-1', 'Plantation')], 2019, 2019), 0, 10 ** 5, *(v for i in range(10 ** 5) for v in (i + 1, *[0] * 9, 1)), 0, 0, 0, 1, 0, 0)
    one('one region in 2,000 lines', e.ask([(5, e.rect(0, 0, 1, 1))] * 2000, [((D // 2, D // 2), '2019-1-1', 'Plantation')] * 1000, 2019, 2019), 0, 1, 5, 0, 0, 0, 1000, 0, 0, 0, 0, 1000, 0, 0, 0, 0, 0, 1000, 0)
    # Section 5. Pixels of a ten thousandth of a degree, and a body whose sides are sides of pixels, so that it takes just those within.
    s = D // 10 ** 4; at = lambda n, rows, cols, v: [78 * D - cols // 2 * s, 27 * D // 2 + rows // 2 * s, s, s, rows, *(x for r in range(rows) for x in (cols, *(v(r, c) for c in range(cols))))]; body = lambda n: [[[(78 * D + x * n * s, 27 * D // 2 + y * n * s) for x, y in ((-1, -1), (1, -1), (1, 1), (-1, 1))]]]
    end = lambda square, margin: (e.cm2(square), margin, 78 * 10 ** 9, 135 * 10 ** 8, e.KX, e.KY)
    one('two maps of 1,000,000 pixels', e.pond(body(100), at(1, 1000, 1000, lambda r, c: 9 if (r, c) in ((399, 500), (400, 399), (600, 599)) else 8 if (r, c) == (400, 400) else 1), at(1, 1000, 1000, lambda r, c: M), 0), 0, 8, 40_000, 40_000, M, 40_000, 0, *end('0.0004', 0))
    # Six squares of 40 pixels each way, each with a hole of 20, so 6 (1,600 - 400) pixels. The largest value on land is in a corner of the last square, and all others, also in the holes, have more.
    squares = [[[(78 * D + ((2 * k - 5) * 30 + x * h) * s, 27 * D // 2 + y * h * s) for x, y in ((-1, -1), (1, -1), (1, 1), (-1, 1))] for h in (20, 10)] for k in range(6)]
    def height(r, c):
        x, y = (c - 200 + 0.5), (49.5 - r); land = [k for k in range(6) if 10 < max(abs(x - (2 * k - 5) * 30), abs(y)) < 20]; return 9 if not land else 5 if land == [5] and x > 169 and y < -19 else 1
    one('six parts, each with a hole', e.pond(squares, at(1, 100, 400, height), at(1, 100, 400, lambda r, c: M), 0), 0, 5, 7200, 7200, M, 7200, 0, *end('0.000072', 0))
    stairs = [(78 * D - s * 5000 // 2 + s * (i // 2 + i % 2), 27 * D // 2 + s * (i // 2 - 2500)) for i in range(10_000)]; stairs = [[stairs + [(78 * D + s * 2500, 27 * D // 2 + s * 2500), (78 * D - s * 2500, 27 * D // 2 + s * 2500)]]]; m = e.model.centred(stairs)
    one('stairs of 10,000 corners', e.pond(stairs, small=0), 0, M, 0, 0, M, 0, 0, e.cm2(e.F(5000 * 5001 // 2, 10 ** 8), *m[2:]), 0, *m)
    many = [[[(78 * D + (2 * c - 50 + x) * s, 27 * D // 2 + (2 * r - 50 + y) * s) for x, y in ((0, 0), (1, 0), (1, 1), (0, 1))]] for r in range(50) for c in range(50)]; one('2,500 squares, each on a pixel', e.pond(many, at(1, 100, 100, lambda r, c: 5 if r % 2 and not c % 2 else 7), grow=0), 0, 5, 2500, 2500, M, 0, 0, e.cm2('0.000025', *e.model.scales(135 * 10 ** 8 - 50_000)), 0, 78 * 10 ** 9 - 50_000, 135 * 10 ** 8 - 50_000, *e.model.scales(135 * 10 ** 8 - 50_000))
    # Section 6. HERE is the outline of the rule, and a line of 0.001 degree in it is 108,263,475 thousandths of a mm long.
    k = 108_263_475; tail = (78_005 * 10 ** 6, 135 * 10 ** 8, e.KX, e.KY); mm = lambda v: (v + 500) // 1000; step = e.level('13.5', '78.001', '78.002'); lake = e.rect('78.002', '13.5', '78.004', '13.503'); six = 718_647_880
    for n in (10 ** 6, 10 ** 6 + 1): one(f'{n:,} lines without a name and a part', e.river_question([(M, [])] * n), *([0, 1, 1, 0, *tail] if n == 10 ** 6 else [e.SIZE])); one(f'{n:,} polygons without a part', e.river_question([], [(M, [])] * n), *([0, 0, *[0] * n, *tail] if n == 10 ** 6 else [e.SIZE]))
    one('50,000 rivers of two lines each', e.river_question([(f'r {i % 50_000:05}', step) for i in range(100_000)]), 0, 50_000, *(v for i in range(50_000) for v in (i + 1, mm(2 * k))), *tail); one('100,000 lines of one river', e.river_question([('a', step)] * 100_000), 0, 1, 1, mm(100_000 * k), *tail)
    one('a line of 200,001 corners', e.river_question([('a', e.path(*(('78.001', '13.5') if i % 2 else ('78.002', '13.5') for i in range(200_001))))]), 0, 1, 1, mm(200_000 * k), *tail); one('10,000 polygons', e.river_question([], [(M, lake)] * 10_000), 0, 0, *[six] * 10_000, *tail)
    # An outline of 2,000 teeth, each a triangle: its corners stand along the latitude 13.505, and the line below them is in it.
    teeth = [[e.ring((78, '13.495'), ('78.01', '13.495'), *((e.F('78.01') - e.F(i, 200_000), '13.505' if i % 2 else '13.504') for i in range(2001)))]]; m = e.model.centred(teeth); one('an outline of 2,003 corners and 1,000 lines', e.river_question([(f'{i % 7}', step) for i in range(1000)], [(M, lake)], teeth), 0, 7, *(v for i in range(7) for v in (i + 1, mm((143 - (i == 6)) * e.long_('0.001', 0, *m[2:])))), six, *m)
    if all_:
        one('200 regions, 300,000 works in one place', e.ask(grid(200), [((D // 2, D // 2), '2019-1-1', 'Plantation')] * 300_000, 2019, 2019), 0, 180, *(v for i in range(180) for v in (i + 1, 0, 0, 0, 300_000 * (i == 0), 0, 0, 0, 0, 300_000 * (i == 0), int(i > 0))), 0, 0, 0, 0, 300_000, 0)
        for n in (10 ** 7, 10 ** 7 + 1): one(f'{n:,} lines of one region without a part', e.ask([(1, [])] * n, [], 2019, 2019), *([0, 1, 1, *[0] * 9, 1, *[0] * 6] if n == 10 ** 7 else [e.SIZE]))
if __name__ == '__main__': FOLDER = sys.argv[1]; main(len(sys.argv) > 2); print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

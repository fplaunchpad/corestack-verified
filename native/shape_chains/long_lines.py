"""Large questions, and the ends of the ranges of the lengths: long_lines.py FOLDER [all]. The answers are worked out from the words where numbers stand behind the
question, and else are those of model.py. It prints the time and the memory of each. With `all` larger ones follow, which need 3 GB and some minutes."""
import os, pathlib, random, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
bad = done = 0; r = random.Random(5); D, M = e.D, None; FOLDER = ''
def one(name, q, *want):
    global bad, done
    done += 1; want = want or model.shape_chains(q)
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(e.text(q) + '\n'); size = i.stat().st_size; n = len(q); q.clear(); start = time.time()
        pid = os.posix_spawn(str(pathlib.Path(FOLDER).resolve() / 'shape_chains'), ['shape_chains', str(i), str(o)], os.environ, file_actions=[(os.POSIX_SPAWN_OPEN, 1, os.devnull, os.O_WRONLY, 0)])
        _, code, used = os.wait4(pid, 0); took = time.time() - start; got = o.read_text().rstrip('\n') if o.exists() else ''
    good = code == 0 and got == e.text(want); bad += not good; big = used.ru_maxrss / (2 ** 20 if sys.platform == 'darwin' else 2 ** 10)
    print(f'{"" if good else "WRONG "}{name}: {n:,} numbers, {size / 10 ** 6:.1f} MB, {took:.1f} s, {big:,.0f} MB' + ('' if good else f' {code} {got[:200]} and not {str(want)[:200]}'), flush=True)
def round_(x, y, k, wide, rough):
    """A ring of [k] corners round a place, each a little nearer or farther than a circle by chance."""
    import math
    return [(int((x + wide * f * math.cos(2 * math.pi * i / k)) * D), int((y + wide * f * math.sin(2 * math.pi * i / k)) * D)) for i in range(k) for f in [1 + r.uniform(-rough, rough)]]
def many(n, k): return [[[round_(78 + r.random(), 13 + r.random(), k, .01, .02)]] for _ in range(n)]
def main(all_):
    k = e.K1350
    for n in (10 ** 6, 10 ** 6 + 1): one(f'{n:,} watersheds without an outline', e.ask([M] * n), *([0, 0] + [1, M] * n if n == 10 ** 6 else [e.SIZE]))
    one('20,000 rectangles', e.ask([e.cells(1)] * 20_000, source=e.DRAWN, least=0), 0, 20_000, *range(1, 20_001), *[0, k] * 20_000)
    one('30 watersheds of 160 corners', e.ask(many(30, 160), source=e.DRAWN)); one('one of 1,000 corners', e.ask(many(1, 1000), source=e.DRAWN))
    l = [(i % 180 + 1, e.rect(i % 20, i // 20, i % 20 + 1, i // 20 + 1)) for i in range(200)]; p = lambda n: [(r.randint(0, 20 * D), r.randint(0, 10 * D)) for _ in range(n)]
    for pick in (0, 1): one(f'200 watersheds, 1,000 settlements and 1,000 wells, pick {pick}', e.told(l, p(1000), p(1000), pick))
    one('1,000,000 settlements without a position', e.told([], [M] * 10 ** 6), 0, *[3, 0] * 10 ** 6, 0, M, M)
    if all_:
        one('200,000 rectangles', e.ask([e.cells(1)] * 200_000, source=e.DRAWN, least=0), 0, 200_000, *range(1, 200_001), *[0, k] * 200_000)
        one('one of 10,000 corners', e.ask(many(1, 10_000), source=e.DRAWN))
        one('200 watersheds, 100,000 settlements and 1,000,000 wells', e.told(l, [(D // 2, D // 2)] * 10 ** 5, [(D // 2, D // 2)] * 10 ** 6), 0, *[1, 1] * 10 ** 5, 1, 1, *WHERE, *WHERE, *[1, 1] * 10 ** 6)
        for n in (10 ** 7, 10 ** 7 + 1): one(f'{n:,} wells without a position', e.told([], [], [M] * n), *([0, 0, M, M] + [3, 0] * n if n == 10 ** 7 else [e.SIZE]))
WHERE = (500_000_000, 5_000_000_000)  # watershed 1 has the first square and the one nine rows above
if __name__ == '__main__': FOLDER = sys.argv[1]; main(len(sys.argv) > 2); print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

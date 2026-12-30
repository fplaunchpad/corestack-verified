"""Large questions, and the ends of the ranges of the lengths: long_lines.py FOLDER [all]. The answers are worked out from the words where numbers stand behind the
question, and else are those of model.py. It prints the time and the memory of each. With `all` larger ones follow, which need 5 GB and some minutes."""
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
        pid = os.posix_spawn(str(pathlib.Path(FOLDER).resolve() / 'shape_chains_2'), ['shape_chains_2', str(i), str(o)], os.environ, file_actions=[(os.POSIX_SPAWN_OPEN, 1, os.devnull, os.O_WRONLY, 0)])
        _, code, used = os.wait4(pid, 0); took = time.time() - start; got = o.read_text().rstrip('\n') if o.exists() else ''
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
    if all_:
        one('200 regions, 300,000 works in one place', e.ask(grid(200), [((D // 2, D // 2), '2019-1-1', 'Plantation')] * 300_000, 2019, 2019), 0, 180, *(v for i in range(180) for v in (i + 1, 0, 0, 0, 300_000 * (i == 0), 0, 0, 0, 0, 300_000 * (i == 0), int(i > 0))), 0, 0, 0, 0, 300_000, 0)
        for n in (10 ** 7, 10 ** 7 + 1): one(f'{n:,} lines of one region without a part', e.ask([(1, [])] * n, [], 2019, 2019), *([0, 1, 1, *[0] * 9, 1, *[0] * 6] if n == 10 ** 7 else [e.SIZE]))
if __name__ == '__main__': FOLDER = sys.argv[1]; main(len(sys.argv) > 2); print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

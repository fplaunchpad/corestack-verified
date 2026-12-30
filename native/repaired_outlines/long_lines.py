"""Large questions, and the ends of the ranges of the lengths: long_lines.py FOLDER. The answers are worked out from the words and not by model.py, or their number of edges is. A run that takes longer
than ten minutes is ended and is wrong. It prints the time and the memory of each. The range of 100,000,000 parts, rings and corners is not reached: only the proof speaks of it."""
import math, os, pathlib, random, signal, sys, tempfile, threading, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
bad = done = 0; D, M = e.D, None; FOLDER = ''; MILLION = 10 ** 6
def one(name, q, *want, many=None):
    """With [many] only the number of edges is looked at, for one outline."""
    global bad, done
    done += 1
    with tempfile.TemporaryDirectory(prefix='outline-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(e.text(q) + '\n'); size = i.stat().st_size; n = len(q); q.clear(); start = time.time()
        pid = os.posix_spawn(str(pathlib.Path(FOLDER).resolve() / 'repaired_outlines'), ['repaired_outlines', str(i), str(o)], os.environ, file_actions=[(os.POSIX_SPAWN_OPEN, 1, os.devnull, os.O_WRONLY, 0)])
        stop = threading.Timer(600, os.kill, (pid, signal.SIGKILL)); stop.start(); _, code, used = os.wait4(pid, 0); stop.cancel(); took = time.time() - start; got = o.read_text().rstrip('\n') if o.exists() else ''
    good = code == 0 and (got == e.text(want) if many is None else got.split(maxsplit=3)[:3] == ['0', '0', str(many)] and len(got.split()) == 3 + 8 * many); bad += not good; big = used.ru_maxrss / (2 ** 20 if sys.platform == 'darwin' else 2 ** 10)
    print(f'{"" if good else "WRONG "}{name}: {n:,} numbers, {size / 10 ** 6:.1f} MB, {took:.1f} s, {big:,.0f} MB' + ('' if good else f' {code} {got[:200]} and not {many or str(want)[:200]}'), flush=True)
def main(folder):
    global FOLDER
    FOLDER = folder; r = random.Random(3); sq = e.edges(e.SQUARE); ok = [[e.SQUARE]]
    one('1,000,000 outlines, the first and the last a square', e.ask(e.ODD, ok, *[M] * (MILLION - 2), ok), 0, *sq, *e.edges(M) * (MILLION - 2), *sq); one('an outline more', e.ask(e.ODD, *[M] * MILLION, ok), e.SIZE)
    one('100,000 squares, each an outline', e.ask(e.SIDE, *[ok] * 100_000), 0, *sq * 100_000)
    for n in (1_000, 10_000):
        # A ragged ring round the middle: the angle grows from corner to corner, so no two edges cross. Its answer has as many edges as corners.
        p = [(round(D * (78 + d * math.cos(t))), round(D * (13 + d * math.sin(t)))) for i in range(n) for t, d in [(2 * math.pi * i / n, .45 + .05 * r.random())]]
        one(f'a ragged ring of {n:,} corners', e.ask(e.ODD, [[p]]), many=n)
        stairs = [(78 * D + (i // 2 + i % 2) * 10 ** 11, 13 * D + i // 2 * 10 ** 11) for i in range(n - 1)]; stairs.append((78 * D, stairs[-1][1])); one(f'a staircase of {n:,} corners', e.ask(e.SIDE, [[stairs]]), 0, *e.edges(stairs))
        if n == 1_000: teeth = [(78 * D + i * 10 ** 10, 13 * D + i % 2 * D) for i in range(n - 2)] + [(78 * D + (n - 3) * 10 ** 10, 15 * D), (78 * D, 15 * D)]; one(f'a comb of {n:,} corners, all edges at the same latitudes', e.ask(e.ROUND, [[teeth]]), 0, *e.edges(teeth))
    l = [e.box(3 * i, i % 5, 3 * i + 2, i % 5 + 1) for i in range(5_000)]; one('5,000 parts', e.ask(e.SIDE, [[x] for x in l]), 0, *e.edges(*l)); one('5,000 holes', e.ask(e.ROUND, [[e.box(-1, -1, 15_001, 9), *l]]), 0, *e.edges(e.box(-1, -1, 15_001, 9), *(x[::-1] for x in l)))
    k = 40; bars = [[e.box(0, 2 * i, 2 * k, 2 * i + 1)] for i in range(k)] + [[e.box(2 * i, 0, 2 * i + 1, 2 * k)] for i in range(k)]      # a grid of 40 by 40 bars, with 39 by 39 holes
    one('80 bars that cross, a part each', e.ask(e.SIDE, bars), many=4 * (k - 1) ** 2 + 8 * k - 2)      # each hole has 4; on the west and the south there is one, on each other side 4 k - 2
    print(f'{done - bad} of {done} large questions as they should be'); return bad
if __name__ == '__main__': sys.exit(main(sys.argv[1]) > 0)

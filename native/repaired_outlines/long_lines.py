"""Large questions, and the ends of the ranges of the lengths: long_lines.py FOLDER [lists]. With `lists` only those of many parts, rings and corners are asked in which the first is another one. The answers are worked out from the words and not by model.py, or their number of corners is. A run that takes longer
than ten minutes is ended and is wrong. It prints the time and the memory of each. With FIRST=1 it ends at the first fault. The range of 100,000,000 parts, rings and corners is not reached: only the proof speaks of it."""
import math, os, pathlib, random, signal, sys, tempfile, threading, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
bad = done = 0; D, M = e.D, None; FOLDER = ''; MILLION = 10 ** 6
def corners(got):
    """How many corners an answer to one outline has when it has reason 0 and one part, and None else."""
    v = list(map(int, got.split()))
    if v[:3] != [0, 0, 1]: return None
    i = 4; n = 0
    for _ in range(v[3]): n += v[i]; i += 1 + 4 * v[i]
    return n if i == len(v) else None
def one(name, q, *want, many=None):
    """With [many] only the number of corners is looked at, for one outline with one part."""
    global bad, done
    done += 1
    with tempfile.TemporaryDirectory(prefix='outline-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(e.text(q) + '\n'); size = i.stat().st_size; n = len(q); q.clear(); start = time.time()
        pid = os.posix_spawn(str(pathlib.Path(FOLDER).resolve() / 'repaired_outlines'), ['repaired_outlines', str(i), str(o)], os.environ, file_actions=[(os.POSIX_SPAWN_OPEN, 1, os.devnull, os.O_WRONLY, 0)])
        stop = threading.Timer(600, os.kill, (pid, signal.SIGKILL)); stop.start(); _, code, used = os.wait4(pid, 0); stop.cancel(); took = time.time() - start; got = o.read_text().rstrip('\n') if o.exists() else ''
    good = code == 0 and (got == e.text(want) if many is None else corners(got) == many); bad += not good; big = used.ru_maxrss / (2 ** 20 if sys.platform == 'darwin' else 2 ** 10)
    print(f'{"" if good else "WRONG " if code == 0 else "NO ANSWER "}{name}: {n:,} numbers, {size / 10 ** 6:.1f} MB, {took:.1f} s, {big:,.0f} MB' + ('' if good else f' {code} {got[:200]} and not {many or str(want)[:200]}'), flush=True)
    if bad and os.environ.get('FIRST'): sys.exit(1)
def lists():
    """In each the first part, ring or corner is another one than the rest, so an answer from which it is missing is another one."""
    n = 20_002; l = [e.box(3 * i, i % 5, 3 * i + 2, i % 5 + 1) for i in range(n)]; l[0] = e.box(-9, -9, -1, 50); out = e.box(-20, -20, 3 * n, 90); far = 60 * D + 1
    one(f'{n:,} parts', e.ask(e.ROUND, [[x] for x in l]), 0, *e.given(*l)); one(f'{n:,} holes', e.ask(e.SIDE, [[out, *l]]), 0, *e.given(out, *(x[::-1] for x in l)))
    m = 40_001; stairs = [((i // 2 + i % 2) * 10 ** 11, i // 2 * 10 ** 11) for i in range(m)]; stairs.append((0, stairs[-1][1])); one(f'a staircase of {m + 1:,} corners', e.ask(e.SIDE, [[stairs]]), 0, *e.given(stairs))
    one(f'the first of {n:,} corners is beyond the range', e.ask(e.ODD, [[[(0, far)] + [(0, 0)] * (n - 1)]]), e.RANGE); one(f'the only corner of the first of {n:,} rings is beyond the range', e.ask(e.ODD, [[[(0, far)], *[[(0, 0)]] * (n - 1)]]), e.RANGE)
    one('one corner 300,000 times', e.ask(e.ROUND, [[[(5, 5)] * 300_000]]), 0, *e.given()); one('500,002 outlines with side, the last a square', e.ask(e.SIDE, *[M] * 500_001, [[e.SQUARE]]), 0, *e.given(M) * 500_001, *e.given(e.SQUARE))
def main(folder, part=''):
    global FOLDER
    FOLDER = folder; lists()
    if part == 'lists': print(f'{done - bad} of {done} long lists as they should be'); return bad
    r = random.Random(3); sq = e.given(e.SQUARE); ok = [[e.SQUARE]]
    one('1,000,000 outlines, the first and the last a square', e.ask(e.ODD, ok, *[M] * (MILLION - 2), ok), 0, *sq, *e.given(M) * (MILLION - 2), *sq); one('an outline more', e.ask(e.ODD, *[M] * MILLION, ok), e.SIZE)
    one('100,000 squares, each an outline', e.ask(e.SIDE, *[ok] * 100_000), 0, *sq * 100_000)
    for n in (1_000, 10_000):
        # A ragged ring round the middle: the angle grows from corner to corner, so no two edges cross. Its answer has as many corners.
        p = [(round(D * (78 + d * math.cos(t))), round(D * (13 + d * math.sin(t)))) for i in range(n) for t, d in [(2 * math.pi * i / n, .45 + .05 * r.random())]]
        one(f'a ragged ring of {n:,} corners', e.ask(e.ODD, [[p]]), many=n)
        stairs = [(78 * D + (i // 2 + i % 2) * 10 ** 11, 13 * D + i // 2 * 10 ** 11) for i in range(n - 1)]; stairs.append((78 * D, stairs[-1][1])); one(f'a staircase of {n:,} corners', e.ask(e.SIDE, [[stairs]]), 0, *e.given(stairs))
        if n == 1_000: teeth = [(78 * D + i * 10 ** 10, 13 * D + i % 2 * D) for i in range(n - 2)] + [(78 * D + (n - 3) * 10 ** 10, 15 * D), (78 * D, 15 * D)]; one(f'a comb of {n:,} corners, all edges at the same latitudes', e.ask(e.ROUND, [[teeth]]), 0, *e.given(teeth))
    l = [e.box(3 * i, i % 5, 3 * i + 2, i % 5 + 1) for i in range(5_000)]; one('5,000 parts', e.ask(e.SIDE, [[x] for x in l]), 0, *e.given(*l)); one('5,000 holes', e.ask(e.ROUND, [[e.box(-1, -1, 15_001, 9), *l]]), 0, *e.given(e.box(-1, -1, 15_001, 9), *(x[::-1] for x in l)))
    k = 40; bars = [[e.box(0, 2 * i, 2 * k, 2 * i + 1)] for i in range(k)] + [[e.box(2 * i, 0, 2 * i + 1, 2 * k)] for i in range(k)]      # a grid of 40 by 40 bars, with 39 by 39 holes
    one('80 bars that cross, a part each', e.ask(e.SIDE, bars), many=4 * (k - 1) ** 2 + 8 * k - 2)      # each hole has 4; on the west and the south there is one, on each other side 4 k - 2
    print(f'{done - bad} of {done} large questions as they should be'); return bad
if __name__ == '__main__': sys.exit(main(*sys.argv[1:]) > 0)

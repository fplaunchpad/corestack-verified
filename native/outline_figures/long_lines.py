"""Large questions, and the ends of the ranges of the lengths: long_lines.py FOLDER. The answers are worked out from the words and not by model.py. A run that takes longer
than ten minutes is ended and is wrong. It prints the time and the memory of each. The range of 100,000,000 parts, rings and corners is not reached: only the proof speaks of it."""
import os, pathlib, signal, sys, tempfile, threading, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
bad = done = 0; D, M = e.D, None; FOLDER = ''; MILLION = 10 ** 6
def one(name, q, *want):
    global bad, done
    done += 1
    with tempfile.TemporaryDirectory(prefix='outline-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(e.text(q) + '\n'); size = i.stat().st_size; n = len(q); q.clear(); start = time.time()
        pid = os.posix_spawn(str(pathlib.Path(FOLDER).resolve() / 'outline_figures'), ['outline_figures', str(i), str(o)], os.environ, file_actions=[(os.POSIX_SPAWN_OPEN, 1, os.devnull, os.O_WRONLY, 0)])
        stop = threading.Timer(600, os.kill, (pid, signal.SIGKILL)); stop.start(); _, code, used = os.wait4(pid, 0); stop.cancel(); took = time.time() - start; got = o.read_text().rstrip('\n') if o.exists() else ''
    good = code == 0 and got == e.text(want); bad += not good; big = used.ru_maxrss / (2 ** 20 if sys.platform == 'darwin' else 2 ** 10)
    print(f'{"" if good else "WRONG "}{name}: {n:,} numbers, {size / 10 ** 6:.1f} MB, {took:.1f} s, {big:,.0f} MB' + ('' if good else f' {code} {got[:200]} and not {str(want)[:200]}'), flush=True)
def main(folder):
    global FOLDER
    FOLDER = folder; two = e.rect(0, 0, 10, 10); c = 5 * 10 ** 9; p = [e.at(8, 7), M, e.at(2, 1), e.at(5, 9)]; s = [2, 0, M, 4, 6, 0, 1, 0]
    one('1,000,000 places', e.sides([two], p * (MILLION // 4)), 0, *s * (MILLION // 4), c, c); one('a place more', e.sides([two], p * (MILLION // 4) + [M]), e.SIZE)
    one('1,000,000 watersheds, all but the last without a part', e.sides([[]] * (MILLION - 1) + [two], p), 0, *s, c, c); one('a watershed more', e.sides([[]] * MILLION + [two], p), e.SIZE)
    one('100,000 watersheds, a grid', e.sides([[[e.ring((x, y), (x + 1, y), (x + 1, y + 1), (x, y + 1))]] for x in range(-50, 50) for y in range(-50, 50)] * 10, [e.at(1, 0), (0, 0), (0, -1)]), 0, 3, 0, 0, 0, 5, 0, 0, 0)
    n = MILLION // 4; r = [(D * i // n, 0) for i in range(n)] + [(D, D * i // n) for i in range(n)] + [(D - D * i // n, D) for i in range(n)] + [(0, D - D * i // n) for i in range(n)]
    one('a ring of 1,000,000 corners', e.sides([[[r]]], [(D // 2, D // 2), (D // 2 + 1, D // 2 - 1)]), 0, 0, 0, 4, 0, D // 2 // MILLION, D // 2 // MILLION)
    # A square of 0.01 degree and a line there and back between its corners again and again: each edge of it is as long as the lower side.
    side = e.long_('0.01', 0); p = 2 * side + 2 * e.long_(0, '0.01'); k = 500; line = [e.SQUARE[0], e.SQUARE[1]] * k; total = p + 2 * k * side; a = 11_977_709_245
    one('1,000 edges more along one side', e.compact([[e.SQUARE], [line]]), 0, e.round_(total, a), 0, e.near(e.F(total, 1000)), a, 78_005 * MILLION, 135 * 10 ** 8, e.KX, e.KY)
    k = 200_000; line = [e.SQUARE[0], e.SQUARE[1]] * k; total = p + 2 * k * side
    one('400,000 edges, the area stored', e.compact([[e.SQUARE], [line]], a, e.STORED), 0, e.round_(total, a), 0, e.near(e.F(total, 1000)), a, 78_005 * MILLION, 135 * 10 ** 8, e.KX, e.KY)
    print(f'{done - bad} of {done} large questions as they should be'); return bad
if __name__ == '__main__': sys.exit(main(sys.argv[1]) > 0)

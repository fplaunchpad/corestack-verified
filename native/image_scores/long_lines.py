"""The longest lines that the rule allows, their neighbours that it refuses, and how large a stack they need: long_lines.py PROGRAM
The answers are those of model.py, or worked out from the words where it says so. Each run has a stack of the size that is named, in thousands of words of 8 bytes."""
import os, pathlib, random, resource, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0; M = e.M; r = random.Random(5); G, C = 10 ** 9, 10 ** 7
def run(name, questions, wanted, stack=64):
    global bad, done
    done += 1; text = b''.join((q if isinstance(q, bytes) else e.text(q).encode()) + b'\n' for q in questions); want = b''.join(e.text(w).encode() + b'\n' for w in wanted)
    with tempfile.TemporaryDirectory(prefix='scores-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_bytes(text); start = time.time()
        p = subprocess.run([RUN, i, o], capture_output=True, timeout=900, env=os.environ | {'OCAMLRUNPARAM': f'l={stack}k'}); took = time.time() - start; got = o.read_bytes() if o.exists() else None
    good = (p.returncode, p.stdout, got) == (0, b'done\n', want); bad += not good
    print(f'{"" if good else "WRONG "}{name}: {len(text):,} bytes, {took:.1f} s with a stack of {stack}k words' + ('' if good else f' {p.returncode} {p.stderr[:80]!r} {(got or b"")[:200]!r} and not {want[:200]!r}'), flush=True)
def one(name, q, *want, **more): run(name, [q], [want or model.values(q)], **more)
def value(): return M if r.random() < .05 else r.randint(0, 9_000)
def pixels(p, n): return [(r.randint(1, G), [(value(), value(), value(), r.choice((0, 3, 8, 1, 4, 1024, M))) for _ in range(n)]) for _ in range(p)]
def years(n, k): return [(i * (n * 8 // k), i * (n * 8 // k) + min(366, n * 8 // k)) for i in range(k)]
def greens():
    """5,000 images, 1,000 pixels, 200 windows, 1,000,000 shots, and one more of each."""
    for name, p, n, k in (('1,000 pixels of 1,000 images', 1000, 1000, 9), ('200 pixels of 5,000 images', 200, 5000, 20), ('200 windows', 20, 5000, 200)):
        for clouds, figure in ((0, 1), (1, 0)): one(f'{name}, clouds {clouds}, figure {figure}', e.green(years(n, k), [8 * i for i in range(n)], pixels(p, n), clouds=clouds, figure=figure, third=1, gone=1, half=1, a=G, b=7))
    s = (1, 2, 3, 0); case = lambda p, n: e.green([(8, 16), (0, 8)], [8 * i for i in range(n)], [(1, [s] * n)] * p, flat=1, least=1)
    for p, n in ((1000, 1001), (999, 1002), (201, 5000)): one(f'{p} pixels of {n} images', case(p, n), e.SIZE)
    for p, n in ((1, 5001), (1001, 1), (1001, 0)): one(f'{p} pixels of {n} images', case(p, n), e.SIZE)
    for p, n in ((1, 5000), (1000, 1)): one(f'{p} pixels of {n} images', case(p, n), 0, 0, 0, p, 0)
    one('1,000 pixels without an image', case(1000, 0), 0, M, 1, 0, 0)
def rains():
    """84,005 days, 1,000 cells, 200 past windows of 366 days, and one more of each. No rain has a number of its own that another way to add would hide."""
    def days(n, c, top=C): return [(d, [r.randint(0, top) for _ in range(c)]) for d in range(n)]
    for less in (0, 1): one(f'84,005 days, 200 windows, n - {less}', e.rain((83_639, 84_005), [(i * 418, i * 418 + 366) for i in range(200)], days(84_005, 1), least=200, less=less, a=G, b=10 ** 6, cells=(G,)))
    one('1,000 cells', e.rain((1000, 1366), [(i * 100, i * 100 + 100) for i in range(9)], days(1366, 1000), least=9, a=1000, cells=[r.randint(1, G) for _ in range(1000)]))
    one('84,005 days, one unknown', e.rain((84_000, 84_005), [(0, 366), (400, 766)], [(d, [M if d == 365 else 1]) for d in range(84_005)], least=2), 0, M, 2, 1, 1)
    last = lambda n: e.rain((0, 1), [(1, 2), (2, 3)], [(d, [d]) for d in range(n)], least=2)
    one('84,005 days', last(84_005), 0, -300, 0, 2, 2); one('84,006 days', last(84_006), e.SIZE); one('1,000 cells without a day', e.rain((0, 1), [(1, 2)], [], cells=[1] * 1000), 0, M, 1, 0, 0); one('1,001 cells', e.rain((0, 1), [(1, 2)], [], cells=[1] * 1001), e.SIZE)
def cells():
    """The mean of the scores of the cells: 1,000 cells, 200 past windows, 84,005 days, and one cell more."""
    def days(n, c): return [(d, [r.randint(0, C) for _ in range(c)]) for d in range(n)]
    one('the mean of 1,000 cells, 1,366 days', e.rain((1000, 1366), [(i * 100, i * 100 + 100) for i in range(9)], days(1366, 1000), least=9, a=1000, cells=[r.randint(1, G) for _ in range(1000)], cell=(1, 10 ** 12)))
    one('the mean of 1,000 cells, 200 windows', e.rain((200, 201), [(i, i + 1) for i in range(200)], days(201, 1000), least=200, less=1, a=G, b=10 ** 6, cells=[G] * 1000, cell=(0, 10 ** 12)))
    one('the mean of one cell, 84,005 days', e.rain((83_639, 84_005), [(i * 418, i * 418 + 366) for i in range(200)], days(84_005, 1), least=200, a=1000, cells=(G,), cell=(0, 10 ** 12)))
    many = lambda n: e.fields([3] * n, *[(1, 1)] * n, least=2, flat_=1, weights=[1] * n)
    one('1,000 level cells', many(1000), 0, 0, 0, 1000, 1000); one('the mean of 1,001 cells', many(1001), e.SIZE); one('1,000 cells without a day, the mean', e.rain((0, 1), [(1, 2)], [], cells=[1] * 1000, cell=(1, 1)), 0, M, 1, 0, 0)
def stacks():
    """1,000,000 numbers and more in a line, on a small stack. The answers are worked out by hand."""
    n = 1_000_000
    for size in (1, 64): one('a refused line of 1,000,000 cells', b'1 2 0 0 1 1 0 1 1 1 2 %d' % n + b' 5' * n + b' 0', e.SIZE, stack=size); one('no question with 1,000,000 words', b'1 2 0 0 1 1 0 1 1 1 2 %d' % n + b' 5' * (n - 1) + b' 0', 2, stack=size)
    one('10,000,000 words', b'5 ' * (10 * n), 2)
def speed():
    """Questions of the size of real ones: 100 pixels, nine years of 46 images, and 20 years of days in 25 cells."""
    q = [e.green([(365 * y + 160, 365 * y + 280) for y in range(9)], [8 * i for i in range(9 * 46)], pixels(100, 9 * 46), a=100) for _ in range(10)]; run('10 questions about 100 pixels in 9 years', q, [model.values(l) for l in q])
    q = [e.rain((365 * 20, 365 * 20 + 122), [(365 * y, 365 * y + 122) for y in range(20)], [(d, [r.randint(0, 200_000) for _ in range(25)]) for d in range(21 * 365)], cells=[r.randint(1, G) for _ in range(25)], cell=c) for c in (None, (0, 10 ** 12)) for _ in range(10)]
    run('10 questions about 25 cells in 21 years', q[:10], [model.values(l) for l in q[:10]]); run('10 about the mean of their scores', q[10:], [model.values(l) for l in q[10:]])
PARTS = dict(greens=greens, rains=rains, cells=cells, stacks=stacks, speed=speed)
if __name__ == '__main__':
    for p in sys.argv[2:] or PARTS: PARTS[p]()
    print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

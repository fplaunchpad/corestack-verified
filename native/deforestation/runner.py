"""A test, not a proof: runs the linked runner on small files. The right answers stand here as text."""
import pathlib, struct, subprocess, sys, tempfile
out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parent.parent/'build'/'deforestation')
bad = files = 0

def run(name, pixels, text, numbers, years=(2005, 2010, 2015), gap=0, ahead=1, n=None, change=lambda b: b):
    """[text] and [numbers] have to be what is written, or [text] is None for a file that is not read."""
    global bad, files
    files += 1
    data = struct.pack('<6q', len(pixels) if n is None else n, *years, gap, ahead)
    data = change(data + b''.join(struct.pack(f'<{len(pixels)}i', *(p[k] for p in pixels)) for k in range(8)))
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t); (t/'in').write_bytes(data)
        r = subprocess.run([out/'run', t/'in', t/'out'], capture_output=True, text=True, timeout=60)
        got = (t/'out').read_bytes() if (t/'out').exists() else None
    want = None if text is None else struct.pack(f'<{len(numbers)}q', *numbers)
    if (r.returncode, r.stdout, got) != ((2, '', None) if text is None else (0, text, want)) or (text is None and 'file' not in r.stderr):
        bad += 1; print('WRONG  runner:', name, r.returncode, r.stdout[:2000], r.stderr[:300], got and got[:200])

def early(d, g=1): return [1, g, 1, 0, 0, d, 0, 0]   # lost in the first period
def lost(d, g=1): return [1, g, 1, 1, 0, d, d, 0]    # lost in the second
def kept(d, g=1): return [1, g, 1, 1, 1, d, d, d]

# Classes 5 and 9 have rates. Class 6 is nearest to 5, the next higher is 9; class 7 is as near to 5 as to 9.
m = [early(25)] + [early(130)] * 2 + [early(110)] * 3 + [kept(110)] * 7 + [kept(86)] * 4 + [early(86), [1, 1, 0, 0, 1, 0, 0, 105], [1, 2, 0, 1, 1, 0, 120, 100]]
def lists(s): return f'{s}.table 2 1 2 2\n{s}.table 5 1 3 10\n{s}.table 9 1 1 5\n{s}.table 30 1 1 1\n'
TEST = 'test.T 0\n' + lists('test') + 'test.region 4 2 1\ntest.region 5 1 7\ntest.region 9 1 4\n'
APP = 'application.T 437500000\n' + lists('application') + 'application.region 5 1 7\napplication.region 6 1 1\napplication.region 7 2 1\napplication.region 9 1 4\n'
ZERO = 'test.density 4 2 5 3 10 0\ntest.density 5 1 5 3 10 0\ntest.density 9 1 9 1 5 0\ntest.rest 0\n'
run('gap 0', m, 'status 0\nN 137\ntest.status 3\n' + TEST + 'application.status 3\n' + APP, [])
a, b = 38_602_941, 25_735_294
run('gap 1', m, 'status 0\nN 137\ntest.status 0\n' + TEST + ZERO + 'application.status 0\n' + APP
    + f'application.density 5 1 5 3 10 {a}\napplication.density 6 1 5 3 10 {a}\napplication.density 7 2 9 1 5 {b}\napplication.density 9 1 9 1 5 {b}\napplication.rest 2\n',
    [0] * 20 + [0] * 6 + [a] * 7 + [b] * 4 + [0, a, b], gap=1)
a, b = 39_772_727, 26_515_151
TWO = ('status 0\nN 137\ntest.status 0\n' + TEST + ZERO + 'application.status 0\n' + APP
    + f'application.density 5 1 5 3 10 {a}\napplication.density 6 1 9 1 5 {b}\napplication.density 7 2 9 1 5 {b}\napplication.density 9 1 9 1 5 {b}\napplication.rest 5\n')
NUMBERS = [0] * 20 + [0] * 6 + [a] * 7 + [b] * 4 + [0, b, b]
run('gap 2', m, TWO, NUMBERS, gap=2)

# ahead = 3, rests that are not 0, a pixel that is not known in the third year, one outside, and the places
# at the ends of the blocks of 65,536 numbers in which the runner reads and writes.
small = [early(25)] + [kept(25)] * 7 + [lost(25), [1, 1, 1, 1, -1, 25, 25, 9], [0, 5, 5, 5, 5, 5, 5, 5]]
SMALL = ('status 0\nN 37\ntest.status 0\ntest.T 625000000\ntest.table 30 1 1 10\ntest.region 30 1 9\ntest.density 30 1 30 1 10 69444444\ntest.rest 4\n'
    'application.status 0\napplication.T 375000000\napplication.table 30 1 2 9\napplication.region 30 1 7\napplication.density 30 1 30 2 9 53571428\napplication.rest 4\n')
c, d = 69_444_444, 53_571_428
run('ahead 3', small, SMALL, [0] + [c] * 9 + [-1] + [0] + [d] * 7 + [0, -1, -1], ahead=3)
def spread(l, other, places=(0, 7, 65_534, 65_535, 65_536, 65_537, 131_071, 131_072, 131_073, 131_074)):
    v = [other] * 131_075
    for p, x in zip(places, l): v[p] = x
    return v
run('blocks', spread(small[:10], [0] * 8), SMALL, spread([0] + [c] * 9, -1) + spread([0] + [d] * 7 + [0, -1], -1), ahead=3)

# one stage with status 0 and one without
one = 'status 0\nN 37\ntest.status 0\ntest.T 0\ntest.table 30 1 1 1\ntest.rest 0\napplication.status 4\napplication.T 62500000\napplication.table 30 1 1 1\n'
run('only the test', [early(25)], one, [0])
# numbers that need all 64 bits, and some that are no number of 63 bits
five = one.replace('62500000', '125000000')
run('late years', [early(25)], five, [0], years=(2**63 - 6, 2**63 - 2, 2**63 - 1))
run('early years', [early(25)], five, [0], years=(-2**63, -2**63 + 1, -2**63 + 5))
run('years turned', [early(25)], 'status 1\n', [], years=(2**63 - 2, 2**63 - 1, -2**63))
for name, v in ('gap', 2**62), ('gap', 2**63 - 1), ('gap', 2**32), ('gap', 3), ('gap', -1), ('ahead', 2**63 - 1), ('ahead', -2**63), ('ahead', 2**32 + 1), ('ahead', 0), ('ahead', 101):
    run(f'{name} {v}', [early(25)], 'status 1\n', [], **{name: v})
run('no loss', [kept(25)], 'status 2\n', [])
run('no pixel', [], 'status 1\n', []); run('less than no pixel', [], 'status 1\n', [], n=-1)
# too long and too short
for k in 1, 4, 32, 1000: run(f'{k} bytes more', m, None, None, change=lambda b: b + bytes(k))
for k in 1, 4, 32, 640, 641, 688: run(f'{k} bytes fewer', m, None, None, change=lambda b: b[:-k])
for k in 2**57, 2**59, 2**62, 2**63 - 1: run(f'{k} pixels', m, None, None, n=k)

if bad: sys.exit(1)
print(f'runner: what it writes for {files} files is right')

"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault. It takes up to about 3 GB of memory and 2 GB of the disk."""
import array, os, pathlib, random, resource, signal, struct, subprocess, sys, tempfile, time
from decimal import Decimal
from fractions import Fraction as Q
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import agrees, degrees, made, model, one_way, pixels
from examples import E, first_pixel
RUN = str(pathlib.Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else ''; bad = done = 0; M = -10 ** 18
def same(name, got, want):
    global bad, done
    done += 1
    if got != want:
        bad += 1; print('WRONG', name, repr(got)[:300], 'and not', repr(want)[:300], flush=True)
        if os.environ.get('FIRST'): sys.exit(1)
def run(*call, env={}, **more):
    """Exit code, standard output, and whether something is said. A run that does not end within two minutes has the code -99."""
    try: r = subprocess.run([RUN, *map(str, call)], timeout=120, **({'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more), env=os.environ | env); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False
def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
OK, LOST = (0, b'done\n', False), (3, b'', True)
words = lambda l: struct.pack(f'<{len(l)}q', *l); at = lambda name: next(l for n, l, _ in E if n == name)
line, right = words(at('3 1 missing')), b'0\n2\n500000\n63000\n6200000\n63000\n'
raster, shown = words(at('2 5')), b'0\n' + struct.pack('<BBI', 8, 2, 2 ** 32 - 1) * 3 + struct.pack('<BBI', 0, 1, 0) * 6

def main(t):
    i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    def ask(l): i.write_bytes(words(l)); r = run(i, o); return r, o.read_bytes()
    # {1 The model has the answers of the examples}
    for name, l, want in E:
        m = model(l); want = [want] if isinstance(want, str) else want
        if isinstance(m, str): got = ' '.join(m.split('\n')[:-1]); same(f'model, {name}', got in want, True)
        elif first_pixel(name): same(f'model, {name}', {'%d:%d:%d' % p for p in m[0]}, set(want))
        else: same(f'model, {name}', len(want) == 1 and all(tuple(map(int, w.split(':'))) in p for w, p in zip(want[0].split(' '), m)) and len(want[0].split(' ')) == len(m), True)
    # {1 Exact bytes}
    gives('an empty file', b'', b'1\n'); gives('a line', line, right); gives('a map', raster, shown); gives('text for a person', b'1 0 50000000 2 1 2\n', b'1\n')
    for k in range(1, 8): gives(f'{k} bytes', b'\1' * k, b'1\n'); gives(f'{k} bytes more', line + b'\0' * k, b'2\n'); gives(f'{k} bytes more behind a map', raster + b'\0' * k, b'2\n'); gives(f'{k} bytes less', line[:-k], b'2\n'); gives(f'{k} bytes less of a map', raster[:-k], b'2\n')
    # Each byte at each place of a value and of a weight, against the same number read by Python.
    for j in range(8):
        for v in range(256):
            for place in (4, 5): b = bytearray(words([1, 0, 0, 1, 7, 7])); b[8 * place + j] = v; i.write_bytes(b); same(f'byte {v} at {j} of number {place}', (run(i, o), agrees(model(list(struct.unpack('<6q', b))), o.read_bytes())), (OK, True))
    # {1 Files}
    for n, text, want in (('text', line, right), ('map', raster, shown)):
        go = run
        i.write_bytes(text); o.write_bytes(b'x' * 100_000); same(f'{n}, a longer file from before', (go(i, o), o.read_bytes()), (OK, want)); same(f'{n}, IN is as it was', i.read_bytes(), text)
        same(f'{n}, one file for both', (go(i, i), i.read_bytes()), (OK, want)); same(f'{n}, a pipe to read', (go('/dev/stdin', o, input=text), o.read_bytes()), (OK, want))
        i.write_bytes(text); r = subprocess.run(f'"{RUN}" "{i}" /dev/stdout | cat', shell=True, capture_output=True); same(f'{n}, a pipe to write', r.stdout, want + b'done\n')
        for size in (0, 5, len(want) - 1): same(f'{n}, room for {size} bytes', go(i, o, preexec_fn=lambda: small(size)), LOST)
        same(f'{n}, room for all', (go(i, o, preexec_fn=lambda: small(len(want))), o.read_bytes()), (OK, want))
        r = subprocess.run([RUN, 'in', '-'], cwd=t, capture_output=True); same(f'{n}, relative names, OUT named -', (r.returncode, r.stdout, (t / '-').read_bytes()), (0, b'done\n', want))
        (t / '-').write_bytes(text); r = subprocess.run([RUN, '-', 'out'], cwd=t, capture_output=True, input=b''); same(f'{n}, IN named - is a file', (r.returncode, o.read_bytes()), (0, want)); (t / '-').unlink()
        for p in ('link', 'real', 'second', 'new'): (t / p).unlink(missing_ok=True)
        (t / 'real').write_bytes(b'old'); os.symlink(t / 'real', t / 'link'); os.link(t / 'real', t / 'second'); (t / 'real').chmod(0o640); go(i, t / 'link'); same(f'{n}, OUT is a link', ((t / 'link').is_symlink(), (t / 'real').read_bytes(), (t / 'second').read_bytes(), (t / 'real').stat().st_mode & 0o777), (True, want, want, 0o640))
        for mask in (0o022, 0o077, 0): (t / 'new').unlink(missing_ok=True); go(i, t / 'new', preexec_fn=lambda: os.umask(mask)); same(f'{n}, a new OUT, umask {mask:o}', (t / 'new').stat().st_mode & 0o777, 0o666 & ~mask)
        names = {p.name for p in t.iterdir()}; go(i, o); same(f'{n}, no other file is made', {p.name for p in t.iterdir()} - names, set())
        for call in ((), (i,), (i, o, 'more')): o.unlink(missing_ok=True); same(f'{n}, {len(call)} words', (go(*call)[::2], o.exists()), ((1, True), False))
        o.write_bytes(b'old'); same(f'{n}, no such file', (go(t / 'none', o), o.read_bytes()), (LOST, b'old')); same(f'{n}, a folder to read', (go(t, o), o.read_bytes()), (LOST, b'old')); same(f'{n}, a folder to write', go(i, t), LOST); same(f'{n}, no folder to write in', go(i, t / 'none' / 'out'), LOST)
        o.write_bytes(b''); same(f'{n}, an empty OUT stays when IN is not there', (go(t / 'none', o), o.exists() and o.read_bytes()), (LOST, b'')); o.unlink(); go(t / 'none', o); same(f'{n}, no OUT is made when IN is not there', o.exists(), False)
        # A pipe that nobody reads, with the signal for it as a shell leaves it: as OUT, as standard output, and as standard error.
        def gone(*l, which): r, w = os.pipe(); os.close(r); got = subprocess.run([RUN, *l], restore_signals=True, preexec_fn=lambda: (signal.signal(signal.SIGPIPE, signal.SIG_DFL), os.dup2(w, which)), pass_fds=(w,), stdout=None if which == 1 else subprocess.PIPE, stderr=None if which == 2 else subprocess.PIPE); os.close(w); return got.returncode
        o.write_bytes(b''); same(f'{n}, standard output is a pipe that is closed', (gone(i, o, which=1), o.read_bytes()), (3, want)); same(f'{n}, OUT is a pipe that is closed', gone(i, '/dev/stdout', which=1), 3)
        same(f'{n}, standard error is a pipe that is closed', (gone(t / 'none', o, which=2), gone(i, which=2)), (3, 1))
        # Standard error closed, full or not read, and standard output closed or full. The codes are the same.
        r, unread = os.pipe(); os.close(r); full = open(t / 'said', 'wb')
        for name, how in (('closed', dict(preexec_fn=lambda: os.close(2))), ('full', dict(stderr=full, preexec_fn=lambda: small(0))), ('not read', dict(stderr=unread, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False))):
            for what, call, code in (('no such file', (t / 'none', o), 3), ('a folder to write', (i, t), 3), ('four words', (i, o, i, o), 1)): same(f'{n}, standard error {name}, {what}', go(*call, **how)[:2], (code, b'') if how.get('stderr') is None else (code, b''))
        os.close(unread); full.close(); same(f'{n}, standard output closed', go(i, o, preexec_fn=lambda: os.close(1))[0], 3)
        with open(t / 'said', 'wb') as f: same(f'{n}, no room for done', go(i, o, stdout=f, preexec_fn=lambda: (f.seek(10 ** 6), small(10 ** 6)))[::2], (3, True))
    # {1 Numbers that wrap round}  Each number of a question of each kind with a power of two added or taken away.
    for name in ('3 1 missing', '3 classes 9 weights', '4 1', '5 map 0', '6 5', '7 5 drains 1', '2 6 above'):
        base = at(name)
        for j in range(len(base)):
            for v in {(base[j] + s * 2 ** k + 2 ** 63) % 2 ** 64 - 2 ** 63 for k in (8, 16, 31, 32, 61, 62, 63) for s in (1, -1)}: q = base[:j] + [v] + base[j + 1:]; r, got = ask(q); same(f'{name}, number {j} is {v}', (r, agrees(model(q), got)), (OK, True))
    # {1 Made-up questions against model.py}
    r = random.Random(7); kinds = {}; refused = set()
    for k in range(6000):
        q = made(r); w = model(q); g, got = ask(q); same(f'made up {k}: {q[:30]}', (g, agrees(w, got)), (OK, True)); fine = not isinstance(w, str) or w.startswith('0\n'); kinds[q[0]] = kinds.get(q[0], 0) + fine
        if not fine: refused.add(w.split()[0])
    same('each question is answered', all(kinds.get(k, 0) > 50 for k in range(1, 8)), True); same('refusals that were met', refused >= {'1', '2', '10', '11', '12', '20', '21', '22', '23', '24', '31', '32', '33'}, True)
    # {1 Directions near half steps}  In a map of two columns the pixels of every second row have X = dx / east and Y = dy / south alone. For half steps
    # all round, the whole numbers that come closest, and others beside them.
    near = []; r = random.Random(5)
    for k in range(3000):
        h = (Decimal(r.choice([0, 1, 2, 44_999, r.randrange(45_000)])) + Decimal('0.5')) / 1000; tangent = tan(h)
        d = r.randrange(1, 1_000_001) if k % 2 else r.randrange(900_000, 1_100_001)
        if k % 5 == 0: best = Q(tangent).limit_denominator(1_100_000); x, y = best.numerator, best.denominator
        else: y = d; x = int(tangent * d) + r.choice([0, 1])
        if not x: continue
        s, z = r.choice([1, -1]), r.choice([1, -1]); x, y = x * s, y * z; near.append((y, x) if r.random() < .5 else (x, y))
    near += [(s * x, z * y) for x, y in ((1, 114_591), (1, 114_592), (2, 229_183), (3, 343_775), (4, 458_366), (5, 572_958), (7, 802_141), (9, 1_031_324)) for s in (1, -1) for z in (1, -1)]
    def rows(pairs):
        """Two rows of two pixels for each pair, with a row of missing heights behind them."""
        h = []
        for x, y in pairs: own = max(0, x, -y); lift = -100_000; h += [own + lift, own - x + lift, own + y + lift, M, M, M]
        n = 3 * len(pairs); return [7, n, 2, n, n, n, 2, *[1000] * 2 * n, *h]
    # A few sit on heights from 0, so the numbers can be up to 1,100,000 apart.
    near = [(x, y) for x, y in near if max(0, x, -y) + max(0, y, -x) <= 1_100_000 and max(0, x, -y) + max(y, 0) <= 1_100_000 and max(0, x, -y) - min(x, 0) <= 1_100_000]
    q = rows(near); g, got = ask(q); found = pixels(got)[::6]; wants = [one_way(x, y) for x, y in near]
    same('near half steps, exit code and size', (g, len(got), len(found)), (OK, 2 + 36 * len(near), len(near))); same('near half steps', [(p, f, w) for p, f, w in zip(near, found, wants) if f not in w][:3], [])
    same('near half steps, how many can be unsure, and are not', (sum(len(w) == 2 for w in wants) > 20, len(near) > 2000), (True, True)); print(f'{len(near)} directions near half steps, {sum(len(w) == 2 for w in wants)} closer than a billionth of a degree, {sum(f[1] == 0 for f in found)} not sure')
    # The same directions one by one, in small maps, for which the program makes no tables.
    for x, y in near[:200] + near[-32:]: g, got = ask(rows([(x, y)])); same(f'near a half step, alone {x} {y}', (g, pixels(got)[0] in one_way(x, y)), (OK, True))
    # Closer than 10^-18 of a degree, with a size e and s for each: found by looking through the best fractions for the tangents of half steps. Here the
    # program is not sure, and has to give the number below. In all quarters, and turned.
    for step, dx, dy, e, s in CLOSEST:
        for a in (1, -1):
            for b in (1, -1):
                for x, y, e_, s_ in ((a * dx, b * dy, e, s), (a * dy, b * dx, s, e)):
                    q = rows([(x, y)]); q[7:13] = [e_] * 3 + [s_] * 3; g, got = ask(q); w = one_way(x * s_, y * e_); same(f'closest to a half step {x} {y} {e_} {s_}', (g, len(w), pixels(got)[0]), (OK, 2, w[1]))
    # A map in which every pixel has its own direction, and rows with sizes of their own.
    H, W = 150, 170; h = [M if r.random() < .02 else r.randrange(1, 3000) for _ in range(H * W)]; q = [7, H, W, H, H, H, W, *[r.randrange(1000, 60_000) for _ in range(2 * H)], *h]; g, got = ask(q); same('a map of 25,500 pixels', (g, agrees(model(q), got)), (OK, True))
    # {1 Large inputs and small stacks}
    n = 10 ** 6; r = random.Random(1); v = [r.choice([M, 0, r.randrange(-10 ** 9, 10 ** 9)]) for _ in range(n)]; w = [r.randrange(1, 10 ** 12) for _ in range(n)]
    q = [1, 1, 37 * 10 ** 6, n, *v, *w]; gives('1,000,000 values', words(q), model(q).encode()); q = [2, 0, 2, 1, n, *[r.randrange(-3, 17) for _ in range(n)], *w]; gives('1,000,000 codes', words(q), model(q).encode())
    q = [4, 0, 300_000, 0, 0, 300_000, *v[:600_000]]; gives('two long maps', words(q), model(q).encode()); gives('two long maps on a small stack', words(q), model(q).encode(), env={'OCAMLRUNPARAM': 'l=256k'})
    q = [4, n, 0, 0, 0, 0, *range(n)]; gives('values in growing order', words(q), model(q).encode()); q = [4, n, 0, 0, 0, 0, *range(n, 0, -1)]; gives('values in falling order', words(q), model(q).encode()); q = [4, n, 0, 0, 0, 0, *[5] * n]; gives('equal values', words(q), model(q).encode())
    q = [2, 0, 1, 1, n, *range(n), *[1] * n]; gives('1,000,000 codes that differ', words(q), b'0\n-\n')
    many = ', '.join(['Cropland', 'Forest'] * 526)[:9_990] + ',x'; q = [6, 0, 4, len(many), *map(ord, 'land' + many)]; gives('a text of almost 10,000 letters', words(q), model(q).encode()); gives('9,999 commas', words([6, 0, 4, 9_999, *map(ord, 'land'), *[44] * 9_999]), b'32\n'); long = '0,' * 5000; gives('5,000 names', words([6, 0, 5, 10_000, *map(ord, 'water' + long)]), b'0\n1 0\n2 0\n3 0\n4 0\n5 0\n6 0\n7 1\n')
    # 28,000,000 numbers are 224 MB.
    n = 28_000_000; gives('a file above 200,000,000 bytes', words([5, 0, *[0] * 21, n // 2]) + array.array('q', [7_000]).tobytes() * (n // 2) + array.array('q', [3]).tobytes() * (n // 2), b'0\n' + b'-\n-\n' * 14 + b'-\n' * 7 + b'7\n')
    n = 5000; t0 = time.time(); gives('a level map of 25,000,000 pixels', words([7, n, n, n, n, n, n, *[30_000] * 2 * n]) + bytes(8 * n * n), b'0\n' + struct.pack('<BBI', 8, 2, 2 ** 32 - 1) * (n * n)); i.unlink(); o.unlink()
    # A map of 3,780,000 pixels with all kinds of them everywhere: a tile of 60 by 70 pixels, 30 times in each direction. The answer comes from a map of 3
    # by 3 tiles: the first and the last tile of it, and the middle one for all others.
    H, W, k = 60, 70, 30; tile = [[M if r.random() < .02 else r.randrange(1, 3000) if r.random() < .9 else 7 for _ in range(W)] for _ in range(H)]; east, south = [[r.randrange(1000, 60_000) for _ in range(H)] for _ in range(2)]
    def tiles(n): return [7, n * H, n * W, n * H, n * H, n * H, n * W, *east * n, *south * n, *[v for row in tile * n for v in row * n]]
    found = model(tiles(3)); same('no pixel of the tiles has two answers', all(len(w) == 1 for w in found), True); nine = b''.join(struct.pack('<BBI', *w[0]) for w in found); lines = [nine[i:i + 18 * W] for i in range(0, len(nine), 18 * W)]; wide = [l[:6 * W] + l[6 * W:12 * W] * (k - 2) + l[12 * W:] for l in lines]
    gives('a map of 3,780,000 pixels', words(tiles(k)), b'0\n' + b''.join(wide[:H] + wide[H:2 * H] * (k - 2) + wide[2 * H:])); i.unlink(); o.unlink()
    # The stack is full: code 3, and OUT and IN are as they were, also with standard error closed.
    q = words([6, 0, 4, 10_000, *map(ord, 'land' + 'Forest,' * 1428 + 'land')]); i.write_bytes(q); o.write_bytes(b'old'); deep = {'OCAMLRUNPARAM': 'l=1k'}
    same('a full stack', (run(i, o, env=deep), o.read_bytes()), (LOST, b'old')); same('a full stack, one file for both', (run(i, i, env=deep), i.read_bytes() == q), (LOST, True)); same('a full stack, standard error closed', run(i, o, env=deep, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    gives('a map of 40,000 columns on a small stack', words([7, 2, 40_000, 2, 2, 2, 40_000, *[30_000] * 4, *[0] * 80_000]), b'0\n' + struct.pack('<BBI', 8, 2, 2 ** 32 - 1) * 80_000, env={'OCAMLRUNPARAM': 'l=4k'})
CLOSEST = ((30343, 14992, 470867, 54227, 996979), (30343, 488891, 372527, 500146, 223087), (40187, 205171, 474223, 40258, 78599), (421, 161842, 328091, 94745, 1413), (21890, 18246, 440185, 64483, 625069))
def tan(h):
    """The tangent of h degrees, below 45, from the arctangent of model.py."""
    from model import PI, atan
    # Newton's steps: the derivative of the arctangent is 1 / (1 + t * t).
    want = h * PI / 180; t = want
    for _ in range(7): t = t - (atan(t) - want) * (1 + t * t)
    return t
if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sites-') as t: main(pathlib.Path(t))
    print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

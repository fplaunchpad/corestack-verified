"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof."""
import os, pathlib, random, resource, signal, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import answer, flat, made as made_up
from examples import E
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0
def same(name, got, want):
    global bad, done
    done += 1
    if got != want: bad += 1; print('WRONG', name, repr(got)[:300], 'and not', repr(want)[:300])
def run(*call, env={}, **more):
    """Exit code, standard output, and whether something is said. A run that does not end within two minutes has the code -99."""
    try: r = subprocess.run([RUN, *map(str, call)], timeout=120, **({'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more), env=os.environ | env); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False
def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
OK, LOST = (0, b'done\n', False), (3, b'', True)
say = lambda q: ' '.join(map(str, q))
line, right = next((l.encode(), w.encode()) for n, l, w in E if n == '3, 1')

with tempfile.TemporaryDirectory(prefix='farm-crops-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', b'6 5 5\r\n6 5 5\r\n', b'0 0 5\n0 0 5\n'); gives('a byte order mark', b'\xef\xbb\xbf6 5 5', b'2\n'); gives('other bytes', b'6\xc2\xa05 5\n\x00\n', b'2\n2\n'); gives('a minus at the end', b'6 5 5\n6 5 -', b'0 0 5\n61\n')
    # Each byte between two numbers, in place of the last, and at the end of a line.
    for v in range(256):
        c = bytes([v]); gap = v in (9, 13, 32); digit = 48 <= v <= 57
        gives(f'byte {v}', b'6 5' + c + b'5\n6 9 ' + c + b'\n6 5 5' + c, b'2\n2\n2\n2\n0 0 5\n' if v == 10 else (b'0 0 5\n2\n0 0 5\n' if gap else b'2\n0 0 9\n0 0 5\n' if digit else b'2\n61\n61\n'))
    # {1 Files}
    i.write_bytes(line); o.write_bytes(b'x' * 100_000); same('a longer file from before', (run(i, o), o.read_bytes()), (OK, right + b'\n')); same('IN is as it was', i.read_bytes(), line)
    i.write_bytes((line + b'\n') * 3); same('one file for both', (run(i, i), i.read_bytes()), (OK, (right + b'\n') * 3))
    many = (line + b'\n') * 20_000; written = (right + b'\n') * 20_000
    same('a pipe to read', (run('/dev/stdin', o, input=many), o.read_bytes() == written), (OK, True))
    i.write_bytes(many); r = subprocess.run(f'"{RUN}" "{i}" /dev/stdout | cat', shell=True, capture_output=True); same('a pipe to write', r.stdout == written + b'done\n', True)
    for size in (0, 5, 4096, 65_536, 70_000, len(written) - 1): same(f'room for {size} bytes', run(i, o, preexec_fn=lambda: small(size)), LOST)
    same('room for all', (run(i, o, preexec_fn=lambda: small(len(written))), o.read_bytes() == written), (OK, True))
    i.write_bytes(line)
    for size in (0, 5, len(right)): same(f'room for {size} bytes of a line', run(i, o, preexec_fn=lambda: small(size)), LOST)
    # OUT is a name of a file, whatever it is. A reader that goes away is a failure, whether the program was started with that signal or without it.
    i.write_bytes(line); r = subprocess.run([RUN, 'in', '-'], cwd=t, capture_output=True); same('OUT named -', (r.returncode, r.stdout, (t / '-').read_bytes() if (t / '-').exists() else None), (0, b'done\n', right + b'\n')); (t / '-').unlink(missing_ok=True)
    (t / '-').write_bytes(line); o.unlink(missing_ok=True); r = subprocess.run([RUN, '-', 'out'], cwd=t, capture_output=True, input=b'6 0 0\n'); same('IN named -', (r.returncode, r.stdout, o.exists() and o.read_bytes()), (0, b'done\n', right + b'\n')); (t / '-').unlink()
    # More than 200,000,000 bytes: blanks before a question, and then another line.
    with open(i, 'wb') as f:
        for _ in range(210): f.write(b' ' * 1_000_000)
        f.write(line.rstrip(b'\n') + b'\n' + line)
    same('210,000,000 bytes', (run(i, o), o.read_bytes()), (OK, right + b'\n' + right + b'\n'))
    # Many short lines, one farm each: from 1 July 2019, day 18,078, for 15,060,800 seconds, to day 18,252.
    gives('200,000 lines of one prediction', b'5 0 0 1 1000000000 1561939200 1577000000 3 0 0 5 0 0\n' * 200_000, b'0 1000000000 2019 1 3 0 0 5 0 0 18078 18252 15060800 1\n' * 200_000)
    # Many farm numbers: the first and last 100,000, and 100,000 between them. Each has one line, and one record that is kept. The period is that of the lines before.
    numbers = sorted({*range(1, 100_001), *range(10**9 - 99_999, 10**9 + 1), *(9_973 * i + 100_001 for i in range(100_000))})
    gives('300,000 farm numbers, crops', say(['5 0 0', len(numbers), *(f'{f} 1561939200 1577000000 3 0 0 5 0 0' for f in numbers)]).encode(), say([0, *(f'{f} 2019 {i} 3 0 0 5 0 0 18078 18252 15060800 1' for i, f in enumerate(numbers, 1))]).encode() + b'\n')
    gives('300,000 farm numbers, records', say(['3 0 0', len(numbers), *(f'{f} 1 1 1 1' for f in numbers)]).encode(), say([0, *[1] * len(numbers), 0, 0]).encode() + b'\n')
    # Each whole point in and around a square of 200 with a hole from 70 to 84: with [t] = 10 no square of 20 is free in the hole, and with 6 one of 12 is.
    grid = [(x, y) for x in range(-20, 221) for y in range(-20, 221)]; hole = lambda x, y: 70 < x < 84 and 70 < y < 84; ground = lambda x, y: 0 <= x <= 200 and 0 <= y <= 200 and not hole(x, y)
    for width, gap in ((10, 2), (6, 0)):
        gives(f'each point of a grid, {width}', say([2, width, '1 1 2 4 0 0 200 0 200 200 0 200 4 70 70 84 70 84 84 70 84', len(grid), *(v for p in grid for v in p)]).encode(), say([0, *(1 if ground(*p) else gap if hole(*p) else 0 for p in grid)]).encode() + b'\n')
    # 220,000,000 bytes given out: each empty line is a 2 and a line feed.
    with open(i, 'wb') as f:
        for _ in range(110): f.write(b'\n' * 1_000_000)
        f.write(line)
    code = run(i, o); size = o.stat().st_size
    with open(o, 'rb') as f: good = all(f.read(2_000_000) == b'2\n' * 1_000_000 for _ in range(110)) and f.read() == right + b'\n'
    same('220,000,000 bytes given out', (code, size, good), (OK, 220_000_000 + len(right) + 1, True)); i.unlink(); o.unlink()
    i.write_bytes(many); os.mkfifo(t / 'pipe')
    for name, how, code in (('told', dict(preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False), 3), ('with the signal', {}, 3)):
        p = subprocess.Popen([RUN, i, t / 'pipe'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, **how)
        with open(t / 'pipe', 'rb', buffering=0) as f: f.read(5)
        said = p.communicate(timeout=120)[0]; same(f'a reader that goes away, {name}', (p.returncode, said), (code, b''))
    i.write_bytes(line)
    for call in ((), (i,), (i, o, 'more')): o.unlink(missing_ok=True); same(f'{len(call)} words', (run(*call), o.exists()), ((1, b'', True), False))
    o.write_bytes(b''); same('no such file, and an empty OUT', (run(t / 'none', o), o.exists() and o.read_bytes()), (LOST, b'')); o.unlink(); same('no such file, and no OUT', (run(t / 'none', o), o.exists()), (LOST, False))
    o.write_bytes(b'old'); same('no such file', (run(t / 'none', o), o.read_bytes()), (LOST, b'old')); same('a folder to read', (run(t, o), o.read_bytes()), (LOST, b'old')); same('a folder to write', run(i, t), LOST); same('no folder to write in', run(i, t / 'none' / 'out'), LOST)
    # Standard error closed, full or not read, and standard output closed or full. The codes are the same.
    r, unread = os.pipe(); os.close(r); full = open(t / 'said', 'wb')
    for name, how in (('closed', dict(preexec_fn=lambda: os.close(2))), ('full', dict(stderr=full, preexec_fn=lambda: small(0))), ('not read', dict(stderr=unread, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False)), ('not read, with the signal', dict(stderr=unread))):
        for what, call, code in (('no such file', (t / 'none', o), 3), ('a folder to write', (i, t), 3), ('one word', (i,), 1)): same(f'standard error {name}, {what}', run(*call, **how)[:2], (code, b''))
    os.close(unread); full.close()
    same('standard output closed', run(i, o, preexec_fn=lambda: os.close(1))[0], 3)
    with open(t / 'said', 'wb') as f: same('no room for done', run(i, o, stdout=f, preexec_fn=lambda: (f.seek(10 ** 6), small(10 ** 6)))[::2], (3, True))
    # {1 Large inputs and small stacks}
    for n, env in ((3_000_000, {}), (3_000_000, {'OCAMLRUNPARAM': 'l=1k'})): gives(f'{n} empty lines, {env}', b'\n' * n, b'2\n' * n, env=env)
    gives('many lists of farms on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'}); gives('1,000,000 blanks', b'6 5' + b' ' * 10 ** 6 + b'5', b'0 0 5\n'); gives('20,000 zeros in front', b'6 5 ' + b'0' * 20_000 + b'5', b'0 0 5\n')
    n = 300_000; gives('300,000 records of 100,000 farms', say([3, 0, 0, n] + [v for k in range(n) for v in (k % 100_000 * 9_973 + 1, 1, k // 100_000, 5, 5)]).encode(), say([0] + [0] * 200_000 + [1] * 100_000 + [100_000, 0]).encode() + b'\n')
    gives('300,000 records of one farm', say([3, 0, 0, n] + [v for k in range(n) for v in (7, 1, n - k, 5, 5)]).encode(), say([0, 1] + [0] * (n - 1) + [1, 0]).encode() + b'\n')
    B, DAY = 18_078 * 86_400, 86_400; farm = lambda k: (k * 7_919 % 100_000) * 9_973 + 1; order = sorted(range(100_000), key=farm)
    gives('300,000 predictions for 100,000 farms', say([5, 0, 0, n] + [v for k in range(n) for v in (farm(k % 100_000), B, B + k // 100_000 * DAY + 1, 1, 0, 0, 5, 0, 0)]).encode(),
          say([0] + [v for k in order for v in (farm(k), 2019, 200_001 + k, 1, 0, 0, 5, 0, 0, 18_078, 18_080, 2 * DAY + 1, 3)]).encode() + b'\n')
    # Lengths in units of t = 10^10. A field of boxes of 10 by 10: between them are gaps of 2 in x and of 3 in y, so the gaps between two boxes side by side are closed.
    T = 10 ** 10; large = lambda l: [v * T for v in l]; scaled = lambda land: [[[[(x * T, y * T) for x, y in r] for r in p] for p in s] for s in land]
    square = lambda a, b: [(a, b), (a + 10, b), (a + 10, b + 10), (a, b + 10)]; k = 158; land = [[[square(12 * i, 13 * j)]] for i in range(k) for j in range(k)]
    points = [(12 * i + dx, 13 * j + dy) for i in range(k - 1) for j in range(k - 1) for dx, dy in ((5, 5), (11, 5), (5, 11), (10, 5))]
    gives(f'{4 * k * k} corners of {k * k} watersheds and {len(points)} points', say([2, T, *flat(scaled(land)), len(points)] + large(v for p in points for v in p)).encode(), say([0] + [1, 2, 0, 1] * (len(points) // 4)).encode() + b'\n')
    # One ring with 100,002 corners: a comb with teeth of 1 and gaps of 2 between them, 10 long, on a strip. A gap is closed, and there is room behind the teeth.
    k = 25_000; comb = [(0, 0), (0, 3 * k)] + [c for i in reversed(range(k)) for c in ((1, 3 * i + 1), (11, 3 * i + 1), (11, 3 * i), (1, 3 * i))]; points = [p for i in range(k - 1) for p in ((5, 3 * i + 2), (0, 3 * i + 2), (12, 3 * i + 2), (5, 3 * i))]
    gives(f'a ring of {len(comb)} corners and {len(points)} points', say([2, T, *flat(scaled([[[comb]]])), len(points)] + large(v for p in points for v in p)).encode(), say([0] + [2, 1, 0, 1] * (k - 1)).encode() + b'\n')
    long = b'3 0 0 300000' + b' 1 1 1 1 1' * 300_000
    for size in ('l=64k', 'l=1k'): i.write_bytes(line + b'\n' + long); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=64k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # Nothing wraps round: each number of some lines with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
    q = []
    for name in ('2, 4', '3, 1', '4, 2', '5, 1, long', '6, 1'):
        w = list(map(int, next(l for n, l, _ in E if n == name).split())); q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in (32, 62, 63, 64, 128) for j in range(len(w)) for s in (1, -1)]
    gives('powers of two', '\n'.join(q).encode(), ''.join(answer(l) + '\n' for l in q).encode())
    # Many made-up questions of all sections in one file, against model.py.
    for seed in range(5):
        r = random.Random(seed); q = [say(made_up(r)) for _ in range(2_500)]; w = [answer(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
        got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
        same(f'made up, seed {seed}, sections that are answered', {l[0] for l, v in zip(q, w) if v.split()[0] == '0'}, set('23456')); same(f'made up, seed {seed}, ten reasons', len({v for v in w if v.split()[0] != '0'}) >= 10, True)
        same(f'made up, seed {seed}, closed gaps', sum(v[2:].split().count('2') for l, v in zip(q, w) if l[0] == '2' and v[0] == '0') > 100, True)
    # The same questions many times.
    gives('100,000 questions', ''.join(l + '\n' for l in q).encode() * 40, ''.join(l + '\n' for l in w).encode() * 40)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

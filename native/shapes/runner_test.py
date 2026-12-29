"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. The large inputs are shapes, maps and lists whose answer is known in another way."""
import math, os, pathlib, random, resource, signal, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import E15, answer, edges, made as made_up, merge, pixels, places, records, remain, repair, say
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
def direct(command, **more):
    """The program as it is called, and stopped after two minutes, with the code -99."""
    try: return subprocess.run(command, capture_output=True, timeout=120, **more)
    except subprocess.TimeoutExpired: return subprocess.CompletedProcess(command, -99, b'', b'')
def first_bytes(pipe, p, n):
    """The first bytes that the program p writes into the pipe, and nothing when it ends or two minutes pass without any. The pipe is opened without waiting for a writer."""
    f = os.open(pipe, os.O_RDONLY | os.O_NONBLOCK); end = time.time() + 120; got = b''
    while not got and time.time() < end:
        over = p.poll() is not None
        try: got = os.read(f, n)
        except BlockingIOError: pass
        if over: break
        if not got: time.sleep(.01)
    os.close(f)
    if not got: p.kill()
    return got
def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
OK, LOST = (0, b'done\n', False), (3, b'', True)
line, right = next((l.encode(), w.encode()) for n, l, w in E if n == '3.1, column')
SHORT = b'3 0 0 1 1 5 0'; ONE = b'0 1 1 0 1 5'  # one shape of 5 cm2, which is left
K = 10 ** 8; M = 10 ** 10; T = 10 ** 12
def box(a, b, c, d): return [(a, b), (c, b), (c, d), (a, d)]
def blob(r, n, x, y, radius, rough=.05):
    """A ring that is seen from its centre at one distance in each direction, so its area is that of the shoelace, and it crosses itself nowhere."""
    return [(int((x + s * math.cos(a)) * E15), int((y + s * math.sin(a)) * E15)) for i in range(n) for a in [2 * math.pi * i / n] for s in [radius * (1 + rough * math.sin(17 * a) + rough * r.random() / 5)]]
def shoelace(r): return abs(sum(a[0] * b[1] - b[0] * a[1] for a, b in edges(r)))
def cm2(twice): return (2 * K * K * twice + 2 * 10 ** 32) // (4 * 10 ** 32)  # twice the area in square units

with tempfile.TemporaryDirectory(prefix='shapes-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', SHORT + b'\r\n' + SHORT + b'\r\n', (ONE + b'\n') * 2); gives('a byte order mark', b'\xef\xbb\xbf' + SHORT, b'1\n'); gives('other bytes', b'3\xc2\xa00 0 0\n\x00\n', b'1\n1\n'); gives('a minus at the end', b'3 0 0 0\n3 0 0 -', b'0 0\n1\n')
    # Each byte between two numbers, in place of the last, and at the end of a line.
    for v in range(256):
        c = bytes([v]); gap = v in (9, 13, 32); digit = 48 <= v <= 57
        gives(f'byte {v}', b'3 0' + c + b'0 0\n3 0 0 ' + c + b'\n3 0 0 0' + c, b'2\n2\n2\n2\n0 0\n' if v == 10 else b'0 0\n2\n0 0\n' if gap else (b'2\n' + (b'0 0' if v == 48 else b'2') + b'\n' + (b'0 0' if v == 48 else b'2') + b'\n') if digit else b'1\n1\n1\n')
    # {1 Files}
    i.write_bytes(line); o.write_bytes(b'x' * 100_000); same('a longer file from before', (run(i, o), o.read_bytes()), (OK, right + b'\n')); same('IN is as it was', i.read_bytes(), line)
    i.write_bytes((line + b'\n') * 3); same('one file for both', (run(i, i), i.read_bytes()), (OK, (right + b'\n') * 3))
    many = (line + b'\n') * 20_000; written = (right + b'\n') * 20_000
    same('a pipe to read', (run('/dev/stdin', o, input=many), o.read_bytes() == written), (OK, True))
    i.write_bytes(many); r = direct([RUN, i, '/dev/stdout']); same('a pipe to write', r.stdout == written + b'done\n', True)
    for size in (0, 5, 4096, 65_536, 70_000, len(written) - 1): same(f'room for {size} bytes', run(i, o, preexec_fn=lambda: small(size)), LOST)
    same('room for all', (run(i, o, preexec_fn=lambda: small(len(written))), o.read_bytes() == written), (OK, True))
    i.write_bytes(line)
    for size in (0, 5, len(right)): same(f'room for {size} bytes of a line', run(i, o, preexec_fn=lambda: small(size)), LOST)
    # OUT is a name of a file, whatever it is.
    r = direct([RUN, 'in', '-'], cwd=t); same('OUT named -', (r.returncode, r.stdout, (t / '-').read_bytes() if (t / '-').exists() else None), (0, b'done\n', right + b'\n')); (t / '-').unlink(missing_ok=True)
    (t / '-').write_bytes(line); o.unlink(missing_ok=True); r = direct([RUN, '-', 'out'], cwd=t, input=b'3 0 0 0\n'); same('IN named -', (r.returncode, r.stdout, o.exists() and o.read_bytes()), (0, b'done\n', right + b'\n')); (t / '-').unlink()
    # Names of all kinds, and settings of the caller. A name says nothing about what is in a file.
    for name in ('a.csv', 'a.txt', 'a.json', 'a.gz', 'a.CSV', '.hidden', 'two words', '\u0924\u093e\u0932', 'a' * 200, '--help', '*', 'a.tmp'):
        for a, b in ((name, 'out'), ('in', name)):
            (t / a).write_bytes(b'\xef\xbb\xbf' + line + b'\n' + line); r = direct([RUN, a, b], cwd=t); same(f'the names {a} and {b}', (r.returncode, r.stdout, (t / b).read_bytes()), (0, b'done\n', b'1\n' + right + b'\n')); (t / a).unlink(); (t / b).unlink()
    i.write_bytes(line + b'\n\xef\xbb\xbf\n' + line)
    for env in ({}, {'LC_ALL': 'C'}, {'LC_ALL': 'tr_TR.UTF-8', 'LANG': 'tr_TR.UTF-8'}, {'TZ': 'Asia/Kolkata'}, {'HOME': '/none', 'TMPDIR': '/none', 'PWD': '/none'}, {'PATH': ''}, {'DEBUG': '1', 'VERBOSE': '1'}, {'OCAMLRUNPARAM': 'b'}, {'CAMLRUNPARAM': 's=4k'}, {'OCAMLRUNPARAM': 'c,s=1M'}):
        p = direct([RUN, i, o], env=env); same(f'only the settings {env}', (p.returncode, p.stdout, p.stderr, o.read_bytes()), (0, b'done\n', b'', right + b'\n1\n' + right + b'\n'))
    # More than 256 MB: blanks before a question, and then another line.
    with open(i, 'wb') as f:
        for _ in range(270): f.write(b' ' * 1_000_000)
        f.write(line + b'\n' + line)
    same('270,000,000 bytes', (run(i, o), o.read_bytes()), (OK, (right + b'\n') * 2))
    # 270,000,000 bytes given out: each empty line is a 2 and a line feed.
    with open(i, 'wb') as f:
        for _ in range(135): f.write(b'\n' * 1_000_000)
        f.write(line)
    code = run(i, o); size = o.stat().st_size
    with open(o, 'rb') as f: good = all(f.read(2_000_000) == b'2\n' * 1_000_000 for _ in range(135)) and f.read() == right + b'\n'
    same('270,000,000 bytes given out', (code, size, good), (OK, 270_000_000 + len(right) + 1, True)); i.unlink(); o.unlink()
    # A reader that goes away is a failure, whether the program was started with that signal or without it.
    i.write_bytes(many); os.mkfifo(t / 'pipe')
    for name, how in (('told', dict(preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False)), ('with the signal', {})):
        p = subprocess.Popen([RUN, i, t / 'pipe'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, **how)
        got = first_bytes(t / 'pipe', p, 5)
        try: said = p.communicate(timeout=120)[0]
        except subprocess.TimeoutExpired: p.kill(); said = p.communicate()[0]
        same(f'a reader that goes away, {name}', (got, p.returncode, said), (written[:5], 3, b''))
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
    gives('many lines on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'}); gives('1,000,000 blanks', b'3 0 0' + b' ' * 10 ** 6 + b'0', b'0 0\n'); gives('20,000 zeros in front', b'3 0 ' + b'0' * 20_000 + b' 0', b'0 0\n')
    took = []
    def large(name, q, want):
        i.write_text(say(q) + '\n'); at = time.time(); r = run(i, o); took.append(f'{name} {time.time() - at:.1f} s'); got = o.read_text(); same(name, (r, got == say(want) + '\n'), (OK, True)); os.environ.get('SAY') and print(took[-1], flush=True)
        if got != say(want) + '\n': print('   ', got[:150], '\n   ', say(want)[:150], flush=True)
    r = random.Random(5)
    # Section 2: an outline of 10,000 corners with a hole of 3,000, which goes round as it does, and points on each circle about the centre.
    first, hole = blob(r, 10_000, 77, 13, .05), blob(r, 3_000, 77, 13, .02); area = cm2(shoelace(first) - shoelace(hole)); points = [(int((77 + s * math.cos(a)) * E15), int((13 + s * math.sin(a)) * E15)) for s in (.01, .03, .06) for a in range(60)]
    for fill in ('odd', 'round', 'side'): large(f'an outline of 13,000 corners, {fill}', repair(fill, K, K, [[first, hole]], points), [0, area, 0, 0, 1, *(v for v in (0, 1, 0) for _ in range(60))])
    # The same outline once more, one degree to the east.
    large('two outlines far from one another', repair('side', K, K, [[first], [[(x + E15, y) for x, y in first]]], []), [0, cm2(2 * shoelace(first)), 0, 0, 1])
    # Section 3: 1,000,000 shapes is the limit.
    n = 1_000_000; l = [(None if k % 7 == 0 else k % 5 * k, k if k % 3 else None) for k in range(n)]; reasons = [(1, None) if d is None else (2, None) if d == 0 else (3, None) if s is None else (4, s) if s <= 500_000 else (0, s) for d, s in l]
    numbers = [k + 1 for k, v in enumerate(reasons) if v[0] == 0]; large('1,000,000 areas', remain('column', 500_000, l), [0, len(numbers), *numbers, *(v for a, b in reasons for v in ([a, 0] if b is None else [a, 1, b]))])
    i.write_text(say(remain('column', 0, [(1, 1)] * (n + 1)))); same('1,000,001 areas', (run(i, o), o.read_bytes()), (OK, b'30\n'))
    # Section 4: a map of 1,000,000 pixels and an outline of 10,002 corners, a comb whose teeth
    # go to the east, are 6 m wide and have 6 m between them, and pixels of 3 m. The centre of a pixel is
    # in a tooth or between two.
    k = 2500; comb = [(0, -6), (0, 0)] + [p for j in range(k) for p in ((12 * j, 3000), (12 * j + 6, 3000), (12 * j + 6, 0), (12 * j + 12, 0))][:-1] + [(12 * k, 0), (12 * k, -6)]; comb = [(y * M, x * M) for x, y in comb]
    value = lambda a, b: None if (a * 7 + b) % 11 == 0 else (a * 7919 + b * 104_729) % 1_000_003 - 500_000; rows = [[value(a, b) for b in range(1000)] for a in range(1000)]
    def of(taken): v = [rows[a][b] for a in range(1000) for b in range(1000) if taken(a, b)]; w = [x for x in v if x is not None]; return [1, max(w), len(v), len(w)]
    large('a map of 1,000,000 pixels', pixels('centre', K, K, 5, 15_000, 5, [[comb]], (0, 3000 * M, 3 * M, 3 * M, rows), (0, 0, M, M, [])), [0, *of(lambda a, b: (999 - a) % 4 < 2), 0, 0, 0])
    # A pixel between two teeth has its centre 1.5 m or 4.5 m from the nearer tooth, or from the strip: with a margin of 1.5 m it is taken, and with one less it is not.
    large('with a margin of 1,500 mm', pixels('centre', K, K, 5, 1_500, 6, [[comb]], (0, 3000 * M, 3 * M, 3 * M, rows), (0, 0, M, M, [])), [0, *of(lambda a, b: True), 0, 0, 0])
    large('with a margin of 1,499 mm', pixels('centre', K, K, 5, 1_499, 6, [[comb]], (0, 3000 * M, 3 * M, 3 * M, rows), (0, 0, M, M, [])), [0, *of(lambda a, b: (999 - a) % 4 < 2), 0, 0, 0])
    # Moved by a metre to the north the sides of the teeth go through each second row.
    large('touched', pixels('touched', K, K, 5, 0, 5, [[[(x, y + M) for x, y in comb]]], (0, 3000 * M, 3 * M, 3 * M, rows), (0, 0, M, M, [])), [0, *of(lambda a, b: (999 - a) % 4 < 3), 0, 0, 0])
    # Section 5: 1,000 bodies of 40 corners in 25 watersheds of 10,000 corners whose sides are shared, and villages with names of all lengths.
    def side(a, b, seed):
        q = random.Random(seed); return [(a[0] + (b[0] - a[0]) * j // 2500 + (q.randrange(-10 ** 9, 10 ** 9) if j else 0) * (a[0] == b[0]), a[1] + (b[1] - a[1]) * j // 2500 + (q.randrange(-10 ** 9, 10 ** 9) if j else 0) * (a[1] == b[1])) for j in range(2500)] + [b]
    D = 10 ** 13; h = [[side((77 * E15 + a * D, 13 * E15 + b * D), (77 * E15 + (a + 1) * D, 13 * E15 + b * D), a * 50 + b) for b in range(6)] for a in range(5)]; v = [[side((77 * E15 + a * D, 13 * E15 + b * D), (77 * E15 + a * D, 13 * E15 + (b + 1) * D), 10 ** 4 + a * 50 + b) for b in range(5)] for a in range(6)]
    cell = lambda a, b: [[h[a][b][:-1] + v[a + 1][b][:-1] + h[a][b + 1][:0:-1] + v[a][b][:0:-1]]]; sheds = [(f'{a}_{b}', cell(a, b)) for a in range(5) for b in range(5)]
    spots = [(r.randrange(5), r.randrange(5), r.uniform(.2, .8), r.uniform(.2, .8)) for _ in range(1000)]; bodies = [[[blob(r, 40, 77 + (a + x) / 100, 13 + (b + y) / 100, .0001 + .0001 * k / 1000)]] for k, (a, b, x, y) in enumerate(spots)]
    want = [0, *(w for k, (a, b, *_) in enumerate(spots) for w in [len(f'{a}_{b}_{k}'), *map(ord, f'{a}_{b}_{k}'), 1, 0])]
    for how in ('touch', 'area'): large(f'1,000 bodies and 25 watersheds of 10,000 corners, {how}', places(how, bodies, sheds, None), want)
    # Edges that meet where no corner is within: ten bodies of two corners, each a chord over a tenth of a circle of 10,000 corners, and ten farther out.
    around = lambda s, a: (int((77 + s * math.cos(a)) * E15), int((13 + s * math.sin(a)) * E15)); chords = [[[[around(s, math.radians(36 * k + 2)), around(s, math.radians(36 * k + 34))]]] for s in (.0505, .06) for k in range(10)]
    large('chords of a circle', places('touch', chords, [('w', [[blob(r, 10_000, 77, 13, .05, 0)]])], None), [0, *(w for k in range(20) for n in [f'w_{k}' if k < 10 else f'_{k}'] for w in [len(n), *map(ord, n), int(k < 10), 0])])
    # Section 6: 3,000 bodies in a grid, and 6,000 points, two within each, one of them with the size of the body. Names are all different.
    n = 3_000; order = list(range(n)); r.shuffle(order); at = lambda k: (77 * E15 + k % 60 * 10 ** 12, 13 * E15 + k // 60 * 10 ** 12)
    waters = [([[[(x + at(k)[0], y + at(k)[1]) for x, y in box(0, 0, 3 * 10 ** 11, 10 ** 11)]]], 10 * k, [f'name {k}', None]) for k in range(n)]; points = [(at(k)[0] + 10 ** 10 * (1 + k % 9), at(k)[1] + 10 ** 10, K, K, 10 * k + j, [f'{j} {k}', str(k)]) for j in (3, 0) for k in order]
    place = {k: n + p + 1 for p, k in enumerate(order)}; txt = lambda s: [len(s), *map(ord, s)]
    large('3,000 bodies and 6,000 points of the census', records('only', 'closest', 20_000, ['name', 'depth'], ['depth', 'uid'], waters, points),
          [0, 2 * n, *[k + 1 for k in order] * 2, n, *(place[k] for k in range(n)), 2, *txt('name'), *txt('depth'), *(w for k in range(n) for w in [*txt(f'name {k}'), *txt(f'0 {k}')])])
    # Section 7: a chain in no order is one group, and so are 3,000 bodies that one pond meets. The second pond of each of these stands alone.
    def joined(name, B, P, lines): parts = lambda l: [w for o_ in l for w in [1, 4, *(c for p in o_[0][0] for c in p)]]; large(name, merge('touch', 'groups', B, P), [0, len(lines), *(w for b, p in lines for w in [len(b), *b, len(p), *p, len(b) + len(p), *parts([B[k - 1] for k in b] + [P[k - 1] for k in p])]), 0])
    D = 10 ** 11; tile = lambda a, b, c=1: [[box(a * D, b * D, (a + c) * D, (b + 1) * D)]]
    n = 600; order = list(range(n)); r.shuffle(order); link = list(range(n - 1)); r.shuffle(link); joined('a chain of 1,199', [tile(2 * k, 0) for k in order], [tile(2 * k + 1, 0) for k in link], [(range(1, n + 1), range(1, n))])
    n = 3_000; joined('3,000 bodies of one pond', [tile(2 * k, 0) for k in range(n)], [tile(2 * k, 2) for k in range(n)] + [tile(0, 0, 2 * n)], [(range(1, n + 1), [n + 1])] + [([], [k]) for k in range(1, n + 1)])
    # 1,000,000 points is the limit: each chooses the one body, or none.
    n = 1_000_000; pts = [(k % 3 * T, 0, K, K, None, []) for k in range(n)]; large('1,000,000 points', records('zero', 'first', 0, [], [], [([[[(T, 0)]]], 1, [])], pts), [0, n, *(int(k % 3 == 1) for k in range(n)), 1, 2, 0])
    i.write_text(say(records('zero', 'first', 0, [], [], [], pts + pts[:1])) + '\n'); same('1,000,001 points', (run(i, o), o.read_bytes()), (OK, b'60\n'))
    print('times: ' + ', '.join(took))
    long = b'3 0 0 300000' + b' 1 1 1 1' * 300_000
    i.write_bytes(line + b'\n' + long); same('a full stack', run(i, o, env={'OCAMLRUNPARAM': 'l=16k'}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=16k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=16k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=16k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # Nothing wraps round: each number of some lines with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
    q = []
    for name in ('2.7, side', '3.1, column', '4.6, centre', '5.6', '6.1, 1,050', '7.3, groups'):
        w = list(map(int, next(l for n, l, _ in E if n == name).split())); q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in (32, 62, 63, 64, 128) for j in range(len(w)) for s in (1, -1)]
    gives('powers of two', '\n'.join(q).encode(), ''.join(answer(l) + '\n' for l in q).encode())
    # Many made-up questions of all sections in one file, against model.py.
    for seed in range(100, 104):
        r = random.Random(seed); q = [say(made_up(r)) for _ in range(2_500)]; w = [answer(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
        got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
        same(f'made up, seed {seed}, sections that are answered', {l[0] for l, v in zip(q, w) if v.split()[0] == '0'}, set('234567')); same(f'made up, seed {seed}, ten reasons', len({v for v in w if v.split()[0] != '0'}) >= 10, True)
    gives('100,000 questions', ''.join(l + '\n' for l in q).encode() * 40, ''.join(l + '\n' for l in w).encode() * 40)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault. It takes up to about 3 GB of memory and 1 GB of the disk."""
import math, os, pathlib, random, resource, signal, struct, subprocess, sys, tempfile
from decimal import Decimal
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ask import DEG, HUN, box, numbers, packed, rect
from examples import E, file_of, text_of
from model import LAST, agrees, distance, made, model, rounded
RUN = str(pathlib.Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else ''; bad = done = 0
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
by = {name: file_of(q) for name, q, _ in E}; line, right = by['4.1, pick 0'], b'0\n1 2 900000 1\n'; refused = by['a class above K']

def main(t):
    i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    def ask(l): i.write_bytes(packed(l)); r = run(i, o); return r, o.read_text()
    # {1 The model has the answers of the examples}
    for name, q, answer in E: same(f'model, {name}', agrees(model(q if isinstance(q, list) else numbers(*q[0], **q[1])), text_of(answer)), True)
    # {1 Exact bytes}
    gives('an empty file', b'', b'1\n'); gives('figures', line, right); gives('a refusal', refused, b'12\n'); gives('text for a person', b'5 0 0 0 0 0 0\n', b'1\n'); gives('a byte order mark', b'\xef\xbb\xbf' + line, b'1\n')
    for k in range(1, 8): gives(f'{k} bytes', b'\1' * k, b'1\n'); gives(f'{k} bytes more', line + b'\0' * k, b'1\n'); gives(f'{k} bytes less', line[:-k], b'1\n')
    # Each byte at each place of a longitude, against the same number read by Python.
    for j in range(8):
        for v in range(256): b = bytearray(packed(numbers(7, one=[(None, [], [[[(7, 0), (9, 0), (9, 4), (7, 4)]]])]))); b[8 * 12 + j] = v; i.write_bytes(b); same(f'byte {v} at {j}', (run(i, o), agrees(model(list(struct.unpack(f'<{len(b) // 8}q', b))), o.read_text())), (OK, True))
    # {1 Files}
    for n, text, want in (('figures', line, right), ('a refusal', refused, b'12\n')):
        go = run
        i.write_bytes(text); o.write_bytes(b'x' * 100_000); same(f'{n}, a longer file from before', (go(i, o), o.read_bytes()), (OK, want)); same(f'{n}, IN is as it was', i.read_bytes(), text)
        same(f'{n}, one file for both', (go(i, i), i.read_bytes()), (OK, want)); same(f'{n}, a pipe to read', (go('/dev/stdin', o, input=text), o.read_bytes()), (OK, want))
        i.write_bytes(text); r = subprocess.run(f'"{RUN}" "{i}" /dev/stdout | cat', shell=True, capture_output=True); same(f'{n}, a pipe to write', r.stdout, want + b'done\n')
        for size in (0, 1, len(want) - 1): same(f'{n}, room for {size} bytes', go(i, o, preexec_fn=lambda: small(size)), LOST)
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
    for name in ('3.1', '4.1, pick 0', '5.1', '6.5', '7.2', '8.4', '9 far skip'):
        q = next(q for n, q, _ in E if n == name); base = numbers(*q[0], **q[1])
        for j in range(len(base)):
            for v in {(base[j] + s * 2 ** k + 2 ** 63) % 2 ** 64 - 2 ** 63 for k in (8, 16, 31, 32, 61, 62, 63) for s in (1, -1)}: q = base[:j] + [v] + base[j + 1:]; r, got = ask(q); same(f'{name}, number {j} is {v}', (r, agrees(model(q), got)), (OK, True))
    # {1 Made-up questions against model.py}
    r = random.Random(7); met = {}
    for k in range(8000): a, more = made(r); l = numbers(*a, **more); w = model(l); g, got = ask(l); same(f'made up {k}: {a} {more}', (g, agrees(w, got)), (OK, True)); met[a[0], w[0][0]] = met.get((a[0], w[0][0]), 0) + 1
    same('each section is answered', all(met.get((s, 0), 0) > 500 for s in range(3, 10)), True); same('refusals that were met', set(met) >= {(3, 10), (4, 10), (8, 10), (9, 10), (9, 11), (3, 12), (4, 12), (6, 12), (8, 12), (9, 12)}, True)
    # {1 Distances}  Made-up places all over the sphere, and pairs that are nearly opposite or nearly the same.
    far = lambda: (r.randint(-180 * DEG, 180 * DEG), r.randint(-60 * DEG, 60 * DEG)); pairs = [(far(), far()) for _ in range(1500)]
    for _ in range(500):
        x, y = far(); d = 10 ** r.randrange(16); e, f = r.randint(-d, d), r.randint(-d, d); near = lambda x, y: (max(-180 * DEG, min(180 * DEG, x)), max(-60 * DEG, min(60 * DEG, y))); pairs += [((x, y), near(x + e, y + f)), ((x, y), near(x + (180 * DEG if x < 0 else -180 * DEG) + e, -y + f))]
    l = numbers(8, 1000, one=[(None, [], p) for p, _ in pairs[:1]], two=[(1, [], q) for _, q in pairs[:1]]); ask(l)
    for at in range(0, len(pairs), 250):
        some = pairs[at:at + 250]; real = [distance(p, q) for p, q in some]
        for (p, q), d in list(zip(some, real))[:: 1 if at >= 1500 else 5]: g, got = ask(numbers(8, 1, one=[(None, [], p)], two=[(1, [], q)])); same(f'distance {p} {q}', (g, got), (OK, f'0\n1 1 {rounded(d)} 0\n'))
        p = some[0][0]; m = [rounded(distance(p, q)) for _, q in some]; b = min(m); g, got = ask(numbers(8, 1, one=[(None, [], p)], two=[(1, [], q) for _, q in some])); same(f'the nearest of 250, {at}', (g, got), (OK, f'0\n1 {m.index(b) + 1} {b} {int(m.count(b) > 1)}\n'))
    # The two latitudes on both sides of a half, from the equator and along a meridian, for whole metres of each size up to the last. They are less than
    # 10^-10 m from it and have to be answered.
    for m in [0, 1, 2, 9, 10, 99, 1000, 44_477, 999_999, 5_000_000, 6_671_704, 6_671_705, 13_000_000] + [r.randrange(13_343_409) for _ in range(150)]:
        base = -60 * DEG; low, high = 0, 120 * DEG; want = m + Decimal('0.5')
        while high - low > 1: v = (low + high) // 2; low, high = (v, high) if distance((0, base), (0, base + v)) < want else (low, v)
        if high < 120 * DEG: same(f'{m} and a half', [ask(numbers(8, 1, one=[(None, [], (0, base))], two=[(1, [], (0, base + v))])) for v in (low, high)], [(OK, f'0\n1 1 {m} 0\n'), (OK, f'0\n1 1 {m + 1} 0\n')])
    # {1 Large inputs and small stacks}
    n = 1000; k = 30; grid = [(1 + x + 40 * y, [], [[rect(x * 25, y * 25, x * 25 + 25, y * 25 + 25)]]) for y in range(k) for x in range(40)]; spots = [(r.randrange(40 * 25 * HUN), r.randrange(k * 25 * HUN)) for _ in range(200_000)]; land = lambda p: 1 + p[0] // (25 * HUN) + 40 * (p[1] // (25 * HUN))
    gives('200,000 positions in 1,200 watersheds', packed(numbers(4, 0, one=grid, two=[(None, [], p) for p in spots])), ('0\n' + ''.join(f'1 {land(p)} 1000000 0\n' for p in spots)).encode())
    gives('200,000 facilities in 1,200 villages', packed(numbers(6, one=grid, two=[(j + 1, ['f'], p) for j, p in enumerate(spots)])), (f'0\n{len(spots)} 0 0 0\n' + ''.join(f'{j + 1} {land(p)} 1\n' for j, p in enumerate(spots))).encode())
    gives('1,000,000 works', packed(numbers(5, one=[(None, [], box(0, 0, 10, 10))], two=[(None, [], (HUN * (j % 20), HUN)) for j in range(10 ** 6)])), ('0\n500000 500000 0\n' + ('1\n' * 10 + '0\n' * 10) * 50_000).encode())
    # The same with what is missing, outside, twice there or without a name at random places of the lists, so that no part of them is like another.
    spot = lambda: None if r.random() < 0.1 else (r.randint(-9 * HUN, 1100 * HUN), r.randint(-9 * HUN, 850 * HUN)); on_land = lambda p: 0 <= p[0] < 1000 * HUN and 0 <= p[1] < 750 * HUN
    spots = [spot() for _ in range(10 ** 6)]; w = ['M' if p is None else int(on_land(p)) for p in spots]
    gives('1,000,000 works of all kinds', packed(numbers(5, one=[(None, [], box(0, 0, 1000, 750))], two=[(None, [], p) for p in spots])), (f'0\n{w.count(1)} {w.count(0)} {w.count("M")}\n' + ''.join(f'{v}\n' for v in w)).encode())
    spots = spots[:200_000]; gives('200,000 positions of all kinds', packed(numbers(4, 1, one=grid[::-1], two=[(None, [], p) for p in spots if p is None or p[0] % (25 * HUN) and p[1] % (25 * HUN)])),
        ('0\n' + ''.join('3 0 M 0\n' if p is None else f'1 {land(p)} 1000000 0\n' if on_land(p) else '2 0 M 0\n' for p in spots if p is None or p[0] % (25 * HUN) and p[1] % (25 * HUN))).encode())
    villages = [(None if n % 7 == 0 else n, l, o) for n, l, o in grid] + [(5000, [], box(0, 0, 90, 750))]; f = [(r.randint(1, 400_000), [r.choice(['f', '', ' _', None, 'a b'])], p) for p in spots]; seen = set(); pairs = []; held = two = again = lost = 0
    for n, (title,), p in f:
        if n in seen: again += 1; continue
        seen.add(n)
        if p is None: lost += 1; continue
        own = ([land(p)] if on_land(p) and land(p) % 7 else []) + ([5000] if on_land(p) and p[0] < 90 * HUN else []); two += len(own) > 1; own = own or ([0] if on_land(p) else []); held += bool(own); pairs += [(n, v, int(title in ('f', 'a b'))) for v in own]
    same('there are some of each kind', min(held, two, again, lost, sum(v == 0 for _, v, _ in pairs)) > 1000, True)
    gives('200,000 facilities of all kinds', packed(numbers(6, one=villages, two=f)), (f'0\n{held} {two} {again} {lost}\n' + ''.join('%d %d %d\n' % l for l in pairs)).encode())
    gives('1,200 watersheds and a tehsil', packed(numbers(3, 0, 0, asked=['s', 'd', 't'], one=[(None, ['s', 'd', 't'], box(10, 0, 510, 260))], two=grid)),
        ('0\n1 0 0\n' + ''.join(f'{1 + x + 40 * y} {(min(510, x * 25 + 25) - max(10, x * 25)) * (min(260, y * 25 + 25) - y * 25) * 1600}\n' for y in range(11) for x in range(21))).encode())
    for near, skip in ((0, 0), (1, 1)):
        l = numbers(9, near, skip, 1000, one=[(None if r.random() < 0.002 else r.randint(0, 5000), [], None) for _ in range(1000)], two=[(None, [r.sample(range(1, 1001), r.randint(1, 1000))], None) for _ in range(1000)]); g, got = ask(l); same(f'1,000 groups, {near} {skip}', (g, agrees(model(l), got)), (OK, True))
    step = [(j * HUN // 100, (j % 2) * HUN) for j in range(50_000)] + [(500 * HUN, 9 * HUN), (0, 9 * HUN)]; gives('an outline of 50,002 corners', packed(numbers(5, one=[(None, [], [[step]])], two=[(None, [], (3 * HUN, 5 * HUN)), (None, [], (3 * HUN, -HUN))])), b'0\n1 1 0\n1\n0\n')
    p = [(None, [], (77 * DEG, y * HUN)) for y in range(2800, 2900)]; f = [(1 + j % 40, [], (77 * DEG + r.randint(-DEG, DEG), r.randint(28 * DEG, 29 * DEG))) for j in range(20_000)]; i.write_bytes(packed(numbers(8, 40, one=p, two=f))); g = run(i, o); got = o.read_text().split('\n')
    same('20,000 facilities', (g, len(got)), (OK, 4002)); some = [(a, b) for a in (0, 57) for b in (0, 39)]
    for a, b in some: m = [(rounded(distance(p[a][2], q)), j + 1) for j, (c, _, q) in enumerate(f) if c == b + 1]; d, at = min(m); same(f'20,000 facilities, place {a}, class {b + 1}', got[1 + 40 * a + b], f'1 {at} {d} {int(sum(x == d for x, _ in m) > 1)}')
    # The nearest ones stand behind the first 100,000. A distance on the sphere in floating point finds those within a metre of the smallest, and these are worked out in full.
    p = [(None, [], (77 * DEG + r.randint(0, DEG), 28 * DEG + r.randint(0, DEG))) for _ in range(12)]; anywhere = lambda j: (77 * DEG + r.randint(-DEG, 2 * DEG), 28 * DEG + r.randint(-DEG, 2 * DEG)) if j > 100_000 else (60 * DEG + r.randint(-9 * DEG, 9 * DEG), r.randint(-DEG, 9 * DEG))
    f = [(r.randint(1, 40), [], None if r.random() < 0.1 else anywhere(j)) for j in range(130_000)]; i.write_bytes(packed(numbers(8, 40, one=p, two=f))); g = run(i, o); got = o.read_text().split('\n'); same('130,000 facilities', (g, len(got)), (OK, 482))
    turn = math.pi / 180 / DEG; about = lambda a, b: 12742017.6 * math.asin(math.sqrt(math.sin((a[1] - b[1]) * turn / 2) ** 2 + math.cos(a[1] * turn) * math.cos(b[1] * turn) * math.sin((a[0] - b[0]) * turn / 2) ** 2)); late = 0
    for a, (_, _, spot) in enumerate(p):
        by_class = {}
        for j, (c, _, q) in enumerate(f):
            if q: by_class.setdefault(c, []).append((about(spot, q), j + 1, q))
        for c in range(1, 41): least = min(by_class[c])[0]; m = [(rounded(distance(spot, q)), j) for v, j, q in by_class[c] if v < least + 2]; d, at = min(m); late += at > 100_000; same(f'130,000 facilities, place {a}, class {c}', got[40 * a + c], f'1 {at} {d} {int(sum(x == d for x, _ in m) > 1)}')
    same('the nearest ones are late in the list', late, 480)
    i.write_bytes(line + bytes(8 * 10 ** 6)); same('zeros behind a question', (run(i, o), o.read_bytes()), (OK, b'1\n'))
    # Files of more than 256 MiB, with an answer of 9,600,002 lines, and an answer of more than 100 MB.
    whole = packed(numbers(5, one=[(None, [], box(0, 0, 10, 10))]))[:-8]; work = lambda p: packed([0, 0, 0] if p is None else [0, 0, 1, *p]); n, m = 7_100_000, 2_500_000
    with open(i, 'wb') as f: f.write(whole + packed([n + m]) + work(None) * n + work((5 * HUN, 5 * HUN)) * m)
    size = i.stat().st_size; g = run(i, o); same('a file above 256 MiB', (size > 2 ** 28, g, o.read_bytes() == f'0\n{m} 0 {n}\n'.encode() + b'M\n' * n + b'1\n' * m), (True, OK, True)); i.unlink(); o.unlink()
    k = 420; i.write_bytes(packed(numbers(6, one=[(10 ** 9 - v, [], box(0, 0, 9, 9)) for v in range(k)], two=[(10 ** 12 - j, ['x'], (3 * HUN, 3 * HUN + j)) for j in range(10_000)]))); g = run(i, o); want = (f'0\n10000 10000 0 0\n' + ''.join(f'{10 ** 12 - j} {10 ** 9 - v} 1\n' for j in range(10_000) for v in range(k)[::-1])).encode()
    same('an answer above 100 MB', (g, len(want) > 10 ** 8, o.read_bytes() == want), (OK, True, True)); del want; i.unlink(); o.unlink()
    # The stack is full: code 3, and OUT and IN are as they were, also with standard error closed.
    q = by['K 1000']; i.write_bytes(q); o.write_bytes(b'old'); deep = {'OCAMLRUNPARAM': 'l=1k'}
    same('a full stack', (run(i, o, env=deep), o.read_bytes()), (LOST, b'old')); same('a full stack, one file for both', (run(i, i, env=deep), i.read_bytes() == q), (LOST, True)); same('a full stack, standard error closed', run(i, o, env=deep, preexec_fn=lambda: os.close(2))[:2], (3, b''))
if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='places-') as t: main(pathlib.Path(t))
    print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

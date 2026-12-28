"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault."""
import os, pathlib, random, resource, signal, struct, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import made, made_maps, model, model_maps
from examples import E, MAPS
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0; M = -10 ** 18
def same(name, got, want):
    global bad, done
    done += 1
    if got != want:
        bad += 1; print('WRONG', name, repr(got)[:300], 'and not', repr(want)[:300])
        if os.environ.get('FIRST'): sys.exit(1)
def run(*call, env={}, **more):
    """Exit code, standard output, and whether something is said. A run that does not end within two minutes has the code -99."""
    try: r = subprocess.run([RUN, *map(str, call)], timeout=120, **({'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more), env=os.environ | env); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False
def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
OK, LOST = (0, b'done\n', False), (3, b'', True); refused = lambda why: (2, b'%d\n' % why, False)
say = lambda q: ' '.join(map(str, q)); words = lambda l: struct.pack(f'<{len(l)}q', *l); nine = lambda l: b''.join(struct.pack('<qB', *r) for r in l)
line, right = next((l.encode(), w.encode()) for n, l, w in E if n == '3, 1 scale'); raster, shown = next((q, nine(w)) for n, q, w in MAPS if n == '2, 1'); wrong_map = next(q for n, q, w in MAPS if w == 23)
Z = b'5 1 1 0'; ZERO = b'0 0 0 0 %d %d' % (M, M)

with tempfile.TemporaryDirectory(prefix='farm-water-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, mode=(), **more):
        i.write_bytes(text); r = run(*mode, i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', Z + b'\r\n' + Z + b'\r\n', (ZERO + b'\n') * 2); gives('a byte order mark', b'\xef\xbb\xbf' + Z, b'1\n'); gives('other bytes', b'5\xc2\xa01 1 0\n\x00\n', b'1\n1\n'); gives('a minus at the end', Z + b'\n-', ZERO + b'\n1\n')
    # Each byte between two numbers, in place of the last one, and at the end of a line.
    for v in range(256):
        c = bytes([v]); gap = v in (9, 13, 32); digit = 48 <= v <= 57
        want = b'2\n2\n2\n2\n' + ZERO + b'\n' if v == 10 else b'%s\n2\n%s\n' % (ZERO, ZERO) if gap else b'2\n%s\n%s\n' % ((ZERO, ZERO) if v == 48 else (b'54', b'54')) if digit else b'1\n1\n1\n'
        gives(f'byte {v}', b'5 1 1' + c + b'0\n5 1 1 ' + c + b'\n5 1 1 0' + c, want)
    # {1 Files, for lines and for maps}
    for mode, text, want in (((), line, right + b'\n'), (('maps',), raster, shown)):
        n = 'maps' if mode else 'lines'; go = lambda *l, **more: run(*mode, *l, **more)
        i.write_bytes(text); o.write_bytes(b'x' * 100_000); same(f'{n}, a longer file from before', (go(i, o), o.read_bytes()), (OK, want)); same(f'{n}, IN is as it was', i.read_bytes(), text)
        same(f'{n}, one file for both', (go(i, i), i.read_bytes()), (OK, want)); same(f'{n}, a pipe to read', (go('/dev/stdin', o, input=text), o.read_bytes()), (OK, want))
        i.write_bytes(text); r = subprocess.run(' '.join([f'"{RUN}"', *mode, f'"{i}" /dev/stdout | cat']), shell=True, capture_output=True); same(f'{n}, a pipe to write', r.stdout, want + b'done\n')
        for size in (0, 5, len(want) - 1): same(f'{n}, room for {size} bytes', go(i, o, preexec_fn=lambda: small(size)), LOST)
        same(f'{n}, room for all', (go(i, o, preexec_fn=lambda: small(len(want))), o.read_bytes()), (OK, want))
        r = subprocess.run([RUN, *mode, 'in', '-'], cwd=t, capture_output=True); same(f'{n}, relative names, OUT named -', (r.returncode, r.stdout, (t / '-').read_bytes()), (0, b'done\n', want)); (t / '-').unlink()
        for p in ('link', 'real', 'second', 'new'): (t / p).unlink(missing_ok=True)
        (t / 'real').write_bytes(b'old'); os.symlink(t / 'real', t / 'link'); os.link(t / 'real', t / 'second'); (t / 'real').chmod(0o640); go(i, t / 'link'); same(f'{n}, OUT is a link', ((t / 'link').is_symlink(), (t / 'real').read_bytes(), (t / 'second').read_bytes(), (t / 'real').stat().st_mode & 0o777), (True, want, want, 0o640))
        for mask in (0o022, 0o077, 0): (t / 'new').unlink(missing_ok=True); go(i, t / 'new', preexec_fn=lambda: os.umask(mask)); same(f'{n}, a new OUT, umask {mask:o}', (t / 'new').stat().st_mode & 0o777, 0o666 & ~mask)
        names = {p.name for p in t.iterdir()}; go(i, o); same(f'{n}, no other file is made', {p.name for p in t.iterdir()} - names, set())
        for call in ((), (i,), (i, o, 'more')): o.unlink(missing_ok=True); same(f'{n}, {len(call)} words', (go(*call)[::2], o.exists()), ((1, True), False)) if not (mode and len(call) == 1) else None
        o.write_bytes(b'old'); same(f'{n}, no such file', (go(t / 'none', o), o.read_bytes()), (LOST, b'old')); same(f'{n}, a folder to read', (go(t, o), o.read_bytes()), (LOST, b'old')); same(f'{n}, a folder to write', go(i, t), LOST); same(f'{n}, no folder to write in', go(i, t / 'none' / 'out'), LOST)
        o.write_bytes(b''); same(f'{n}, an empty OUT stays when IN is not there', (go(t / 'none', o), o.exists() and o.read_bytes()), (LOST, b''))
        # A pipe that nobody reads, with the signal for it as a shell leaves it: as OUT, as standard output, and as standard error.
        def gone(*l, which): r, w = os.pipe(); os.close(r); got = subprocess.run([RUN, *mode, *l], restore_signals=True, preexec_fn=lambda: (signal.signal(signal.SIGPIPE, signal.SIG_DFL), os.dup2(w, which)), pass_fds=(w,), stdout=None if which == 1 else subprocess.PIPE, stderr=None if which == 2 else subprocess.PIPE); os.close(w); return got.returncode
        o.unlink(); same(f'{n}, standard output is a pipe that is closed', (gone(i, o, which=1), o.read_bytes()), (3, want)); same(f'{n}, OUT is a pipe that is closed', gone(i, '/dev/stdout', which=1), 3)
        same(f'{n}, standard error is a pipe that is closed', (gone(t / 'none', o, which=2), gone(i, which=2)), (3, 1))
        # Standard error closed, full or not read, and standard output closed or full. The codes are the same.
        r, unread = os.pipe(); os.close(r); full = open(t / 'said', 'wb')
        for name, how in (('closed', dict(preexec_fn=lambda: os.close(2))), ('full', dict(stderr=full, preexec_fn=lambda: small(0))), ('not read', dict(stderr=unread, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False))):
            for what, call, code in (('no such file', (t / 'none', o), 3), ('a folder to write', (i, t), 3), ('four words', (i, o, i, o), 1)): same(f'{n}, standard error {name}, {what}', go(*call, **how)[:2], (code, b''))
        os.close(unread); full.close(); same(f'{n}, standard output closed', go(i, o, preexec_fn=lambda: os.close(1))[0], 3)
        with open(t / 'said', 'wb') as f: same(f'{n}, no room for done', go(i, o, stdout=f, preexec_fn=lambda: (f.seek(10 ** 6), small(10 ** 6)))[::2], (3, True))
    same('maps and one name', run('maps', i)[::2], (1, True))
    # {1 Maps}
    i.write_bytes(wrong_map); o.write_bytes(b'old'); same('refused maps', (run('maps', i, o), o.read_bytes()), (refused(23), b'old')); same('refused maps, one file for both', (run('maps', i, i), i.read_bytes()), (refused(23), wrong_map))
    same('refused, standard error closed', run('maps', i, o, preexec_fn=lambda: os.close(2)), refused(23)); same('refused, standard output closed', run('maps', i, o, preexec_fn=lambda: os.close(1))[0], 3)
    with open(t / 'said', 'wb') as f: same('refused, no room to say it', run('maps', i, o, stdout=f, preexec_fn=lambda: (f.seek(10 ** 6), small(10 ** 6)))[::2], (3, True))
    for name, text in (('an empty file', b''), ('39 bytes', raster[:39])): i.write_bytes(text); same(f'maps, {name}', run('maps', i, o), refused(1))
    values = [s * v * 256 ** k for k in range(5) for v in range(1, 256) for s in (1, -1)]; values = [v for v in values if abs(v) <= 10 ** 12] + [0, M]; gives('each byte at each place of a value', words([0, 0, 1, 1, len(values), 1, len(values), *values]), nine([(v, 1) if v > -9999 * 10 ** 6 else (M, 0) for v in values]), ('maps',))
    # Other names of IN that begin with maps are files of questions.
    for name in ('maps.txt', 'maps-2019', 'maps ', 'Maps', './maps', 'mapsmaps'):
        (t / name).write_bytes(b'\n'); o.unlink(missing_ok=True); r = subprocess.run([RUN, name, 'out'], cwd=t, capture_output=True); same(f'IN is named {name!r}', (r.returncode, r.stdout, o.exists() and o.read_bytes()), (0, b'done\n', b'2\n')); (t / name).unlink()
    # Each reason for a file of 1.6 MB and of 80 MB.
    for n in (200_000, 10_000_000):
        five = words([5]) * (n - 1)
        for why, head, last in ((1, [2, 0, 1, 1, n, 1, n], 5), (1, [0, -1, 1, 1, n, 1, n], 5), (21, [0, 0, 1, 0, n, 1, n], 5), (22, [0, 0, 1, 1, n, 2, n], 5), (22, [0, 0, 1, 1, n + 1, 1, n + 1], 5), (23, [0, 0, 1, 1, n, 1, n], 10 ** 12 + 1)): i.write_bytes(words(head) + five + words([last])); o.write_bytes(b'old'); same(f'{why} for {n} values', (run('maps', i, o), o.read_bytes()), (refused(why), b'old'))
    # Each of the first numbers and the last value with a power of two added or taken away.
    base = list(struct.unpack(f'<{len(raster) // 8}q', raster))
    for j in (*range(9), len(base) - 1):
        for v in {(base[j] + s * 2 ** k + 2 ** 63) % 2 ** 64 - 2 ** 63 for k in (8, 16, 31, 32, 61, 62, 63) for s in (1, -1)}: q = base[:j] + [v] + base[j + 1:]; i.write_bytes(words(q)); w = model_maps(q); r = run('maps', i, o); same(f'number {j} is {v}', r if isinstance(w, int) else (r, o.read_bytes()), refused(w) if isinstance(w, int) else (OK, nine(w)))
    r = random.Random(3)
    for k in range(400): q = made_maps(r); i.write_bytes(words(q)); w = model_maps(q); g = run('maps', i, o); same(f'made-up maps {k}', g if isinstance(w, int) else (g, o.read_bytes()), refused(w) if isinstance(w, int) else (OK, nine(w)))
    # 2 maps of 12 bands with 2,000,000 pixels: 384 MB in, 216 MB out, also on a small stack. In [pixel] the first band settles every second pixel.
    p = 2_000_000; first = words([5, M]) * (p // 2); second = words([7, 8]) * (p // 2); head = lambda by: words([1, by, 2, 12, p, 12, p, 12, p]); nothing = words([M]) * p
    of = lambda l: nine(l) * (p // 2)
    gives('large maps, band', head(0) + first * 12 + second * 12, of([(5, 1), (8, 2)]) * 12, ('maps',)); gives('large maps, pixel', head(1) + (nothing * 11 + first) + second * 12, of([(M, 0), (7, 2)][:1] + [(8, 2)]) * 11 + of([(5, 1), (8, 2)]), ('maps',), env={'OCAMLRUNPARAM': 'l=1k'})
    gives('one band of 30,000,000 pixels', words([0, 1, 1, 1, 30_000_000, 1, 30_000_000]) + words([9]) * 30_000_000, nine([(9, 1)]) * 30_000_000, ('maps',))
    # {1 Large inputs and small stacks}
    many = (line + b'\n') * 20_000; written = (right + b'\n') * 20_000; gives('20,000 farms on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'})
    for n, env in ((6_000_000, {}), (3_000_000, {'OCAMLRUNPARAM': 'l=1k'})): gives(f'{n} empty lines, {env}', b'\n' * n, b'2\n' * n, env=env)
    n = 10 ** 6; long = b'5 1 1 1000' + b' 1' * n; gives('a line of 1,000,000 numbers', long, b'54\n'); gives('1,000,000 blanks', b'5 1 1' + b' ' * n + b'0', ZERO + b'\n'); gives('20,000 zeros in front', b'5 1 1 ' + b'0' * 20_000, ZERO + b'\n')
    gives('1,000 years', b'5 4 1 1000' + b' 9999 1' * 4000, b'0 2 1000 1000 100 9999\n')
    for size in ('l=64k', 'l=1k'): i.write_bytes(Z + b'\n' + long); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=64k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    gives('140,000,000 blanks', b'5 1 1' + b' ' * 140_000_000 + b'0', ZERO + b'\n'); gives('60,000,000 lines', b'\n' * 60_000_000, b'2\n' * 60_000_000)
    # Nothing wraps round: each number of a line of each section with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
    # Around 10^17, 10^18 and 10^19 the reader and the writer of digits change from numbers of the machine to longer ones.
    q = []
    for n in ('3, 1 scale', '4, 15', '4, 14 the fraction', '5, 1', '6, 1'):
        w = list(map(int, next(l for m, l, _ in E if m == n).split())); q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in (32, 62, 63, 64, 128) for j in range(len(w)) for s in (1, -1)]
    q += [say([4, 0, 0, 1, M, 10 ** 9, v * u, u] + [M] * 36) for d in range(1, 21) for v in (10 ** d, 10 ** d - 1, 10 ** d + 1, 5 * 10 ** (d - 1)) for u in (1, 7, 10 ** d, 10 ** 40)]
    q += [say([3, 2, 2019, x, *[a] * m, *[M] * (12 - m)]) for m in range(13) for a in (0, 1, 10 ** 6) for x in (0, 1, 30000)]
    gives('powers of two and of ten', '\n'.join(q).encode(), ''.join(model(l) + '\n' for l in q).encode())
    p = 10 ** 300; gives('a corrected year of 300 digits', say([4, 0, 0, 1, M, 1, p, 4 * p // 10 ** 10] + [M] * 36).encode(), (say([0] + [M] * 25 + [2500, 0]) + '\n').encode())
    # Many made-up questions of all sections in one file, against model.py.
    for seed in range(5):
        r = random.Random(seed); q = [say(made(r)) for _ in range(10_000)]; w = [model(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
        got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
        same(f'made up, seed {seed}, sections that are answered', {l[0] for l, v in zip(q, w) if v.split()[0] == '0'}, set('3456')); same(f'made up, seed {seed}, refusals of ten kinds', len({v for v in w if v.split()[0] != '0'}) >= 10, True)
    gives('300,000 questions', ''.join(l + '\n' for l in q).encode() * 30, ''.join(l + '\n' for l in w).encode() * 30)
    # {1 Answers above 1 GB}  Written and compared in pieces, as the program takes about 2.6 GB of memory for the first. Each has to end with what is right.
    def long(name, mode, head, piece, times, want):
        with open(i, 'wb') as f:
            f.write(head)
            for _ in range(times): f.write(piece)
        r = run(*mode, i, o); good = o.stat().st_size == len(want) * times
        with open(o, 'rb') as f: good = good and all(f.read(len(want)) == want for _ in range(times))
        same(name, (r, good), (OK, True)); i.unlink(); o.unlink()
    long('510,000,000 empty lines', (), b'', b'\n' * 10 ** 7, 51, b'2\n' * 10 ** 7)
    long('2 bands of 60,000,000 pixels', ('maps',), words([0, 0, 1, 2, 60_000_000, 2, 60_000_000]), words([5, M]) * (5 * 10 ** 6), 12, nine([(5, 1), (M, 0)]) * (5 * 10 ** 6))
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

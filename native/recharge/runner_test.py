"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault."""
import os, pathlib, random, resource, signal, struct, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model as m
from examples import E, FILES, given, rect, area
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0; M = m.M
def same(name, got, want):
    global bad, done
    done += 1
    if os.environ.get("SAY"): print(name, flush=True)
    if got != want:
        bad += 1; print('WRONG', name, repr(got)[:300], 'and not', repr(want)[:300])
        if os.environ.get('FIRST'): sys.exit(1)
def run(*call, env={}, **more):
    """Exit code, standard output, and whether something is said. A run that does not end within five minutes has the code -99."""
    try: r = subprocess.run([RUN, *map(str, call)], timeout=300, **({'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more), env=os.environ | env); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False
def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
OK, LOST = (0, b'done\n', False), (3, b'', True); refused = lambda why: (2, b'%d\n' % why, False)
say = lambda q: ' '.join(map(str, q))
line, right = next((l.encode(), w.encode()) for n, l, w in E if n == '2, 5')
Z, ZERO = b'7 0 0', b'0'
def bytes_of(mode, l):
    if mode != 'heights': return bytes(l)
    return b''.join(b'\0' * 32 if v is None else v[0].to_bytes(16, 'little') + v[1].to_bytes(16, 'little') for v in l)

with tempfile.TemporaryDirectory(prefix='recharge-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, mode=(), **more):
        i.write_bytes(text); r = run(*mode, i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', Z + b'\r\n' + Z + b'\r\n', (ZERO + b'\n') * 2); gives('a byte order mark', b'\xef\xbb\xbf' + Z, b'1\n'); gives('other bytes', b'7\xc2\xa00 0\n\x00\n', b'1\n1\n'); gives('a minus at the end', Z + b'\n-', ZERO + b'\n1\n')
    # Each byte between two numbers, in place of the last one, and at the end of a line. 7 0 0 has no text, and 7 00 or 7 0 are no question.
    for v in range(256):
        c = bytes([v]); gap = v in (9, 13, 32); digit = 48 <= v <= 57
        want = b'2\n2\n2\n2\n' + ZERO + b'\n' if v == 10 else b'%s\n2\n%s\n' % (ZERO, ZERO) if gap else b'2\n%s\n%s\n' % ((ZERO, ZERO) if v == 48 else (b'2', b'2')) if digit else b'1\n1\n1\n'
        gives(f'byte {v}', b'7 0' + c + b'0\n7 0 ' + c + b'\n7 0 0' + c, want)
    # {1 Files, for lines and for each kind of file}
    r6 = m.heights_file(2, 3, [30_000] * 2, [30_000] * 2, 2, 3, [0, 300, 1200] * 2)
    good = {(): (line, right + b'\n'), ('potential',): next((q, bytes(w)) for n, _, q, w, _ in FILES if n == 'potential, 1 rock 1'), ('clart',): next((q, bytes(w)) for n, _, q, w, _ in FILES if n == 'clart, 1 potential 1'), ('heights',): (r6, None)}
    i.write_bytes(r6); run('heights', i, o); shown = o.read_bytes(); same('heights, what is given', given('heights', shown), next(w for n, _, _, w, _ in FILES if n == 'heights, 6')); good['heights',] = (r6, shown)
    for mode, (text, want) in good.items():
        n = mode[0] if mode else 'lines'; go = lambda *l, **more: run(*mode, *l, **more)
        i.write_bytes(text); o.write_bytes(b'x' * 100_000); same(f'{n}, a longer file from before', (go(i, o), o.read_bytes()), (OK, want)); same(f'{n}, IN is as it was', i.read_bytes(), text)
        same(f'{n}, one file for both', (go(i, i), i.read_bytes()), (OK, want)); same(f'{n}, a pipe to read', (go('/dev/stdin', o, input=text), o.read_bytes()), (OK, want))
        i.write_bytes(text); r = subprocess.run(' '.join([f'"{RUN}"', *mode, f'"{i}" /dev/stdout | cat']), shell=True, capture_output=True); same(f'{n}, a pipe to write', r.stdout, want + b'done\n')
        for size in (0, 5, len(want) - 1): same(f'{n}, room for {size} bytes', go(i, o, preexec_fn=lambda: small(size)), LOST)
        same(f'{n}, room for all', (go(i, o, preexec_fn=lambda: small(len(want))), o.read_bytes()), (OK, want))
        r = subprocess.run([RUN, *mode, 'in', '-'], cwd=t, capture_output=True); same(f'{n}, relative names, OUT named -', (r.returncode, r.stdout, (t / '-').read_bytes()), (0, b'done\n', want)); (t / '-').unlink()
        (t / '-').write_bytes(text); r = subprocess.run([RUN, *mode, '-', 'out'], cwd=t, input=b'', capture_output=True); same(f'{n}, IN named -', (r.returncode, r.stdout, o.read_bytes()), (0, b'done\n', want)); (t / '-').unlink()
        (t / 'real').write_bytes(b'old'); os.symlink(t / 'real', t / 'link'); go(i, t / 'link'); same(f'{n}, OUT is a link', ((t / 'link').is_symlink(), (t / 'real').read_bytes()), (True, want)); (t / 'link').unlink(); (t / 'real').unlink()
        for call in ((), (i,), (i, o, 'more')): o.unlink(missing_ok=True); same(f'{n}, {len(call)} names', (go(*call)[::2], o.exists()), ((1, True), False))
        o.write_bytes(b'old'); same(f'{n}, no such file', (go(t / 'none', o), o.read_bytes()), (LOST, b'old')); same(f'{n}, a folder to read', (go(t, o), o.read_bytes()), (LOST, b'old')); same(f'{n}, a folder to write', go(i, t), LOST); same(f'{n}, no folder to write in', go(i, t / 'none' / 'out'), LOST)
        o.write_bytes(b''); same(f'{n}, an empty OUT stays when IN is not there', (go(t / 'none', o), o.exists() and o.read_bytes()), (LOST, b''))
        # A pipe that nobody reads, with the signal for it as a shell leaves it: as OUT, as standard output, and as standard error.
        def closed(*l, which):
            r, w = os.pipe(); os.close(r)
            got = subprocess.run([RUN, *mode, *l], restore_signals=True, preexec_fn=lambda: (signal.signal(signal.SIGPIPE, signal.SIG_DFL), os.dup2(w, which)), pass_fds=(w,), stdout=None if which == 1 else subprocess.PIPE, stderr=None if which == 2 else subprocess.PIPE); os.close(w); return got.returncode
        same(f'{n}, standard output is a pipe that is closed', (closed(i, o, which=1), o.read_bytes()), (3, want)); same(f'{n}, OUT is a pipe that is closed', closed(i, '/dev/stdout', which=1), 3)
        same(f'{n}, standard error is a pipe that is closed', (closed(t / 'none', o, which=2), closed(i, which=2)), (3, 1))
        # Standard error closed, full or not read, and standard output closed or full. The codes are the same.
        r, unread = os.pipe(); os.close(r); full = open(t / 'said', 'wb')
        for name, how in (('closed', dict(preexec_fn=lambda: os.close(2))), ('full', dict(stderr=full, preexec_fn=lambda: small(0))), ('not read', dict(stderr=unread, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False))):
            for what, call, code in (('no such file', (t / 'none', o), 3), ('a folder to write', (i, t), 3), ('four names', (i, o, i, o), 1)): same(f'{n}, standard error {name}, {what}', go(*call, **how)[:2], (code, b''))
        os.close(unread); full.close(); same(f'{n}, standard output closed', go(i, o, preexec_fn=lambda: os.close(1))[0], 3)
        with open(t / 'said', 'wb') as f: same(f'{n}, no room for done', go(i, o, stdout=f, preexec_fn=lambda: (f.seek(10 ** 6), small(10 ** 6)))[::2], (3, True))
        if mode:
            wrong = b'\0' * 47; i.write_bytes(wrong); o.write_bytes(b'old'); why = 1 if n == 'heights' else 2
            same(f'{n}, refused', (go(i, o), o.read_bytes()), (refused(why), b'old')); same(f'{n}, refused, one file for both', (go(i, i), i.read_bytes()), (refused(why), wrong)); same(f'{n}, refused, standard error closed', go(i, o, preexec_fn=lambda: os.close(2)), refused(why)); same(f'{n}, refused, standard output closed', go(i, o, preexec_fn=lambda: os.close(1))[0], 3)
    # {1 Numbers of a file}  Each byte at each place of a density, against the limits of the whole range, and the first numbers with a power of two added.
    v = [s * k * 256 ** p for p in range(7) for k in range(1, 256) for s in (1, -1)]; v = [x for x in v if abs(x) <= 10 ** 15]; q = (False, -10 ** 15, 10 ** 15, [(d, 1, 0, 2) for d in v]); gives('bytes of a density', m.potential_file(*q), bytes(m.potential(*q)), ('potential',))
    for mode, text in (('potential', good['potential',][0]), ('clart', good['clart',][0]), ('heights', r6)):
        n = 6 if mode == 'heights' else 4; base = struct.unpack(f'<{n}q', text[:8 * n]); i.write_bytes(text); first = (run(mode, i, o), o.read_bytes())
        for j in range(n):
            for w in {(base[j] + s * 2 ** k + 2 ** 63) % 2 ** 64 - 2 ** 63 for k in (8, 31, 32, 61, 62, 63) for s in (1, -1)}:
                # The unused limits of [own] do not matter; any other of these numbers is refused.
                quiet = mode == 'potential' and j in (1, 2) or mode == 'clart' and j == 2
                l = [*base[:j], w, *base[j + 1:]]; i.write_bytes(struct.pack(f'<{n}q', *l) + text[8 * n:]); r = run(mode, i, o); same(f'{mode}, number {j} is {w}', (r, o.read_bytes()) == first if quiet else r[0], True if quiet else 2)
    r = random.Random(3)
    for mode, made, build, answer in (('potential', m.made_potential, m.potential_file, m.potential), ('clart', m.made_clart, m.clart_file, m.clart), ('heights', m.made_heights, m.heights_file, m.heights)):
        for k in range(400): q = made(r); i.write_bytes(build(*q)); w = answer(*q); g = run(mode, i, o); same(f'made-up {mode} {k}', g if isinstance(w, int) else (g, given(mode, o.read_bytes())), refused(w) if isinstance(w, int) else (OK, w))
    # {1 Large files}  10,000,000 pixels each.
    n = 10 ** 5; q = (True, 0, 0, [(r.randint(0, 10 ** 6), 1, 0, r.randint(1, 3)) for _ in range(n)]); gives('potential of 10,000,000 pixels', struct.pack('<4q', 0, 0, 0, 100 * n) + m.potential_file(*q)[32:] * 100, bytes(m.potential(*q)) * 100, ('potential',))
    n = 10 ** 4; q = (0, None, [(1, r.randint(1, 3), (r.randint(0, 10 ** 24), 9 * 10 ** 24)) for _ in range(n)]); gives('clart of 10,000,000 pixels', struct.pack('<4q', 0, 0, 0, 1000 * n) + m.clart_file(*q)[32:] * 1000, bytes(m.clart(*q)) * 1000, ('clart',))
    # A plane that falls by 1 m from each column to the next: 10 * 200 / 60,000 = 1/30 inside, 10 * 100 / 30,000 on the sides.
    h, w = 1000, 2000; i.write_bytes(m.heights_file(h, w, [30_000] * h, [30_000] * h, h, w, list(range(0, 100 * w, 100)) * h)); same('heights of 2,000,000 pixels', run('heights', i, o), OK); data = o.read_bytes(); same('heights of 2,000,000 pixels, how many', len(data), 32 * h * w)
    cells = {data[k:k + 32] for k in range(0, len(data), 32)}; same('heights of 2,000,000 pixels, each', {m.F(int.from_bytes(c[:16], 'little'), int.from_bytes(c[16:], 'little')) for c in cells}, {m.F(1, 900)})
    # {1 Many sizes}  The loops of run.ml are not proved. The pixels repeat after 7, and no place may be special: the first, the last or one between.
    # In the heights each T is 1/900.
    some = [*range(1, 150), *(10 ** k + d for k in range(3, 7) for d in (-1, 0, 1)), *(2 ** k + d for k in range(8, 21) for d in (-1, 0, 1))]
    p, c = [(k * 10 ** 5, 1, 0, 1 + k % 3) for k in range(1, 8)], [(1, 1 + k % 3, (k, 40)) for k in range(1, 8)]; p_, c_ = m.potential_file(False, 0, 10 ** 6, p)[32:], m.clart_file(0, 10 ** 4, c)[32:]; pw, cw = bytes(m.potential(False, 0, 10 ** 6, p)), bytes(m.clart(0, 10 ** 4, c)[:7])
    for n in some:
        k = n // 7 + 1; gives(f'potential of {n} pixels', struct.pack('<4q', 1, 0, 10 ** 6, n) + (p_ * k)[:11 * n], (pw * k)[:n], ('potential',)); gives(f'clart of {n} pixels', struct.pack('<4q', 0, 1, 10 ** 4, n) + (c_ * k)[:34 * n], (cw * k)[:n], ('clart',))
    for h, w in (*((2, w) for w in range(2, 80)), (11, 9091), (32, 32), (100, 1000), (256, 256), (512, 1024), (1000, 1000)):
        i.write_bytes(m.heights_file(h, w, [30_000] * h, [30_000] * h, h, w, list(range(0, 100 * w, 100)) * h)); same(f'heights of {h} by {w} pixels', run('heights', i, o), OK); data = o.read_bytes()
        same(f'heights of {h} by {w} pixels, each', (len(data), {m.F(int.from_bytes(c[:16], 'little'), int.from_bytes(c[16:], 'little') or 1) for c in {data[k:k + 32] for k in range(0, len(data), 32)}}), (32 * h * w, {m.F(1, 900)}))
    # {1 Large lines and small stacks}
    many = (line + b'\n') * 20_000; written = (right + b'\n') * 20_000; gives('20,000 watersheds on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'})
    n = 10 ** 6; gives('6,000,000 empty lines', b'\n' * 6 * n, b'2\n' * 6 * n); gives('1,000,000 blanks', b'7 0' + b' ' * n + b'0', ZERO + b'\n'); gives('20,000 zeros in front', b'7 0 ' + b'0' * 20_000, ZERO + b'\n')
    long = say([7, 0, n] + [2, 32, 45] * n).encode(); gives('1,000,000 texts', long, b'0' + b' -1' * n + b'\n'); gives('1,000,001 texts', say([7, 0, n + 1] + [-1] * (n + 1)).encode(), b'71\n'); gives('the last of 1,000,000 texts', say([7, 0, n] + [-1] * (n - 1) + [1, 63]).encode(), b'72 1000000\n')
    aquifer = [1, 120, -1, -1, 5]; gives('1,000,000 aquifers', say([4, 0, 1, 1, -1, 1, 88, -1, n] + aquifer * n + [2, n, 7]).encode(), b'0 7 1 3 0\n'); gives('1,000,000 numbers', say([4, 0, 1, 1, -1, 1, 88, -1, 1] + aquifer + [n] + [7] * (n - 1) + [1]).encode(), b'0 1 1 3 0\n')
    gives('1,000,001 aquifers', say([4, 0, 1, 1, -1, 1, 88, -1, n + 1] + aquifer * (n + 1) + [0]).encode(), b'41\n'); gives('1,000,001 numbers', say([4, 0, 1, 1, -1, 1, 88, -1, 0, n + 1] + [10 ** 7] * (n + 1)).encode(), b'41\n')
    # A map of 2,000 by 2,000 pixels, and a stream of 100,000 corners up and down through a square: half of each edge of 2 units is in.
    gives('4,000,000 pixels', say(m.raster(10, 0, 0, [(7, area(rect(0, 0, 20_000, 20_000)))])).encode(), b'0 2000 2000' + b' 7' * 4 * n + b'\n')
    D = 10 ** 13; zig = [(k * 10 ** 8, D if k % 2 else -D) for k in range(100_000)]; square = area(rect(-10 * D, 0, 10 * D, 10 * D))
    # Each edge is 100 million mm times root(0.02^2 + (10^-7)^2) degrees, 2,000,000,000.025 thousandths of a mm, and 99,999 halves of 2,000,000,000 are 99,999,000,000,000.
    w = [0] * 26; w[1] = 99_999_000_000; w[13] = 99_999_000_000; w[14] = w[25] = (2 * 10 ** 7 * 99_999 * 10 ** 9 * 60 + 385 * 10 ** 10) // (2 * 385 * 10 ** 10)
    gives('a stream of 100,000 corners', say(m.streams(10 ** 8, 10 ** 8, 10 ** 10, 1, square, [(1, [zig])])).encode(), say(w).encode() + b'\n')
    gives('30,000,000 empty lines', b'\n' * 30_000_000, b'2\n' * 30_000_000)
    gives('210,000,000 blanks', b'7 0' + b' ' * 210_000_000 + b'0', ZERO + b'\n')
    # Every character of Unicode in the place of the minus of 2-3%, in front of a minus, and between two words of a rock.
    every = range(0x110000)
    gives('each character for a minus', b''.join(b'7 0 1 4 50 %d 51 37\n' % c for c in every), b''.join(b'0 300\n' if c == 45 else b'72 1\n' for c in every)); gives('each character in front', b''.join(b'7 0 1 2 %d 45\n' % c for c in every), b''.join(b'0 -1\n' if c == 32 else b'72 1\n' for c in every))
    cut = set(map(ord, ' ,/\\()&*-')); gives('each character between words', b''.join(b'4 0 1 1 3 81 %d 88 -1 -1 1 1 88 -1 -1 5 1 1\n' % c for c in every), b''.join(b'0 1 1 3 0\n' if c in cut else b'0 0 0 -1 0\n' for c in every))
    # Each character against the small a, as a word of its own: the large A is the same.
    gives('each character for a letter', b''.join(b'4 0 1 1 1 %d -1 -1 1 1 97 -1 -1 5 1 1\n' % c for c in every), b''.join(b'0 1 1 3 0\n' if c in (65, 97) else b'0 0 0 -1 0\n' for c in every))
    for size in ('l=64k', 'l=1k'): i.write_bytes(Z + b'\n' + long); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=64k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # Nothing wraps round: each number of a line of each section with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
    # Around 10^17, 10^18 and 10^19 the reader and the writer of digits change from numbers of the machine to longer ones.
    # A corner of a map that is 2^32 away would give 430,000,000 pixels, so there 62 is the first.
    q = []
    for n in ('2, 5', '2, 4', '3, 4', '4, 1 recommended', '7, 2'):
        w = list(map(int, next(l for name, l, _ in E if name == n).split())); q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in ((62, 63, 64, 128) if n[0] == '3' else (32, 62, 63, 64, 128)) for j in range(len(w)) for s in (1, -1)]
    # Along a west side 1 degree is in: 10^d mm for each d, and areas around powers of ten.
    q += [say(m.streams(k, a, b, 100, area(rect(0, 0, 10 ** 15, 10 ** 15)), [(1, [[(0, 0), (0, 10 ** 15)]] * 3), (11, [[(1, 0), (0, 10 ** 15 - 1)]] * 3)])) for a in (1, 9, 10 ** 8, 99_999_999, 120 * 10 ** 6) for k in (1, 10 ** 8) for d in range(18) for b in {10 ** d, 10 ** d - 1, min(10 ** d + 1, 10 ** 17)}]
    gives('powers of two and of ten', '\n'.join(q).encode(), ''.join(m.model(l) + '\n' for l in q).encode())
    # Many made-up questions of all sections in one file, against model.py.
    for seed in range(5):
        r = random.Random(seed); q = [say(m.made(r)) for _ in range(6_000)]; w = [m.model(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
        got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
        same(f'made up, seed {seed}, sections that are answered', {l[0] for l, v in zip(q, w) if v.split()[0] == '0'}, set('2347')); same(f'made up, seed {seed}, refusals of ten kinds', len({v.split()[0] for v in w if v.split()[0] != '0'}) >= 10, True)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

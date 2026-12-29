"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof."""
import os, pathlib, random, resource, signal, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import answer, flat, made
from examples import E
model = lambda l: ' '.join(map(str, answer(list(map(int, l.split())))))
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
line, right = next((l.encode(), w.encode()) for n, l, w in E if n == '2, 6 last')

with tempfile.TemporaryDirectory(prefix='drought-layers-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', b'1 1 0\r\n1 1 0\r\n', b'0 0\n0 0\n'); gives('a byte order mark', b'\xef\xbb\xbf1 1 0', b'1\n'); gives('other bytes', b'1\xc2\xa01 0\n\x00\n', b'1\n1\n'); gives('a minus at the end', b'1 1 0\n-', b'0 0\n1\n')
    # Each byte between two numbers, in place of the last, and at the end of a line.
    for v in range(256):
        c = bytes([v]); gap = v in (9, 13, 32); digit = 48 <= v <= 57
        gives(f'byte {v}', b'1 1' + c + b'0\n1 1 ' + c + b'\n1 1 0' + c, b'2\n2\n2\n2\n0 0\n' if v == 10 else (b'0 0\n2\n0 0\n' if gap else b'2\n%s\n%s\n' % ((b'0 0', b'0 0') if v == 48 else (b'2', b'2')) if digit else b'1\n1\n1\n'))
    # {1 Every number of 16 bits, and some more}  As the only value of a median it is read, and written as it is.
    numbers = range(-33_000, 66_001)
    gives('each number from -33,000 to 66,000', b''.join(b'3 3 0 1 1 1 1 1 1 %d\n' % v for v in numbers), b''.join(b'0 1 %d\n' % v for v in numbers))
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
    # OUT is a name of a file, whatever it is. A reader that goes away is a failure with the code 3, also when the caller has not asked for the signal to be left out.
    i.write_bytes(line); r = subprocess.run([RUN, 'in', '-'], cwd=t, capture_output=True); same('OUT named -', (r.returncode, r.stdout, (t / '-').read_bytes() if (t / '-').exists() else None), (0, b'done\n', right + b'\n')); (t / '-').unlink(missing_ok=True)
    i.write_bytes(many); os.mkfifo(t / 'pipe')
    for name, how, code in (('told', dict(preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False), 3), ('not told', {}, 3)):
        p = subprocess.Popen([RUN, i, t / 'pipe'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, **how)
        with open(t / 'pipe', 'rb', buffering=0) as f: f.read(5)
        said = p.communicate(timeout=120)[0]; same(f'a reader that goes away, {name}', (p.returncode, said), (code, b''))
    i.write_bytes(line)
    for call in ((), (i,), (i, o, 'more')): o.unlink(missing_ok=True); same(f'{len(call)} words', (run(*call), o.exists()), ((1, b'', True), False))
    o.write_bytes(b'old'); same('no such file', (run(t / 'none', o), o.read_bytes()), (LOST, b'old')); same('a folder to read', (run(t, o), o.read_bytes()), (LOST, b'old')); same('a folder to write', run(i, t), LOST); same('no folder to write in', run(i, t / 'none' / 'out'), LOST)
    # Standard error closed, full or not read, and standard output closed or full. The codes are the same.
    r, unread = os.pipe(); os.close(r); full = open(t / 'said', 'wb')
    for name, how in (('closed', dict(preexec_fn=lambda: os.close(2))), ('full', dict(stderr=full, preexec_fn=lambda: small(0))), ('not read', dict(stderr=unread, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False))):
        for what, call, code in (('no such file', (t / 'none', o), 3), ('a folder to write', (i, t), 3), ('one word', (i,), 1)): same(f'standard error {name}, {what}', run(*call, **how)[:2], (code, b''))
    os.close(unread); full.close()
    same('standard output closed', run(i, o, preexec_fn=lambda: os.close(1))[0], 3)
    with open(t / 'said', 'wb') as f: same('no room for done', run(i, o, stdout=f, preexec_fn=lambda: (f.seek(10 ** 6), small(10 ** 6)))[::2], (3, True))
    # {1 Large inputs and small stacks}
    square = lambda a, b, c, d: [(a, b), (c, b), (c, d), (a, d)]
    for n, env in ((3_000_000, {}), (3_000_000, {'OCAMLRUNPARAM': 'l=1k'})): gives(f'{n} empty lines, {env}', b'\n' * n, b'2\n' * n, env=env)
    gives('many watersheds on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'})
    # More than 200,000,000 bytes to write, and to read. The right output is put together here from the words of the rule: all places of the grid.
    k = 1000; places = say(range(k * k)); whole = (say([2, 0, 2, 0, 0, k, k, 1] + flat([[square(0, -2 * k, 2 * k, 0)]])) + '\n').encode(); gives('207 MB of output', whole * 30, f'0 0 {k * k} {places}\n'.encode() * 30)
    gives('one answer of 112 MB', (say([2, 0, 2, 0, 0, 3700, 3700, 1] + flat([[square(0, -7400, 7400, 0)]])) + '\n').encode(), f'0 0 {3700 ** 2} {say(range(3700 ** 2))}\n'.encode())
    gives('210 MB of input', (b'1 1' + b' ' * 10 ** 6 + b'0\n') * 210, b'0 0\n' * 210); n = 2_000_001; gives('2,000,001 members', b'3 1 0 1 1 %d' % n + b' 1 1 0 0' * n, b'0 0 0\n')
    n = 2 * 10 ** 6; long = b'4 0 0 1 0 0 1 %d' % n + b' 0 0 1' * n; gives('2,000,000 values to store', long, b'0' + b' -32768 0 0 0 0' * n + b'\n'); gives('1,000,000 blanks', b'1 1' + b' ' * 10 ** 6 + b'0', b'0 0\n'); gives('20,000 zeros in front', b'1 1 ' + b'0' * 20_000, b'0 0\n')
    n = 10 ** 6; gives('a million members', b'3 3 0 1 1 %d ' % n + b' '.join(b'1 1 1 %d' % (k * 7919 % n) for k in range(n)), b'0 1 %d\n' % (n // 2 - 1)); gives('a million groups', b'3 1 0 1 %d 0' % n, b'0' + b' 0 0' * n + b'\n')
    gives('a ring of 300,000 corners', say([2, 0, 2, 0, 0, 1, 1, 1, 1, 1, 300_000] + [9, 9] * 300_000).encode(), b'0 0 0\n')
    gives('a map of 9,000,000 pixels', say([2, 1, 2, 0, 0, 3000, 3000, 2] + flat([[square(0, -6000, 6000, 0)]]) + flat([[square(0, -6000, 6000, -2)]])).encode(), (say([0, 0, 3000, *range(3000), 0, 2999 * 3000]) + ' ' + say(range(3000, 9_000_000)) + '\n').encode())
    k = 1000; gives('a mask of 1,000,000 pixels', say([5, 2, 0, 0, 0] + flat([[square(0, -2 * k, 2 * k, 0)]])).encode(), (say([0, 0, 0, k, k]) + ' 1' * k * k + '\n').encode())
    gives('100,000 rows of a tile map', say([6, 1, 100_000, 1, 0, 0, 5, 100_000] + [1] * 100_000 + [1, 0, 99_999, 0, 1, 1, 8]).encode(), (say([0] + [5] * 99_999 + [8, 99_999, *(z for v in range(99_999) for z in (0, v))]) + '\n').encode())
    long = b'4 0 0 1 0 0 1 300000' + b' 0 0 1' * 300_000
    for size in ('l=64k', 'l=1k'): i.write_bytes(line + b'\n' + long); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=64k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # Nothing wraps round: each number of some lines with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show. A count that is
    # too large by so much is no question, and the model does not try the largest grids.
    q = []
    for name in ('2, 7 area', '3, 1', '4, 2', '4, 4', '5, 1', '6, 2'):
        w = list(map(int, next(l for n, l, _ in E if n == name).split())); q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in (32, 62, 63, 64, 128) for j in range(len(w)) for s in (1, -1) if not (name == '5, 1' and j > 1)]
    gives('powers of two', '\n'.join(q).encode(), ''.join(model(l) + '\n' for l in q).encode())
    # Many made-up questions of all kinds in one file, against model.py.
    for seed in range(5):
        r = random.Random(seed); q = [say(made(r)) for _ in range(4_000)]; w = [model(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
        got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
        same(f'made up, seed {seed}, kinds that are answered', {l[0] for l, v in zip(q, w) if v.split()[0] == '0'}, set('123456')); same(f'made up, seed {seed}, refusals of ten kinds', len({v for v in w if v.split()[0] != '0'}) >= 10, True)
        same(f'made up, seed {seed}, touched pixels', sum(l[0] == '2' and v[:3] == '0 1' for l, v in zip(q, w)) > 100, True)
    # The same questions many times.
    gives('120,000 questions', ''.join(l + '\n' for l in q).encode() * 30, ''.join(l + '\n' for l in w).encode() * 30)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

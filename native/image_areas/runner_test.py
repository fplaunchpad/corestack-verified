"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault. It takes up to about 2 GB of memory and 1 GB of the disk."""
import array, math, os, pathlib, random, resource, signal, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import made, model
from examples import E, M, T, both, groups, packed, rings, series
RUN = str(pathlib.Path(sys.argv[1]).resolve()) if len(sys.argv) > 1 else ''; bad = done = 0
def same(name, got, want):
    global bad, done
    done += 1
    if got != want:
        bad += 1; print('WRONG', name, repr(got)[:300], 'and not', repr(want)[:300], flush=True)
        if os.environ.get('FIRST'): sys.exit(1)
def run(*call, env={}, **more):
    """Exit code, standard output, and whether something is said. A run that does not end within ten minutes has the code -99."""
    try: r = subprocess.run([RUN, *map(str, call)], timeout=600, **({'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more), env=os.environ | env); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False
def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
OK, LOST = (0, b'done\n', False), (3, b'', True)
line = next(packed(l) for n, l, _ in E if n == '3, 4, 5'); right = model(next(l for n, l, _ in E if n == '3, 4, 5')).encode()

def main(t):
    i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); del text; r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    def ask(l): i.write_bytes(packed(l)); r = run(i, o); return r, o.read_bytes().decode()
    # {1 The model has the answers of the examples}
    for name, l, want in E: same(f'model, {name}', ' '.join(model(l).split('\n')[:-1]), want)
    # {1 Exact bytes}
    gives('an empty file', b'', b'1\n'); gives('a question', line, right); gives('text for a person', b'1 0 50000000 2 1 2\n', b'1\n'); gives('a byte order mark', b'\xef\xbb\xbf' + line, b'1\n')
    for k in range(1, 8): gives(f'{k} bytes', b'\1' * k, b'1\n'); gives(f'{k} bytes more', line + b'\0' * k, b'2\n'); gives(f'{k} bytes less', line[:-k], b'2\n')
    # Each byte at each place of a value and of a weight, against the same number read by Python.
    base = packed(groups([(7, 1)], [None], [[7]]))
    for j in range(8):
        for v in range(256):
            for place in (10, 12): b = bytearray(base); b[8 * place + j] = v; i.write_bytes(b); same(f'byte {v} at {j} of number {place}', (run(i, o), o.read_bytes().decode()), (OK, model(array.array('q', bytes(b)).tolist())))
    # {1 Files}
    i.write_bytes(line); o.write_bytes(b'x' * 100_000); same('a longer file from before', (run(i, o), o.read_bytes()), (OK, right)); same('IN is as it was', i.read_bytes(), line)
    same('one file for both', (run(i, i), i.read_bytes()), (OK, right)); same('a pipe to read', (run('/dev/stdin', o, input=line), o.read_bytes()), (OK, right))
    i.write_bytes(line); r = subprocess.run(f'"{RUN}" "{i}" /dev/stdout | cat', shell=True, capture_output=True); same('a pipe to write', r.stdout, right + b'done\n')
    for size in (0, 5, len(right) - 1): same(f'room for {size} bytes', run(i, o, preexec_fn=lambda: small(size)), LOST)
    same('room for all', (run(i, o, preexec_fn=lambda: small(len(right))), o.read_bytes()), (OK, right))
    for name in ('-', '--help', '.csv', 'a b.txt', "it's", 'in.json', '-o', '\u0061\u0308', '*', 'x' * 200):
        (t / name).write_bytes(line); r = subprocess.run([RUN, name, 'out'], cwd=t, capture_output=True, input=b''); same(f'IN named {name}', (r.returncode, r.stdout, o.read_bytes()), (0, b'done\n', right)); (t / name).unlink()
        r = subprocess.run([RUN, 'in', name], cwd=t, capture_output=True); same(f'OUT named {name}', (r.returncode, r.stdout, (t / name).exists() and (t / name).read_bytes()), (0, b'done\n', right)); (t / name).unlink()
    (t / 'real').write_bytes(b'old'); os.symlink(t / 'real', t / 'link'); os.link(t / 'real', t / 'second'); (t / 'real').chmod(0o640); run(i, t / 'link'); same('OUT is a link', ((t / 'link').is_symlink(), (t / 'real').read_bytes(), (t / 'second').read_bytes(), (t / 'real').stat().st_mode & 0o777), (True, right, right, 0o640))
    for mask in (0o022, 0o077, 0): (t / 'new').unlink(missing_ok=True); run(i, t / 'new', preexec_fn=lambda: os.umask(mask)); same(f'a new OUT, umask {mask:o}', (t / 'new').stat().st_mode & 0o777, 0o666 & ~mask)
    names = {p.name for p in t.iterdir()}; run(i, o); same('no other file is made', {p.name for p in t.iterdir()} - names, set())
    for call in ((), (i,), (i, o, 'more')): o.unlink(missing_ok=True); same(f'{len(call)} words', (run(*call)[::2], o.exists()), ((1, True), False))
    o.write_bytes(b'old'); same('no such file', (run(t / 'none', o), o.read_bytes()), (LOST, b'old')); same('a folder to read', (run(t, o), o.read_bytes()), (LOST, b'old')); same('a folder to write', run(i, t), LOST); same('no folder to write in', run(i, t / 'none' / 'out'), LOST)
    i.chmod(0); same('a file that may not be read', (run(i, o), o.read_bytes()), (LOST, b'old')); i.chmod(0o644); o.chmod(0o444); same('a file that may not be written', (run(i, o), o.read_bytes()), (LOST, b'old')); o.chmod(0o644)
    o.write_bytes(b''); same('an empty OUT stays when IN is not there', (run(t / 'none', o), o.exists() and o.read_bytes()), (LOST, b'')); o.unlink(); run(t / 'none', o); same('no OUT is made when IN is not there', o.exists(), False)
    # Settings of the caller, and another language.
    for env in ({'OCAMLRUNPARAM': 'v=0x400'}, {'OCAMLRUNPARAM': 'b'}, {'OCAMLRUNPARAM': 's=4k'}, {'LC_ALL': 'de_DE.UTF-8'}, {'LC_ALL': 'C'}, {'TZ': 'Asia/Kolkata'}, {'IN': 'x', 'OUT': 'y'}): r = run(i, o, env=env); same(f'with {env}', (r[:2], o.read_bytes()), (OK[:2], right))
    r = subprocess.run([RUN, i, o], env={}, capture_output=True); same('without settings', (r.returncode, r.stdout, o.read_bytes()), (0, b'done\n', right))
    # A pipe that nobody reads, with the signal for it as a shell leaves it: as OUT, as standard output, and as standard error.
    def gone(*l, which): r, w = os.pipe(); os.close(r); got = subprocess.run([RUN, *l], restore_signals=True, preexec_fn=lambda: (signal.signal(signal.SIGPIPE, signal.SIG_DFL), os.dup2(w, which)), pass_fds=(w,), stdout=None if which == 1 else subprocess.PIPE, stderr=None if which == 2 else subprocess.PIPE); os.close(w); return got.returncode
    o.write_bytes(b''); same('standard output is a pipe that is closed', (gone(i, o, which=1), o.read_bytes()), (3, right)); same('OUT is a pipe that is closed', gone(i, '/dev/stdout', which=1), 3); same('standard error is a pipe that is closed', (gone(t / 'none', o, which=2), gone(i, which=2)), (3, 1))
    # Standard error closed, full or not read, and standard output closed or full. The codes are the same.
    r, unread = os.pipe(); os.close(r); full = open(t / 'said', 'wb')
    for name, how in (('closed', dict(preexec_fn=lambda: os.close(2))), ('full', dict(stderr=full, preexec_fn=lambda: small(0))), ('not read', dict(stderr=unread, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False))):
        for what, call, code in (('no such file', (t / 'none', o), 3), ('a folder to write', (i, t), 3), ('four words', (i, o, i, o), 1)): same(f'standard error {name}, {what}', run(*call, **how)[:2], (code, b''))
    os.close(unread); full.close(); same('standard output closed', run(i, o, preexec_fn=lambda: os.close(1))[0], 3)
    with open(t / 'said', 'wb') as f: same('no room for done', run(i, o, stdout=f, preexec_fn=lambda: (f.seek(10 ** 6), small(10 ** 6)))[::2], (3, True))
    # A signal that ends the program is no success, and OUT is as it was: it waits for the end of a pipe here.
    o.write_bytes(b'old')
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGKILL, signal.SIGHUP):
        p = subprocess.Popen([RUN, '/dev/stdin', o], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE); p.stdin.write(line); p.stdin.flush(); time.sleep(.2); p.send_signal(s); p.wait(); same(f'ended by {s.name}', (p.returncode != 0, p.stdout.read(), o.read_bytes()), (True, b'', b'old')); p.stdin.close(); p.stdout.close(); p.stderr.close()
    # {1 Numbers that wrap round}  Each number of five questions with a power of two added or taken away.
    for name in ('6, lo = 0', '3 pixels, one weight each', '21', 'series: each image names the other map', 'both: 24'):
        base = next(l for n, l, _ in E if n == name)
        for j in range(len(base)):
            for v in {(base[j] + s * 2 ** k + 2 ** 63) % 2 ** 64 - 2 ** 63 for k in (8, 16, 31, 32, 61, 62, 63) for s in (1, -1)}: q = base[:j] + [v] + base[j + 1:]; same(f'{name}, number {j} is {v}', ask(q), (OK, model(q)))
    # {1 Made-up questions against model.py}
    r = random.Random(7); fine = {1: 0, 2: 0, 3: 0, 4: 0}; refused, codes, whys = set(), set(), set()
    for k in range(12_000):
        q = made(r); w = model(q); same(f'made up {k}: {q[:30]}', ask(q), (OK, w)); l = w.split('\n')[:-1]
        if l[0] != '0': refused.add(int(l[0]))
        else: fine[q[0]] += 1
        if l[0] == '0' and q[0] == 1: whys |= {int(v) for v in l[4 + 3 * q[2] + 1::5]}
        if l[0] == '0' and q[0] == 2: codes |= {'M' if v == '-' else min(int(v), 3) for v in l[1:]}
    same('questions with an answer', min(fine.values()) > 1000, True); same('refusals that were met', refused, {1, 2, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27}); same('reasons that were met', whys, {0, 1, 2, 3, 4}); same('codes that were met', codes, {0, 1, 2, 3, 'M'})
    # {1 Large inputs and small stacks}
    n = 200_000; r = random.Random(1); pixels = [(r.randrange(1, 10 ** 12), M if r.random() < .1 else r.randrange(256)) for _ in range(n)]; images = [[M if r.random() < .3 else r.randrange(-T, T + 1) for _ in range(n)] for _ in range(3)]
    q = groups(pixels, [None, [0], [*range(0, 256, 2)], [3, 3, 4]], images, lo=-T // 2, least=350_000, a=864, b=10 ** 7); gives('200,000 pixels', packed(q), model(q).encode()); gives('200,000 pixels on a small stack', packed(q), model(q).encode(), env={'OCAMLRUNPARAM': 'l=8k'})
    q = rings([(r.randrange(-2 * 10 ** 7, 2 * 10 ** 7), r.randrange(-2 * 10 ** 7, 2 * 10 ** 7), M if r.random() < .1 else r.randrange(12), M if r.random() < .1 else r.randrange(-50, 2000)) for _ in range(n)], R=29); gives('200,000 pixels around a point', packed(q), model(q).encode()); gives('200,000 pixels around a point, small stack', packed(q), model(q).encode(), env={'OCAMLRUNPARAM': 'l=8k'})
    spots = [(r.randrange(-2 * 10 ** 7, 2 * 10 ** 7), r.randrange(-2 * 10 ** 7, 2 * 10 ** 7), M if r.random() < .1 else r.randrange(12), M if r.random() < .1 else r.randrange(-50, 2000)) for _ in range(n)]
    for name, q in (('three maps of 200,000 pixels', series([w for w, _ in pixels], [None, [0], [*range(0, 256, 2)]], [[c for _, c in pixels], [r.randrange(3) for _ in range(n)], [0] * n], images, [3, 1, 2], unit=(1, 100_000), least=350_000)), ('200,000 pixels in groups of rings', both(spots, [w for w, _ in pixels], [None, [1], [*range(2, 30)], [0]], images, ring=dict(R=29), least=350_000))):
        gives(name, packed(q), model(q).encode()); gives(name + ', small stack', packed(q), model(q).encode(), env={'OCAMLRUNPARAM': 'l=8k'})
    q = groups([(1, 1)] * 5, [[k % 256] for k in range(300)], [[k] * 5 for k in range(1000)]); gives('300 groups in 1,000 images', packed(q), model(q).encode())
    # The largest n: 160 MB in, and 320 MB for the rings, with pixels that are not all alike. Every seventh pixel has the weight 3 and the class 5, and every fifth is far away.
    n = 10 ** 7; sevens = (n + 6) // 7; many = lambda f, k: array.array('q', [f(j) for j in range(k)]).tobytes(); cut = lambda b: b[:8 * n]
    W = n + 2 * sevens; share = lambda a, b: (2 * 10 ** 6 * a + b) // (2 * b)
    gives('10,000,000 pixels', packed([1, n, 2, 0, 0, 0, 0, 1, 1, 1, -1, 5]) + cut(many(lambda j: 1 if j % 7 else 3, 7) * sevens) + cut(many(lambda j: 6 if j % 7 else 5, 7) * sevens), f'0\n{n}\n{W}\n0\n{sevens}\n{3 * sevens}\n{share(3 * sevens, W)}\n{n}\n{W}\n1000000\n'.encode())
    five = ((10 ** 6, 0, 8, 999, '1'), (0, 15 * 10 ** 5, 9, 0, '2'), (10 ** 7, 0, 8, 0, '0'), (10 ** 6, 1, 8, M, '-'), (2 * 10 ** 6, 0, 11, -5, '3')); t0 = time.time()
    gives('10,000,000 pixels around a point', packed(rings([])[:1] + [n] + rings([])[2:]) + b''.join(packed([p[k] for p in five]) * (n // 5) for k in range(4)), b'0\n' + ''.join(p[4] + '\n' for p in five).encode() * (n // 5)); print(f'10,000,000 pixels around a point: {time.time() - t0:.0f} s with the test around it')
    # 1,000,000 pixels in 20 images, 176 MB. Image t has t + j % 4 at pixel j, and M at each fourth one when t is odd.
    n = 10 ** 6; body = b''.join(packed([M if t % 2 and j == 3 else t + j for j in range(4)]) * (n // 4) for t in range(20)); t0 = time.time()
    want = [f'0\n{n}\n{n}\n0\n{n}\n{n}\n1000000\n{n // 4}\n{n // 4}\n250000\n'] + [f'{t + 1}\n0\n{3 * n // 4}\n{3 * n // 4}\n750000\n' if t % 2 else f'{t + 2}\n0\n{n}\n{n}\n1000000\n' for t in range(20)] + [f'-\n3\n0\n0\n0\n' if t % 2 else f'{t + 3}\n0\n{n // 4}\n{n // 4}\n1000000\n' for t in range(20)]
    gives('1,000,000 pixels in 20 images', packed([1, n, 2, 20, -T, T, 0, 1, 1, -1, 1, 3]) + packed([1]) * n + packed([0, 1, 2, 3]) * (n // 4) + body, ''.join(want).encode()); print(f'1,000,000 pixels in 20 images: {time.time() - t0:.0f} s with the test around it')
    # 10,000,000 pixels around a point and in four groups, 480 MB. Of each five pixels one is in each of the rings 1, 2 and 3, one in none and one has no height. The weights are 1, and each fifth value is M.
    n = 10 ** 7; f = n // 5; t0 = time.time(); q = [4, *rings([])]; q[2] = n
    gives('10,000,000 pixels in groups of rings', packed(q) + b''.join(packed([p[k] for p in five]) * f for k in range(4)) + packed([1, n, 4, 1, -T, T, 0, 1, 1, -1, 1, 1, 2, 1, 2, 0, 3]) + packed([1]) * n + packed([10, 20, 30, 40, M]) * f,
        '\n'.join(map(str, [0, n, n, f, n, n, 10 ** 6, f, f, 200_000, f, f, 200_000, 2 * f, 2 * f, 400_000, 25, 0, 4 * f, 4 * f, 800_000, 10, 0, f, f, 10 ** 6, 20, 0, f, f, 10 ** 6, 30, 0, f, f, 500_000, ''])).encode()); print(f'10,000,000 pixels in groups of rings: {time.time() - t0:.0f} s with the test around it')
    i.unlink(); o.unlink()
    # The stack is full: code 3, and OUT and IN are as they were, also with standard error closed. The images of a group take some of it.
    q = packed(groups([(1, 1)], [None], [[k] for k in range(1000)])); i.write_bytes(q); o.write_bytes(b'old'); deep = {'OCAMLRUNPARAM': 'l=2k'}
    same('a full stack', (run(i, o, env=deep), o.read_bytes()), (LOST, b'old')); same('a full stack, one file for both', (run(i, i, env=deep), i.read_bytes() == q), (LOST, True)); same('a full stack, standard error closed', run(i, o, env=deep, preexec_fn=lambda: os.close(2))[:2], (3, b''))
if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='image_areas-') as t: main(pathlib.Path(t))
    print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

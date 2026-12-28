"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault."""
import os, pathlib, random, resource, signal, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import made, model
from examples import E
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0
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
OK, LOST = (0, b'done\n', False), (3, b'', True)
say = lambda q: ' '.join(map(str, q))
line, right = next((l.encode(), w.encode()) for n, l, w in E if n == '9, 1')

with tempfile.TemporaryDirectory(prefix='dry-weeks-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', b'4 0\r\n4 0\r\n', b'0 1\n0 1\n'); gives('a byte order mark', b'\xef\xbb\xbf4 0', b'1\n'); gives('other bytes', b'4\xc2\xa00\n\x00\n', b'1\n1\n'); gives('a minus at the end', b'4 0\n-', b'0 1\n1\n')
    # Each byte between two numbers, in place of the second, and at the end of a line.
    for v in range(256):
        c = bytes([v]); gap = v in (9, 13, 32); digit = 48 <= v <= 57
        gives(f'byte {v}', b'4' + c + b'0\n4 ' + c + b'\n4 0' + c, b'2\n2\n2\n2\n0 1\n' if v == 10 else (b'0 1\n2\n0 1\n' if gap else b'2\n%s\n%s\n' % ((b'0 1', b'0 1') if v == 48 else (b'2', b'2')) if digit else b'1\n1\n1\n'))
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
    # OUT is a name of a file, whatever it is. A reader that goes away is a failure: the program is told so, or it is stopped.
    i.write_bytes(line); r = subprocess.run([RUN, 'in', '-'], cwd=t, capture_output=True); same('OUT named -', (r.returncode, r.stdout, (t / '-').read_bytes() if (t / '-').exists() else None), (0, b'done\n', right + b'\n')); (t / '-').unlink(missing_ok=True)
    # OUT keeps its name, its links and who may read it. A new one gets what the settings of the user give.
    i.write_bytes(line); (t / 'real').write_bytes(b'old'); os.symlink(t / 'real', t / 'link'); os.link(t / 'real', t / 'second'); (t / 'real').chmod(0o640); run(i, t / 'link'); new = right + b'\n'
    same('OUT is a link', ((t / 'link').is_symlink(), (t / 'real').read_bytes(), (t / 'second').read_bytes(), (t / 'real').stat().st_mode & 0o777), (True, new, new, 0o640))
    for mask in (0o022, 0o077, 0): (t / 'new').unlink(missing_ok=True); run(i, t / 'new', preexec_fn=lambda: os.umask(mask)); same(f'a new OUT, umask {mask:o}', (t / 'new').stat().st_mode & 0o777, 0o666 & ~mask)
    names = {p.name for p in t.iterdir()}; run(i, o); same('no other file is made', {p.name for p in t.iterdir()} - names - {'out'}, set())
    i.write_bytes(many); os.mkfifo(t / 'pipe')
    for name, how, code in (('told', dict(preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False), 3), ('stopped', {}, -signal.SIGPIPE)):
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
    for n, env in ((6_000_000, {}), (3_000_000, {'OCAMLRUNPARAM': 'l=1k'})): gives(f'{n} empty lines, {env}', b'\n' * n, b'2\n' * n, env=env)
    gives('many seasons on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'})
    n = 10 ** 6; long = b'3 %d' % n + b' 1' * n; gives('a line of 1,000,000 numbers', long, b'30\n'); gives('1,000,000 blanks', b'4' + b' ' * n + b'0', b'0 1\n'); gives('20,000 zeros in front', b'4 ' + b'0' * 20_000, b'0 1\n')
    for size in ('l=64k', 'l=1k'): i.write_bytes(b'4 0\n' + long); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=64k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # A long line of an answer: every window counts and has a cause of its own.
    rain = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, -100_000), (1, 0, -100_000), (0, 1, -100_000), (1, 1, -100_000)]; full_season = say([5, 19, 1, 0, 1, 0, 22, 22, *(v for w in range(22) for v in (*rain[w % 7], (-1, 4000, 0, 4500)[w // 7], (0, 0, -1, 5001)[w // 7]))])
    want = model(full_season); same('22 different causes', (len(want), ' 22 22 22 ' in want), (423, True)); gives('an answer with 22 causes', full_season.encode(), want.encode() + b'\n')
    # More than 100,000,000 characters in, and out, and more than 10,000,000 lines. OUT is written when all lines are there, however many.
    gives('140,000,000 blanks', b'4' + b' ' * 140_000_000 + b'0', b'0 1\n'); gives('60,000,000 lines', b'\n' * 60_000_000, b'2\n' * 60_000_000)
    o.write_bytes(b'old'); i.write_bytes(b'\n' * 60_000_000 + long); same('60,000,000 lines and then a full stack', (run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}), o.stat().st_size), (LOST, 3))
    # Nothing wraps round: each number of three lines with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
    q = []
    for l in (line, b'6 1 1 0 0 0 0 0', b'2 1 0 0 2 7000 5000', b'4 1 100 3'):
        w = list(map(int, l.split())); q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in (32, 62, 63, 64, 128) for j in range(len(w)) for s in (1, -1)]
    gives('powers of two', '\n'.join(q).encode(), ''.join(model(l) + '\n' for l in q).encode())
    p = 10 ** 300; gives('a percent of 300 digits', say([4, 1, 333 * p, 10 * p]).encode() + b'\n' + say([4, 1, 333 * p + 1, 10 * p]).encode(), b'0 3\n0 2\n')
    # Many made-up questions of all kinds in one file, against model.py.
    for seed in range(5):
        r = random.Random(seed); q = [say(made(r)) for _ in range(10_000)]; w = [model(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
        got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
        same(f'made up, seed {seed}, kinds that are answered', {l[0] for l, v in zip(q, w) if v.split()[0] == '0'}, set('123456')); same(f'made up, seed {seed}, refusals of ten kinds', len({v for v in w if v.split()[0] != '0'}) >= 10, True)
        same(f'made up, seed {seed}, seasons with causes', sum(l[0] == '5' and len(v.split()) > 60 for l, v in zip(q, w)) > 500, True)
    # The same questions many times: a file of about 60 MB.
    gives('300,000 questions', ''.join(l + '\n' for l in q).encode() * 30, ''.join(l + '\n' for l in w).encode() * 30)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

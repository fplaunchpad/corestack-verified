"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault. BIG=1 adds the
questions with 10,000,000 lines in a layer and one more, which take more than 3 GB of memory; the others stay below 3 GB."""
import os, pathlib, random, re, resource, select, signal, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import M, ask, made, model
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
line, right = next((l.encode(), w.encode()) for n, l, w in E if n == '4.2')
# A short question and its answer: one row and its record, with the value 7. HEAD is what stands in front of the value.
HEAD = b'3 1 0 0 0 1 1 1 1 1 1 1'; Q, A = HEAD + b' 7', b'0 1 0 1 1000000 0 1 1 1000000 0 0 0 7 0'; ZERO = b'0 1 0 1 1000000 0 1 1 1000000 0 0 0 0 0'

with tempfile.TemporaryDirectory(prefix='village-records-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', Q + b'\r\n' + Q + b'\r\n', (A + b'\n') * 2); gives('a byte order mark', b'\xef\xbb\xbf' + Q, b'2\n'); gives('other bytes', HEAD + b'\xc2\xa07\n\x00\n', b'2\n2\n'); gives('a minus at the end', Q + b'\n' + HEAD + b' -', A + b'\n13\n')
    forms = [(b'-0', ZERO), (b'+0', b'13'), (b'007', A), (b'--1', b'13'), (b'1-', b'13'), (b'-', b'13'), (b'0x7', b'13'), (b'7.0', b'13'), (b'7,', b'13')]; gives('forms of a number', b''.join(HEAD + b' ' + f + b'\n' for f, _ in forms), b''.join(w + b'\n' for _, w in forms))
    # Each byte between two numbers, in place of the second, and at the end of a line. Bytes behind a digit are part of the word.
    for v in range(256):
        c = bytes([v]); text = HEAD + c + b'7\n' + HEAD + b' ' + c + b'\n' + Q + c; w = [model(l.decode('latin-1')) for l in text.split(b'\n')]; w = w[:-1] if text.endswith(b'\n') else w
        gives(f'byte {v}', text, ''.join(l + '\n' for l in w).encode())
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
    (t / '-').write_bytes(line); r = subprocess.run([RUN, '-', 'out'], cwd=t, capture_output=True, stdin=subprocess.DEVNULL); same('IN named -', (r.returncode, r.stdout, o.read_bytes()), (0, b'done\n', right + b'\n'))
    r = subprocess.run([RUN, '-', '-'], cwd=t, capture_output=True, stdin=subprocess.DEVNULL); same('both named -', (r.returncode, r.stdout, (t / '-').read_bytes()), (0, b'done\n', right + b'\n')); (t / '-').unlink()
    # The name of a file says nothing of what is in it. A line has numbers with blanks between them, whatever other signs stand between those of the next lines.
    others = line + b'\n' + b''.join(line.replace(b' ', c) + b'\n' for c in (b',', b';', b'|', b':', b'"', b', ', b' ,', b'\xc2\xa0', b'\t', b'  ')) + b'# ' + line + b'\n' + line + b'\n'; w = (right + b'\n') + b'2\n' * 8 + (right + b'\n') * 2 + b'2\n' + right + b'\n'
    ends = ('.csv', '.CSV', '.tsv', '.tab', '.txt', '.dat', '.in', '.out', '.json', '.geojson', '.xml', '.gz', '.zip', '.bin', '.log', '.tmp', '.bak', '.part', '.md', '.ml', '.', '~', ' ', '.csv.txt')
    for name in (*(f'd{e}' for e in ends), '.csv', 'csv', 'a b', '--help', '-v', '--', '-i', 'a,b', 'stdin', 'null', 'test', 'debug', '\u0917\u093e\u0935', 'x' * 200, '$HOME', '%d', "a'b"):
        (t / 'names').mkdir(exist_ok=True); p = t / 'names'; (p / name).write_bytes(others); i.write_bytes(others)
        r = subprocess.run([RUN, name, '../out'], cwd=p, capture_output=True); same(f'IN named {name}', (r.returncode, r.stdout, o.read_bytes()), (0, b'done\n', w)); (p / name).unlink(); r = subprocess.run([RUN, '../in', name], cwd=p, capture_output=True); same(f'OUT named {name}', (r.returncode, r.stdout, (p / name).read_bytes() if (p / name).exists() else None), (0, b'done\n', w)); (p / name).unlink(missing_ok=True)
    # Settings of the caller: none, those of another place, and each word that stands in the program as a text of its own, as the name of a setting that names
    # another file or says yes or no. Those that the system and the runtime of OCaml know are left out.
    words = {v.decode() for v in re.findall(rb'(?<![!-~])[A-Za-z_][A-Za-z0-9_]{1,40}(?![!-~])', pathlib.Path(RUN).read_bytes())}; words = {v for v in words if not re.match('_*(DYLD|LD_|Malloc|caml|OCAML|CAML)', v, re.I)} | {'IN', 'OUT', 'INPUT', 'OUTPUT', 'DEBUG', 'VERBOSE', 'HOME', 'USER', 'PWD', 'TMPDIR', 'LANG'}
    (t / 'names/x').write_bytes(HEAD + b' 9\n'); (t / 'names/1').write_bytes(HEAD + b' 8\n'); (t / 'names/0').write_bytes(b'')
    for name, env in (('none', {}), ('another language', {'LANG': 'de_DE.UTF-8', 'LC_ALL': 'hi_IN.UTF-8', 'TZ': 'Asia/Kolkata'}), *((f'{len(words)} words are {v}', dict.fromkeys(words, v)) for v in ('x', '1', '0', ''))):
        o.unlink(missing_ok=True); r = subprocess.run([RUN, i, o], cwd=t / 'names', capture_output=True, env=env); same(f'settings: {name}', (r.returncode, r.stdout, o.read_bytes() if o.exists() else None, {p.name for p in (t / 'names').iterdir()}), (0, b'done\n', w, {'x', '1', '0'}))
    # OUT keeps its name, its links and who may read it. A new one gets what the settings of the user give.
    i.write_bytes(line); (t / 'real').write_bytes(b'old'); os.symlink(t / 'real', t / 'link'); os.link(t / 'real', t / 'second'); (t / 'real').chmod(0o640); run(i, t / 'link'); new = right + b'\n'
    same('OUT is a link', ((t / 'link').is_symlink(), (t / 'real').read_bytes(), (t / 'second').read_bytes(), (t / 'real').stat().st_mode & 0o777), (True, new, new, 0o640))
    for mask in (0o022, 0o077, 0): (t / 'new').unlink(missing_ok=True); run(i, t / 'new', preexec_fn=lambda: os.umask(mask)); same(f'a new OUT, umask {mask:o}', (t / 'new').stat().st_mode & 0o777, 0o666 & ~mask)
    names = {p.name for p in t.iterdir()}; run(i, o); same('no other file is made', {p.name for p in t.iterdir()} - names - {'out'}, set())
    i.write_bytes(many); os.mkfifo(t / 'pipe')
    for name, how, code in (('told', dict(preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False), 3), ('not told', {}, 3)):
        # The reader does not wait for a writer: a program that makes OUT anew never opens this pipe.
        f = os.open(t / 'pipe', os.O_RDONLY | os.O_NONBLOCK); p = subprocess.Popen([RUN, i, t / 'pipe'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, **how); came = select.select([f], [], [], 60)[0]; os.close(f)
        if not came: p.kill()
        said = p.communicate(timeout=120)[0]; same(f'a reader that goes away, {name}', (p.returncode, said), (code, b''))
    # A signal to stop: the code is never 0, and OUT is as it was. The program waits for IN, a pipe, when the signal comes. A run in the background hands on that
    # SIGINT or SIGHUP is ignored, so each is set back first.
    (t / 'pipe').unlink(missing_ok=True); os.mkfifo(t / 'wait'); o.write_bytes(b'old')
    for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
        p = subprocess.Popen([RUN, t / 'wait', o], stdout=subprocess.PIPE, stderr=subprocess.PIPE, preexec_fn=lambda: signal.signal(sig, signal.SIG_DFL)); f = None; end = time.time() + 60
        while f is None and time.time() < end:
            try: f = os.open(t / 'wait', os.O_WRONLY | os.O_NONBLOCK)
            except OSError: time.sleep(.01)
        if f is None: p.kill()
        else: os.write(f, line)
        time.sleep(.2); p.send_signal(sig)
        try: said = p.communicate(timeout=60)[0]
        except subprocess.TimeoutExpired: p.kill(); said = p.communicate()[0]
        f is None or os.close(f); same(f'stopped by {sig.name}', (p.returncode, said, o.read_bytes()), (-sig, b'', b'old'))
    # Out of memory: a file of 2^50 bytes that takes no room on the disk, for which the system has no memory. The runtime of OCaml stops the program itself.
    with open(t / 'huge', 'wb') as f: f.truncate(2 ** 50)
    same('no memory for IN', (run(t / 'huge', o), o.read_bytes()), ((-signal.SIGABRT, b'', True), b'old')); (t / 'huge').unlink()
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
    gives('many questions on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'})
    n = 10 ** 6; long = b'3 0 0 0 0 1 %d' % n + b' 5' * n + b' 0'; gives('a line of 1,000,000 numbers, and as long an answer', long, b'0 %d 0 0 -1000000000000 1 1 0 -1000000000000 1 0' % n + b' 1' * n + b'\n'); gives('1,000,000 blanks', HEAD + b' ' * n + b'7', A + b'\n'); gives('20,000 zeros in front', HEAD + b' ' + b'0' * 20_000 + b'7', A + b'\n')
    for size in ('l=64k', 'l=1k'): i.write_bytes(Q + b'\n' + long); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=64k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # {1 A tehsil, a state, and 100,000 records}  Each village is asked for, with a line of its own, in a mixed order and in the order of the numbers. The
    # numbers of the villages are far from each other, or the first ones.
    def animals(n, how):
        r = random.Random(n); keys = r.sample(range(1, 10 ** 9), n) if how else list(range(1, n + 1)); lines = [[k, *range(j, j + 10)] for j, k in enumerate(keys)]; asked = sorted(keys) if how else keys
        at = {k: j for j, k in enumerate(keys)}; five = lambda j: [v for i in range(5) for v in (2 * j + 4 * i + 1, 0)]
        return say([4, 0, 0, 0, 0, 1, n, *asked, 1, n, *(v for l in lines for v in l)]), say([0, *(v for k in asked for j in [at[k]] for v in (*five(j), 4 * j + 6, 0, 6 * j + 39, 0, 10 * j + 45, 0, 10))])
    for n, how in ((300, True), (10_000, True), (100_000, True), (100_000, False)): q, w = animals(n, how); gives(f'{n} villages, mixed: {how}', q.encode(), w.encode() + b'\n')
    q, w = animals(20_000, True); gives('five times 20,000 villages', (q.encode() + b'\n') * 5, (w.encode() + b'\n') * 5)
    n = 100_000; r = random.Random(1); keys = r.sample(range(1, 10 ** 9), n); group = lambda: r.randrange(1, 10 ** 9)
    for name, q in ((f'{n} records', ask(3, [2], [[r.choice(keys)] for _ in keys], [[k, k, M] for k in keys])), (f'{n} rows, each in a group of its own', ask(6, [0, 1, 1], [[k, group()] for k in keys], [[k, 5, 6, 7, 1] for k in keys])), (f'{n} rows in 30 groups', ask(6, [0, 1, 1], [[r.choice(keys), r.randrange(1, 31)] for k in keys], [[k, k % 99, 6, k % 7, 1] for k in keys])),
                    (f'{n} watersheds', ask(7, [n, 3, 40], [[w, w % 90, w % 77] for w in range(1, n + 1)], [[w, w % 4] for w in range(1, n + 1)])), (f'{n} names', ask(52, [], [[1, *map(ord, f'name {i}')] for i in range(100)], [[1, *map(ord, f'Name-{r.randrange(103)}')] for _ in keys]))): q = say(q); gives(name, q.encode(), model(q).encode() + b'\n')
    if os.environ.get('BIG'):
        n = 10 ** 7
        for name, front, back in (('rows', '3 0 0 0 0 1', ' 0'), ('watersheds', '7 1 0 0 0 0 1', '')):
            line_ = ' 5' if name == 'rows' else ' 5 1'; gives(f'{n + 1} {name}', (f'{front} {n + 1}' + line_ * (n + 1) + back).encode(), b'12\n')
    # More than 100,000,000 characters in, and out, and more than 10,000,000 lines. OUT is written when all lines are there, however many.
    gives('140,000,000 blanks', HEAD + b' ' * 140_000_000 + b'7', A + b'\n'); gives('300,000,000 blanks', HEAD + b' ' * 300_000_000 + b'7', A + b'\n'); gives('130,000,000 lines', b'\n' * 130_000_000, b'2\n' * 130_000_000)
    o.write_bytes(b'old'); i.write_bytes(b'\n' * 60_000_000 + long); same('60,000,000 lines and then a full stack', (run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}), o.stat().st_size), (LOST, 3))
    # Nothing wraps round: each number of a question with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
    q = []
    for name in ('3.2', '4.1', '5.1', '5.6', '6.1 people, 0 1', '7.1', '8.1'):
        w = [int(v) for v in next(l for n, l, _ in E if n == name).split()]; q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in (32, 62, 63, 64, 128) for j in range(len(w)) for s in (1, -1)]
    gives('powers of two', '\n'.join(q).encode(), ''.join(model(l) + '\n' for l in q).encode())
    p = 10 ** 300; gives('a value of 300 digits', say(ask(8, [0], [[p]])).encode() + b'\n' + say(ask(52, [], [[1, p, -p]], [[1, p, -p]])).encode(), b'13\n0 1 0 1 0 0 0\n')
    edges = [e for k in (12, 15, 18) for e in (10 ** k - 1, 10 ** k, 10 ** k + 1) if e <= 10 ** 18] + [2 ** 59, 2 ** 53 + 1]; edges += [-e for e in edges]; q = say(ask(3, [1], [[k] for k in range(1, len(edges) + 1)], [[k, e] for k, e in enumerate(edges, 1)])); gives('where numbers are written in another way', q.encode(), model(q).encode() + b'\n')
    # Many made-up questions of all kinds in one file, against model.py.
    for seed in range(5):
        r = random.Random(seed); q = [say(made(r)) for _ in range(10_000)]; w = [model(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
        got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
        kinds = {}
        for l, v in zip(q, w): kinds.setdefault(v.split()[0], {}).setdefault(l.split()[0] if l else '', 0); kinds[v.split()[0]][l.split()[0] if l else ''] += 1
        same(f'made up, seed {seed}, each kind is answered', [k for k in (3, 4, 51, 52, 6, 7, 8) if kinds['0'].get(str(k), 0) < 300], []); same(f'made up, seed {seed}, each reason', {'2', '11', '12', '13'} - set(kinds), set())
    # The same questions many times: a large file.
    gives('300,000 questions', ''.join(l + '\n' for l in q).encode() * 30, ''.join(l + '\n' for l in w).encode() * 30)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

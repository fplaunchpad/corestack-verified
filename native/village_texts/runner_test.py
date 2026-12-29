"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault. BIG=1 adds the
questions with one line more than 10,000,000 in a table, which take more than 3 GB of memory; the others stay below 3 GB."""
import datetime, os, pathlib, random, re, resource, select, signal, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from model import M, ask, made, model
from examples import E, W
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
# A short question and its answer: an area of 7 square metres. HEAD is what stands in front of the 7, and TAIL behind it.
HEAD = b'14 0 0 0 0 0 1 1'; TAIL = b' 0 0'; Q, A = HEAD + b' 7' + TAIL, b'0 17 0 0 0'; ZERO = b'0 0 0 0 0'

with tempfile.TemporaryDirectory(prefix='village-texts-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', Q + b'\r\n' + Q + b'\r\n', (A + b'\n') * 2); gives('a byte order mark', b'\xef\xbb\xbf' + Q, b'2\n'); gives('other bytes', HEAD + b'\xc2\xa07' + TAIL + b'\n\x00\n', b'2\n2\n'); gives('a minus at the end', Q + b'\n' + HEAD + b' -' + TAIL, A + b'\n13\n')
    forms = [(b'-0', ZERO), (b'+0', b'13'), (b'007', A), (b'--1', b'13'), (b'1-', b'13'), (b'-', b'13'), (b'0x7', b'13'), (b'7.0', b'13'), (b'7,', b'13')]; gives('forms of a number', b''.join(HEAD + b' ' + f + TAIL + b'\n' for f, _ in forms), b''.join(w + b'\n' for _, w in forms))
    # Each byte between two numbers, in place of the second, and at the end of a line. Bytes behind a digit are part of the word.
    for v in range(256):
        c = bytes([v]); text = HEAD + c + b'7' + TAIL + b'\n' + HEAD + b' ' + c + TAIL + b'\n' + Q + c; w = [model(l.decode('latin-1')) for l in text.split(b'\n')]; w = w[:-1] if text.endswith(b'\n') else w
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
    (t / 'names/x').write_bytes(HEAD + b' 9' + TAIL + b'\n'); (t / 'names/1').write_bytes(HEAD + b' 8' + TAIL + b'\n'); (t / 'names/0').write_bytes(b'')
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
    n = 10 ** 6; long = b'14 0 0 0 0 0 1 %d' % n + b' 5 9999' * (n // 2) + TAIL; gives('a line of 1,000,000 numbers, and a longer answer', long, b'0' + b' 12 0 0 0 24708 0 1 0' * (n // 2) + b'\n'); gives('1,000,000 blanks', HEAD + b' ' * n + b'7' + TAIL, A + b'\n'); gives('20,000 zeros in front', HEAD + b' ' + b'0' * 20_000 + b'7' + TAIL, A + b'\n')
    for size in ('l=64k', 'l=1k'): i.write_bytes(Q + b'\n' + long); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=64k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # {1 A tehsil, a state, and 100,000 records}  The keys are far from each other and in a mixed order, or the first numbers. In some questions few keys
    # have many lines each, one behind the other or by turns, on both sides.
    n = 100_000; r = random.Random(1); keys = r.sample(range(1, 10 ** 9), n); word = lambda: ''.join(r.choice('aAbB -_\u00e9') for _ in range(6)); few = lambda k: 1 + k % 3
    fit = lambda k: [100 + k % 901, k % 50, k % 47]; census = [[k, *fit(k)] for k in keys]; parts = [range(1 + k * n // 5000, 1 + (k + 1) * n // 5000) for k in range(5000)]; day = datetime.date(1900, 1, 1); periods = []
    for k in range(10_000): long_ = 1 + r.randrange(6); periods.append([day.year, day.month, day.day, long_, M if k % 97 == 5 else k % 4001 - 2000]); day += datetime.timedelta(long_ + k % 2)
    large = [(f'{n} villages of a state', ask(5, [1700, 3300, 0, 0], [[k] for k in sorted(keys)], census)), ('the first numbers', ask(5, [1700, 3300, 1, 0], [[k] for k in range(1, n + 1)], [[k, *fit(k)] for k in range(1, n + 1)])),
             ('three villages by turns, all alike', ask(5, [1700, 3300, 1, 0], [[few(k)] for k in range(n)], [[few(k), 100, 20, 30 + few(k)] for k in range(n)])), ('one village, and the last line differs', ask(5, [1700, 3300, 1, 1], [[7]] * n, [[7, 100, 20, 30]] * (n - 1) + [[7, 100, 20, 31]])),
             (f'{n} villages in 5,000 lists', ask(6, [5000, 1], [[k] for k in keys], [[w, [keys[v - 1] for v in p]] for w, p in enumerate(parts, 1)], [[w, w % 2] for w in range(1, 5001) if w % 11])), ('one village in 100,000 lists', ask(6, [n, 0], [[5], [6]], [[w, [5, w + 9]] for w in range(1, n + 1)], [[w, int(w == n)] for w in range(1, n + 1)])),
             ('three lists by turns, the same each time', ask(6, [3, 1], [[k] for k in range(1, 2001)], [[few(k), [*range(few(k), 60, 3)]] for k in range(n // 10)], [[few(k), few(k) % 2] for k in range(n)])), (f'one list of {n} villages', ask(6, [1, 0], [[k] for k in sorted(keys)], [[1, keys]], [[1, 1]])),
             (f'{n} records with mixed names', ask(10, [], [[word(), word()] for _ in keys])), (f'{n} records with one name', ask(10, [], [[None if k == 9 else 'a', 'b'] for k in range(n)])), (f'{n} names from last to first', ask(10, [], [[f'{n - k:06}', None] for k in range(n)])),
             (f'{n} lines of patterns', ask(12, [1000], [[r.choice(keys), k % 2, [1 + k % 1000, 1 + k * k % 1000]] for k in range(n)])), ('three patterns by turns', ask(12, [3], [[few(k), 1, [few(k), few(k)]] for k in range(n)])), (f'one pattern in {n} watersheds', ask(12, [n], [[7, 1, [*range(n, 0, -1)]]])),
             *((f'10,000 periods in 100 years, {put} {take}', ask(4, [1900, 1999, put, take, 1], periods)) for put in (0, 1) for take in (0, 1)), (f'{n} stamps', ask(3, [], [[r.choice(('5-7-2019', '2020-02-29T1', '1-JAN-21', ' 2019/1/1 ', None, '31-4-2020')), r.choice(('Plantation', 'others hh, community', 'x'))] for _ in keys])),
             (f'{n} names of a level', ask(8, [2, 40, 60, 0], [[M if k % 9 == 0 else k % 101, r.choice((' High', 'low_', 'MEDIUM', 'no-data', 'x', None))] for k in range(n)])), ('1,000 shares', ask(11, [5], [[k * 7919 % 1009] for k in range(1000)]))]
    for name, q in large: q = say(q); at = time.time(); gives(name, q.encode(), model(q).encode() + b'\n'); took = time.time() - at; same(f'{name}: within 20 s', took < 20, True); os.environ.get('TIMES') and print(f'{took:6.2f} s {name}')
    q = say(large[0][1]); w = model(q); gives('five times a state', (q.encode() + b'\n') * 5, (w.encode() + b'\n') * 5)
    if os.environ.get('BIG'):
        n = 10 ** 7
        for name, front, line_, back in (('rows', '5 1 1 0 0 0 1', ' 5', ' 0 0'), ('lines of the census', '5 1 1 0 0 0 1 0 1', ' 5 1 1 1', ' 0'), ('schools', '9 0 0 0 0 0 1', ' 5 1', ' 0 0')): gives(f'{n + 1} {name}', (f'{front} {n + 1}' + line_ * (n + 1) + back).encode(), b'12\n')
    # More than 100,000,000 characters in, and out, and more than 10,000,000 lines. OUT is written when all lines are there, however many.
    gives('140,000,000 blanks', HEAD + b' ' * 140_000_000 + b'7' + TAIL, A + b'\n'); gives('300,000,000 blanks', HEAD + b' ' * 300_000_000 + b'7' + TAIL, A + b'\n'); gives('130,000,000 lines', b'\n' * 130_000_000, b'2\n' * 130_000_000)
    o.write_bytes(b'old'); i.write_bytes(b'\n' * 60_000_000 + long); same('60,000,000 lines and then a full stack', (run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}), o.stat().st_size), (LOST, 3))
    # Nothing wraps round: each number of a question with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
    q = []
    for name in ('3.2', '4.2', '5.1 both', '6.1', '7.1', '8.1', '9.1', '10.1', '11.1', '12.1', '13.1', '14.1', '15.1 later'):
        w = [int(v) for v in next(l for n, l, _ in E if n == name).split()]; q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in (32, 62, 63, 64, 128) for j in range(len(w)) for s in (1, -1)]
    gives('powers of two', '\n'.join(q).encode(), ''.join(model(l) + '\n' for l in q).encode())
    p = 10 ** 300; gives('a value of 300 digits', (say(ask(14, [], [[p]])) + '\n' + say(ask(6, [1, 0], [[5]], [[p, [5]]], [[1, 1]])) + '\n' + say(ask(6, [1, 0], [[5]], [[1, [5, p, -p]]], [[1, 1]]))).encode(), f'13\n0 0 0 1 1 {M} 5 0 0\n0 1 0 0 0 1 0 1 1\n'.encode())
    edges = [e for k in (3, 6, 9) for e in (10 ** k - 1, 10 ** k, 10 ** k + 1) if e <= 10 ** 9] + [2 ** 29, 2 ** 24 + 1]; q = say(ask(4, [1990, 2000, 0, 1, 0], [[1990 + k // 2, 11 if k % 2 else 7, 1, 5, e * (1, -1)[k // 11]] for k, e in enumerate(edges * 2)])); gives('where numbers are written in another way', q.encode(), model(q).encode() + b'\n')
    # Digits are read 15 at a time: numbers of each length around that, with zeros in front or behind, and a key of a list beside the same key and beside one that
    # differs in one digit. A number of many digits is read within seconds.
    q = [say(ask(14, [], [[W('0' * k + v)], [W('-' + '0' * k)]])) for k in range(64) for v in ('7', '99999999999', '100000000001')] + [say(ask(14, [], [[10 ** k]])) for k in range(64)]
    for k in range(1, 64): a = int('1234567890' * 7) % 10 ** k + 10 ** k; q += [say(ask(6, [1, 1], [[5]], [[1, [5, a]], [1, [5, a + d * 10 ** j]]], [[1, 1]])) for j in {0, k // 2, k} for d in (0, 1)]
    gives('numbers of all lengths', '\n'.join(q).encode(), ''.join(model(l) + '\n' for l in q).encode())
    for v, w in ((b'0' * 400_000 + b'7', A), (b'9' * 400_000, b'13')): at = time.time(); gives('a number of 400,000 digits', HEAD + b' ' + v + TAIL, w + b'\n'); same('and within 20 s', time.time() - at < 20, True)
    # Many made-up questions of all kinds in one file, against model.py.
    for seed in range(5):
        r = random.Random(seed); q = [say(made(r)) for _ in range(10_000)]; w = [model(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
        got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
        kinds = {}
        for l, v in zip(q, w): kinds.setdefault(v.split()[0], {}).setdefault(l.split()[0] if l else '', 0); kinds[v.split()[0]][l.split()[0] if l else ''] += 1
        same(f'made up, seed {seed}, each kind is answered', [k for k in range(3, 16) if kinds['0'].get(str(k), 0) < 300], []); same(f'made up, seed {seed}, each reason', {'2', '11', '12', '13'} - set(kinds), set())
    # The same questions many times: a large file.
    gives('300,000 questions', ''.join(l + '\n' for l in q).encode() * 30, ''.join(l + '\n' for l in w).encode() * 30)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault. BIG=1 adds the
questions with 10,000,000 lines in a layer and one more, which take more than 3 GB of memory; the others stay below that."""
import os, pathlib, random, re, resource, select, signal, subprocess, sys, tempfile, time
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
line, right = next((l.encode(), w.encode()) for n, l, w in E if n == '5.1')
# A short question and its answer, and one with a line of 1,000,000 numbers.
Q, A = b'6 0 0', b'0 0 0'

with tempfile.TemporaryDirectory(prefix='village-indicators-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', Q + b'\r\n' + Q + b'\r\n', (A + b'\n') * 2); gives('a byte order mark', b'\xef\xbb\xbf' + Q, b'2\n'); gives('other bytes', b'6\xc2\xa00 0\n\x00\n', b'2\n2\n'); gives('a minus at the end', Q + b'\n4 0 1 -', A + b'\n2\n')
    # The word for S, with an absent layer: 2 S + 6 numbers behind the 0, or Argument when it is no whole number.
    forms = {'-0': 0, '+0': None, '007': 7, '--1': None, '1-': None, '-': None, '0x7': None, '7.0': None, '7,': None, '-1': None, '1_0': None, '1e1': None}
    gives('forms of a number', ''.join(f'4 {w} 1 0\n' for w in forms).encode(), ''.join(('11' if v is None else '0' + ' -1000000000000 1' * (v + 3)) + '\n' for v in forms.values()).encode())
    # Each byte between two numbers, in place of the second, and at the end of a line. Bytes behind a digit are part of the word.
    for v in range(256):
        c = bytes([v]); text = b'6 0' + c + b'0\n4 ' + c + b' 1 0\n6 0 0' + c; w = [model(l.decode('latin-1')) for l in text.split(b'\n')]; w = w[:-1] if text.endswith(b'\n') else w
        gives(f'byte {v}', text, ''.join(l + '\n' for l in w).encode())
    # {1 Whole blocks, and a last line of blanks}
    for n in (4096, 65_536, 131_072, 2 ** 20): gives(f'{n} line feeds', b'\n' * n, b'2\n' * n); gives(f'{n} characters, a question last', b'\n' * (n - len(Q)) + Q, b'2\n' * (n - len(Q)) + A + b'\n')
    for c in (b' ', b'\t', b'\r', b' \r'): gives(f'a last line of {c}', Q + b'\n' + c, A + b'\n2\n')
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
    # The name of a file says nothing of what is in it. A line has numbers with blanks between them, whatever other signs stand between those of the next lines.
    others = line + b'\n' + b''.join(line.replace(b' ', c) + b'\n' for c in (b',', b';', b'|', b':', b'"', b', ', b' ,', b'\xc2\xa0', b'\t', b'  ')) + b'# ' + line + b'\n' + line + b'\n'; w = b''.join(model(l.decode()).encode() + b'\n' for l in others[:-1].split(b'\n')); same('other signs between the numbers', w.count(right + b'\n'), 4)
    ends = ('.csv', '.CSV', '.tsv', '.tab', '.txt', '.dat', '.in', '.out', '.json', '.geojson', '.xml', '.gz', '.zip', '.bin', '.log', '.tmp', '.bak', '.part', '.md', '.ml', '.', '~', ' ', '.csv.txt')
    for name in (*(f'd{e}' for e in ends), '.csv', 'csv', 'a b', '--help', '-v', '--', '-i', 'a,b', 'stdin', 'null', 'test', 'debug', '\u0917\u093e\u0935', 'x' * 200, '$HOME', '%d', "a'b"):
        (t / 'names').mkdir(exist_ok=True); p = t / 'names'; (p / name).write_bytes(others); i.write_bytes(others)
        r = subprocess.run([RUN, name, '../out'], cwd=p, capture_output=True); same(f'IN named {name}', (r.returncode, r.stdout, o.read_bytes()), (0, b'done\n', w)); (p / name).unlink(); r = subprocess.run([RUN, '../in', name], cwd=p, capture_output=True); same(f'OUT named {name}', (r.returncode, r.stdout, (p / name).read_bytes() if (p / name).exists() else None), (0, b'done\n', w)); (p / name).unlink(missing_ok=True)
    # Settings of the caller: none, those of another place, and each word that stands in the program as a text of its own, as the name of a setting that names
    # another file or says yes or no. Those that the system and the runtime of OCaml know are left out.
    words = {v.decode() for v in re.findall(rb'(?<![!-~])[A-Za-z_][A-Za-z0-9_]{1,40}(?![!-~])', pathlib.Path(RUN).read_bytes())}; words = {v for v in words if not re.match('_*(DYLD|LD_|Malloc|caml|OCAML|CAML)', v, re.I)} | {'IN', 'OUT', 'INPUT', 'OUTPUT', 'DEBUG', 'VERBOSE', 'HOME', 'USER', 'PWD', 'TMPDIR', 'LANG'}
    (t / 'names/x').write_bytes(b'6 1 0 0\n'); (t / 'names/1').write_bytes(b'6 1 5 0\n'); (t / 'names/0').write_bytes(b'')
    for name, env in (('none', {}), ('another language', {'LANG': 'de_DE.UTF-8', 'LC_ALL': 'hi_IN.UTF-8', 'TZ': 'Asia/Kolkata'}), *((f'{len(words)} words are {v}', dict.fromkeys(words, v)) for v in ('x', '1', '0', ''))):
        o.unlink(missing_ok=True); r = subprocess.run([RUN, i, o], cwd=t / 'names', capture_output=True, env=env); same(f'settings: {name}', (r.returncode, r.stdout, o.read_bytes() if o.exists() else None, {p.name for p in (t / 'names').iterdir()}), (0, b'done\n', w, {'x', '1', '0'}))
    # {1 Large inputs and small stacks}
    for n, env in ((6_000_000, {}), (3_000_000, {'OCAMLRUNPARAM': 'l=1k'})): gives(f'{n} empty lines, {env}', b'\n' * n, b'2\n' * n, env=env)
    gives('many questions on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'})
    n = 10 ** 6; long = b'6 %d ' % n + say(range(1, n + 1)).encode() + b' 0'; gives('a line of 1,000,000 numbers, and a longer answer', long, b'0 0 0' + ''.join(f' 3 {v} -1000000000000' for v in range(1, n + 1)).encode() + b'\n'); gives('1,000,000 blanks', b'6 0' + b' ' * n + b'0', A + b'\n'); gives('20,000 zeros in front', b'6 0 ' + b'0' * 20_000, A + b'\n')
    for size in ('l=64k', 'l=1k'): i.write_bytes(Q + b'\n' + long); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=64k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # {1 A tehsil and all India}  The lines stand in a mixed order and in the order of the numbers.
    def shuffled(w, how): keys = list(range(1, w + 1)); how and random.Random(w).shuffle(keys); return keys
    # Watershed k has the villages k and k + 1, and village k the distances k.
    def lists(w, how):
        keys = shuffled(w, how); l = shuffled(w + 1, how); return say([3, 0, 1, 0, w, w, *range(1, w + 1), 1, w, *(v for k in keys for v in (k, 2, k, k + 1)), 1, w + 1, *(v for k in l for v in (k, k, k, k, k)), 1, w + 1, *(v for k in l for v in (k, k, 1)), 0])
    nearby = lambda w: say([0, *(v for k in range(1, w + 1) for v in (k + 1, 0, 2, 2, k + 1, 0, 2, 2, 3 * k + 4, 0, 2, 2, -10 ** 12, 1, 0, 2))])
    # The mean of the heights 1 to w is (w + 1) / 2, for an odd w.
    heights = lambda w, how: say([5, 0, 1, w, 1, w, *(v for k in shuffled(w, how) for v in (k, 0, k, k)), 1, w, *(v for k in shuffled(w, how) for v in (k, 5))])
    against = lambda w: say([0, (w + 1) // 2, 0, w, w, *(v for k in range(1, w + 1) for v in (k, 0, k - (w + 1) // 2, 0))])
    for w, how in ((4_999, True), (99_999, True), (99_999, False)): gives(f'the villages of {w} watersheds, mixed: {how}', lists(w, how).encode(), nearby(w).encode() + b'\n'); gives(f'the heights of {w} watersheds, mixed: {how}', heights(w, how).encode(), against(w).encode() + b'\n')
    w = 100_000; gives('mines in 100,000 watersheds', say([4, 1000, w, 1, w, *(v for k in shuffled(w, True) for v in (k, 1, 1 + k % 1000))]).encode(), say([0, *[1, 0, 1, 0] * w, *[100, 0] * 1000, 0, 0]).encode() + b'\n')
    # The villages 1 to 100,000 are ours, and three in a row have one panchayat. The source has 650,000 villages.
    n = 650_000; w = 100_000; rows = sorted((v // 3 + 1, v) for v in range(1, n + 1) if v // 3 <= w // 3); gives('650,000 lines of a source', say([6, w, *range(1, w + 1), n, *(x for v in shuffled(n, True) for x in (v, v // 3 + 1))]).encode(), say([0, 0, 0, *(x for g, v in rows for x in (1 + (v > w), v, g))]).encode() + b'\n')
    gives('1,000 villages in each of 1,000 watersheds', say([3, 0, 1, 1, 1000, 1000, *range(1, 1001), 1, 1000, *(v for k in range(1, 1001) for v in (k, 1000, *range(k, k + 1000))), 0, 0, 1, 1999, *(v for k in range(1, 2000) for v in (k, k))]).encode(), say([0, *(v for k in range(1, 1001) for v in (*[-10 ** 12, 1, 0, 1000] * 3, k + 999, 0, 1000, 1000))]).encode() + b'\n')
    n = 100_000; gives('100,000 lines for one watershed, all alike', say([5, 0, 0, 1, 1, n, *[1, 5, 6, 7] * n, 0]).encode(), b'0 7 0 1 1 1 0 0 0\n'); gives('100,000 lines, the last is another', say([5, 0, 0, 1, 1, n, *[1, 5, 6, 7] * (n - 1), 1, 5, 6, 8, 0]).encode(), b'0 -1000000000000 3 0 1 1 0 -1000000000000 3\n')
    if os.environ.get('BIG'):
        # One line too many in each layer and each list, in turn.
        n = 10 ** 7 + 1
        for name, text in (('lists', b'3 0 0 0 1 1 1 1 %d' % n + b' 1 0' * n + b' 0 0 0'), ('distances', b'3 0 0 0 1 1 1 0 1 %d' % n + b' 1 0 0 0 0' * n + b' 0 0'), ('animals', b'3 0 0 0 1 1 1 0 0 1 %d' % n + b' 1 0 0' * n + b' 0'), ('people', b'3 0 0 0 1 1 1 0 0 0 1 %d' % n + b' 1 0' * n),
                           ('features', b'4 1 1 1 %d' % n + b' 1 1 1' * n), ('heights', b'5 0 0 1 1 %d' % n + b' 1 0 0 0' * n + b' 0'), ('areas', b'5 0 1 1 0 1 %d' % n + b' 1 0' * n), ('ours', b'6 %d' % n + b' 1' * n + b' 0'), ('source', b'6 0 %d' % n + b' 1 1' * n)): gives(f'10,000,001 lines, {name}', text, b'12\n')
        gives('1,000,001 watersheds asked for', b'3 0 0 0 1 1000001' + b' 1' * 1_000_001 + b' 0 0 0 0', b'0' + b' -1000000000000 1 0 0' * 4_000_004 + b'\n')
        gives('10,000,000 lines', b'5 0 0 1 1 %d' % (n - 1) + b' 1 5 6 7' * (n - 1) + b' 0', b'0 7 0 1 1 1 0 0 0\n')
    # More than 100,000,000 characters in, and out, and more than 10,000,000 lines. OUT is written when all lines are there, however many.
    gives('140,000,000 blanks', b'6 0' + b' ' * 140_000_000 + b'0', A + b'\n'); gives('600,000,000 blanks', b'6 0' + b' ' * 600_000_000 + b'0', A + b'\n'); gives('200,000,000 lines', b'\n' * 200_000_000, b'2\n' * 200_000_000)
    # One answer of 61,388,901 characters: each of our villages is in no panchayat.
    n = 2_500_000; gives('2,500,000 villages', f'6 {n} {" ".join(map(str, range(1, n + 1)))} 0'.encode(), (A.decode() + "".join(f" 3 {v} -1000000000000" for v in range(1, n + 1)) + "\n").encode())
    o.write_bytes(b'old'); i.write_bytes(b'\n' * 60_000_000 + long); same('60,000,000 lines and then a full stack', (run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}), o.stat().st_size), (LOST, 3))
    # Nothing wraps round: each number of a question with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
    q = []
    for name in ('all four, largest', 'several watersheds', '4.1', '4.6', '5.1', '5.3', '5.7 skip', '6.1', '6.3', 'below 1'):
        w = [int(v) for v in next(l for n, l, _ in E if n == name).split()]; q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in (32, 62, 63, 64, 128) for j in range(len(w)) for s in (1, -1)]
    gives('powers of two', '\n'.join(q).encode(), ''.join(model(l) + '\n' for l in q).encode())
    p = 10 ** 300; gives('a value of 300 digits', say([6, 2, p, -p, 2, p, 2 * p, 3, 2 * p]).encode(), say([0, 1, 0, 2, 3, 2 * p, 1, p, 2 * p]).encode() + b'\n')
    # Where numbers are written in another way: as panchayats of village 1, and below 0 as heights.
    edges = sorted([e for k in (1, 9, 15, 18) for e in (10 ** k - 1, 10 ** k, 10 ** k + 1)] + [2 ** k + e for k in (31, 32, 61, 62, 63, 64) for e in (-1, 0, 1)]); gives('large numbers', say([6, 1, 1, len(edges), *(v for e in edges for v in (1, e))]).encode(), say([0, 0, 1, *(v for e in edges for v in (1, 1, e))]).encode() + b'\n')
    gives('numbers below 0', b''.join(b'5 0 0 1 1 1 1 0 0 %d 0\n' % -e for e in (1, 9, 10, 11, 99, 100, 999_999, 1_000_000)), b''.join(b'0 %d 0 1 1 0 0 0 0\n' % -e for e in (1, 9, 10, 11, 99, 100, 999_999, 1_000_000)))
    # Many made-up questions of all kinds in one file, against model.py.
    for seed in range(5):
        r = random.Random(seed); q = [say(made(r)) for _ in range(10_000)]; w = [model(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
        got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
        kinds = {}
        for l, v in zip(q, w): kinds.setdefault(v.split()[0], {}).setdefault(l.split()[0] if l else '', 0); kinds[v.split()[0]][l.split()[0] if l else ''] += 1
        same(f'made up, seed {seed}, each kind is answered', [k for k in (3, 4, 5, 6) if kinds['0'].get(str(k), 0) < 1500], []); same(f'made up, seed {seed}, each reason', {'2', '11', '12', '13'} - set(kinds), set())
    # The same questions many times: a large file.
    gives('300,000 questions', ''.join(l + '\n' for l in q).encode() * 30, ''.join(l + '\n' for l in w).encode() * 30)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

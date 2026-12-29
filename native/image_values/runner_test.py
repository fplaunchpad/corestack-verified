"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault."""
import os, pathlib, random, re, resource, select, signal, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as m
import model
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0
def same(name, got, want):
    global bad, done
    done += 1
    if got != want:
        bad += 1; bad < 20 and print('WRONG', name[:60], repr(got)[:300], 'and not', repr(want)[:300])
        if os.environ.get('FIRST'): sys.exit(1)
def run(*call, env={}, **more):
    """Exit code, standard output, and whether something is said. A run that does not end within ten minutes has the code -99."""
    try: r = subprocess.run([RUN, *map(str, call)], timeout=600, **({'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more), env=os.environ | env); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False
def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
OK, LOST = (0, b'done\n', False), (3, b'', True)
line, right = b'2 1 1 5 0 0', b'0 5 0'
# A short question and its answer: a sum of one band of 7 with the weight 1. FRONT and BACK stand around the 7.
FRONT, BACK = b'4 1 1 1 0 1 0 1 1 ', b' 0 0'; of = lambda w: FRONT + w + BACK; total = lambda v: b'0 %d 0' % v
Q, A = of(b'7'), total(7); LAST = Q[:-1]                                      # LAST waits for its last number, the 0 that says no limits
MADE = {}
def made(seed, n):
    """Lines made by chance as in examples.py, with the answers of model.py."""
    if seed not in MADE:
        m.asked.clear(); m.chance(n, seed); MADE[seed] = [(l, w) for g, _, l, w in m.asked if g in ('by chance', 'one word changed')]; m.asked.clear()
    return MADE[seed]

with tempfile.TemporaryDirectory(prefix='values-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
    gives('returns', Q + b'\r\n' + Q + b'\r\n', (A + b'\n') * 2); gives('a byte order mark', b'\xef\xbb\xbf' + Q, b'2\n'); gives('other bytes', of(b'\xc2\xa07') + b'\n\x00\n', b'2\n2\n'); gives('a minus at the end', Q + b'\n' + LAST + b'-', A + b'\n2\n')
    forms = [(b'-0', total(0)), (b'007', A), (b'-007', total(-7)), (b'M', b'0 M 3'), *((w, b'2') for w in (b'+0', b'--1', b'1-', b'-', b'0x7', b'7.0', b'7,', b'm', b'MM', b'-M', b'M7', b'NaN', b'1e3', b'7_0'))]; gives('forms of a number', b''.join(of(f) + b'\n' for f, _ in forms), b''.join(w + b'\n' for _, w in forms))
    # Each byte between two numbers, in place of a number, behind one, and at the end of a line. Bytes beside a digit are part of the word.
    for c in range(256):
        c = bytes([c]); gap = c in (b' ', b'\t', b'\r'); digit = c.isdigit(); end = c == b'\n'
        want = [A] if gap else [b'2'] * 2 if end else [b'2']; text = FRONT[:-1] + c + b'7' + BACK
        alone = [b'2'] if gap else [b'2'] * 2 if end else [total(int(c))] if digit else [b'0 M 3'] if c == b'M' else [b'2']
        behind = [A] if gap else [b'2'] * 2 if end else [total(int(b'7' + c))] if digit else [b'2']
        last = [A] if gap or end or c == b'0' else [b'2']
        gives(f'byte {c}', b'\n'.join((text, of(c), of(b'7' + c), Q + c)), b''.join(w + b'\n' for w in want + alone + behind + last))
    # {1 Files}
    i.write_bytes(line); o.write_bytes(b'x' * 100_000); same('a longer file from before', (run(i, o), o.read_bytes()), (OK, right + b'\n')); same('IN is as it was', i.read_bytes(), line)
    i.write_bytes((line + b'\n') * 3); same('one file for both', (run(i, i), i.read_bytes()), (OK, (right + b'\n') * 3))
    many = (line + b'\n') * 20_000; written = (right + b'\n') * 20_000
    same('a pipe to read', (run('/dev/stdin', o, input=many), o.read_bytes() == written), (OK, True))
    i.write_bytes(many); r = subprocess.run(f'"{RUN}" "{i}" /dev/stdout | cat', shell=True, capture_output=True); same('a pipe to write', r.stdout == written + b'done\n', True)
    for size in (0, 5, 4096, 65_536, 70_000, len(written) - 1): same(f'room for {size} bytes', run(i, o, preexec_fn=lambda: small(size)), LOST)
    same('room for all', (run(i, o, preexec_fn=lambda: small(len(written))), o.read_bytes() == written), (OK, True))
    i.write_bytes(line)
    for size in (0, 2, len(right)): same(f'room for {size} bytes of a line', run(i, o, preexec_fn=lambda: small(size)), LOST)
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
    (t / 'names/x').write_bytes(of(b'9') + b'\n'); (t / 'names/1').write_bytes(of(b'8') + b'\n'); (t / 'names/0').write_bytes(b'')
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
    n = 10 ** 6; long = b'1 1 0 1 %d' % n + b' 5' * n; gives('a line of 1,000,000 values, which is refused', long, b'11\n'); gives('1,000,000 blanks', of(b' ' * n + b'7'), A + b'\n'); gives('20,000 zeros in front', of(b'0' * 20_000 + b'7'), A + b'\n')
    v = 7 ** 20_000; w = str(v) if not sys.set_int_max_str_digits(0) else ''; gives('a value of 16,902 digits', of(w.encode()), b'13\n'); gives('a count of 16,902 digits', b'1 ' + w.encode(), b'2\n'); gives('a count of as many digits below 0', b'1 -' + w.encode(), b'2\n')
    for size in ('l=64k', 'l=1k'): i.write_bytes(Q + b'\n' + long); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=64k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # {1 As many as the rule allows}  Four tests of 16 numbers, eight bands with three lines each and limits, and the largest numbers. No two neighbours are alike.
    r = random.Random(3); G, T = 10 ** 9, 10 ** 12; near = lambda v: v - r.randint(0, 99) if v > 0 else v + r.randint(0, 99)
    def large(name, q): q = [m.text(l) for l in q]; w = [m.text(model.values([None if v == 'M' else int(v) for v in l.split()])) for l in q]; q, w = (''.join(v + '\n' for v in l).encode() for l in (q, w)); gives(name, q, w); return q, w
    def tests(): return [m.test(65_535, 65_535, *(r.randint(0, 65_534) for _ in range(15)), 65_535) for _ in range(4)]
    def full(k): return m.band(near(G), *(m.back(k and near(G), near(-T), near(G)) if k else m.back(1, near(-T), near(G)) for _ in range(3)), lim=(-T, T, r.randint(1, 2)))
    large('3,000 sums of eight bands, outside their limits', [m.total([(near(G), full(0)) for _ in range(8)], *tests(), use=1, plus=near(T), a=near(G)) for _ in range(3000)])
    large('3,000 sums of eight bands', [m.total([(near(G), full(G)) for _ in range(8)], *tests(), use=1, plus=near(T), a=near(G)) for _ in range(3000)])
    for kind in range(1, 5): large(f'2,000 indices of kind {kind}', [m.index(kind, full(G), full(G), *tests(), use=1, a=near(G), b=r.choice((1, 7, near(G)))) for _ in range(2000)])
    big = large('3,000 of the largest sums', [m.total([(near(G), m.band(near(G), *(m.back(1, near(-T), near(G)) for _ in range(3)))) for _ in range(8)], use=1, plus=near(T), a=near(G)) for _ in range(3000)])
    # One answer after the other, together more than 100,000,000 characters of real answers.
    one = m.text(m.value(m.band(G, *[m.back(1, -T, G)] * 3), G)).encode() + b'\n'; w = m.text(model.values(m.value(m.band(G, *[m.back(1, -T, G)] * 3), G))).encode() + b'\n'; k = 101_000_000 // len(w) + 1; gives(f'{k} large answers', one * k, w * k)
    # More than 100,000,000 characters in, and out, and more than 10,000,000 lines. OUT is written when all lines are there, however many.
    gives('140,000,000 blanks', of(b' ' * 140_000_000 + b'7'), A + b'\n'); gives('300,000,000 blanks', of(b' ' * 300_000_000 + b'7'), A + b'\n'); gives('130,000,000 lines', b'\n' * 130_000_000, b'2\n' * 130_000_000)
    o.write_bytes(b'old'); i.write_bytes(b'\n' * 60_000_000 + long); same('60,000,000 lines and then a full stack', (run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}), o.stat().st_size), (LOST, 3))
    # Nothing wraps round: each number of a question with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show. All of them are
    # out of a range, or say another layout.
    q = [m.text(l) for l in (m.clear(m.test(3, 1), m.test(5, 7, 5, 6)), m.value(m.band(5, m.forth(3, 4, 5), m.back(6, 7, 8), lim=(1, 9, 2)), 3), *(m.index(k, m.band(5, m.forth(3, 4, 5), lim=(1, 9, 2)), m.band(2, m.back(6, 7, 8), lim=(1, 9, 2)), m.test(3, 4)) for k in range(1, 5)),
        m.total([(2, m.band(5, m.forth(3, 4, 5), lim=(1, 9, 2))), (-3, 4)], m.test(3, 4), plus=5, over=6))]; lines = []
    for l in q: l = l.split(); lines += [' '.join(l[:j] + [str(int(l[j]) + s * 2 ** k)] + l[j + 1:]) for k in (62, 63, 64, 128) for j in range(len(l)) for s in (1, -1)]
    i.write_text(''.join(l + '\n' for l in lines)); same('powers of two', (run(i, o), {l for l in o.read_text().split('\n')} - {'2', *map(str, range(11, 18)), ''}), (OK, set()))
    # Many made-up questions of all kinds in one file, against model.py, and the same many times: a large file.
    for seed in range(3):
        q = made(seed, 10_000); gives(f'made up, seed {seed}', ''.join(l + '\n' for l, _ in q).encode(), ''.join(w + '\n' for _, w in q).encode())
        kinds = {}
        for l, w in q: a = kinds.setdefault(l.split()[0] if l else '', [0, 0]); a[w.split()[0] != '0'] += 1
        same(f'made up, seed {seed}, each kind is answered', [k for k in range(1, 5) if kinds.get(str(k), [0])[0] < 300], [])
    gives('10,000 questions 30 times', ''.join(l + '\n' for l, _ in q).encode() * 30, ''.join(w + '\n' for _, w in q).encode() * 30)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

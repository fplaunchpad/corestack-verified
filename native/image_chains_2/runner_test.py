"""The built programs on files, from their bytes to the bytes that they write and their exit codes: runner_test.py FOLDER [PROGRAM]. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault."""
import os, pathlib, resource, signal, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
bad = done = 0; OK, LOST = (0, b'done\n', False), (3, b'', True)
def same(name, got, want):
    global bad, done
    done += 1
    if got != want:
        bad += 1; bad < 20 and print('WRONG', name[:90], repr(got)[:300], 'and not', repr(want)[:300], flush=True)
        if os.environ.get('FIRST'): sys.exit(1)
def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
def line(l): return (e.text(l) + '\n').encode()

LIMIT = 600  # seconds for one run. After them the test ends with an error.
def common(program, RUN, t, ask, right, long_, written, deep):
    """Files, failures, signals and settings: [ask] is a question and [right] its answer, [long_] a larger file and [written] its answer, and [deep] a file that needs more
    than 1,000 words of stack."""
    i, o = t / 'in', t / 'out'
    def run(*call, env={}, **more):
        """Exit code, standard output, and whether something is said. A run that does not end within ten minutes has the code -99."""
        try: r = subprocess.run([RUN, *map(str, call)], timeout=LIMIT, **({'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more), env=os.environ | env); return r.returncode, r.stdout, bool(r.stderr)
        except subprocess.TimeoutExpired: return -99, b'', False
    def check(name, got, want): same(f'{program}, {name}', got, want)
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        check(name, (r, got), (OK, want))
    # {1 Files}
    gives('a question', ask, right); gives('a larger file', long_, written)
    i.write_bytes(ask); o.write_bytes(b'x' * 100_000); check('a longer file from before', (run(i, o), o.read_bytes()), (OK, right)); check('IN is as it was', i.read_bytes(), ask)
    check('one file for both', (run(i, i), i.read_bytes()), (OK, right)); check('a pipe to read', (run('/dev/stdin', o, input=long_), o.read_bytes() == written), (OK, True))
    i.write_bytes(long_); r = subprocess.run(f'"{RUN}" "{i}" /dev/stdout | cat', shell=True, capture_output=True, timeout=LIMIT); check('a pipe to write', r.stdout == written + b'done\n', True)
    for size in (0, 5, len(written) - 1): check(f'room for {size} bytes', run(i, o, preexec_fn=lambda: small(size)), LOST)
    check('room for all', (run(i, o, preexec_fn=lambda: small(len(written))), o.read_bytes() == written), (OK, True))
    i.write_bytes(ask); (t / 'names').mkdir(); p = t / 'names'
    for name in ('-', '--', '-o', '-v', '--help', '.csv', 'a b.txt', 'in.json', 'x.gz', "it's", '*', '$HOME', '%d', 'a,b', 'stdin', 'null', 'a\u0308', '\u0917\u093e', 'x' * 200):
        (p / name).write_bytes(ask); r = subprocess.run([RUN, name, '../out'], cwd=p, capture_output=True, input=b'', timeout=LIMIT); check(f'IN named {name}', (r.returncode, r.stdout, o.read_bytes()), (0, b'done\n', right)); (p / name).unlink()
        r = subprocess.run([RUN, '../in', name], cwd=p, capture_output=True, timeout=LIMIT); check(f'OUT named {name}', (r.returncode, r.stdout, (p / name).exists() and (p / name).read_bytes()), (0, b'done\n', right)); (p / name).unlink(missing_ok=True)
    (t / 'real').write_bytes(b'old'); os.symlink(t / 'real', t / 'link'); os.link(t / 'real', t / 'second'); (t / 'real').chmod(0o640); run(i, t / 'link')
    check('OUT is a link', ((t / 'link').is_symlink(), (t / 'real').read_bytes(), (t / 'second').read_bytes(), (t / 'real').stat().st_mode & 0o777), (True, right, right, 0o640))
    for mask in (0o022, 0o077, 0): (t / 'new').unlink(missing_ok=True); run(i, t / 'new', preexec_fn=lambda: os.umask(mask)); check(f'a new OUT, umask {mask:o}', (t / 'new').stat().st_mode & 0o777, 0o666 & ~mask)
    names = {x.name for x in t.iterdir()}; run(i, o); check('no other file is made', {x.name for x in t.iterdir()} - names, set())
    # {1 Failures}
    for call in ((), (i,), (i, o, 'more')): o.unlink(missing_ok=True); check(f'{len(call)} words', (run(*call), o.exists()), ((1, b'', True), False))
    run(t / 'none', o); check('no OUT is made when IN is not there', o.exists(), False)
    o.write_bytes(b'old'); check('no such file', (run(t / 'none', o), o.read_bytes()), (LOST, b'old')); check('a folder to read', (run(t, o), o.read_bytes()), (LOST, b'old'))
    check('a folder to write', run(i, t), LOST); check('no folder to write in', run(i, t / 'none' / 'out'), LOST)
    i.chmod(0); check('a file that may not be read', (run(i, o), o.read_bytes()), (LOST, b'old')); i.chmod(0o644); o.chmod(0o444); check('a file that may not be written', (run(i, o), o.read_bytes()), (LOST, b'old')); o.chmod(0o644)
    r, unread = os.pipe(); os.close(r); full = open(t / 'said', 'wb')
    for name, how in (('closed', dict(preexec_fn=lambda: os.close(2))), ('full', dict(stderr=full, preexec_fn=lambda: small(0))), ('not read', dict(stderr=unread, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False))):
        for what, call, code in (('no such file', (t / 'none', o), 3), ('a folder to write', (i, t), 3), ('one word', (i,), 1)): check(f'standard error {name}, {what}', run(*call, **how)[:2], (code, b''))
    os.close(unread); full.close(); check('standard output closed', run(i, o, preexec_fn=lambda: os.close(1))[0], 3)
    with open(t / 'said', 'wb') as f: check('no room for done', run(i, o, stdout=f, preexec_fn=lambda: (f.seek(10 ** 6), small(10 ** 6)))[::2], (3, True))
    r, w = os.pipe(); os.close(r); check('OUT is a pipe that is closed', subprocess.run([RUN, i, '/dev/stdout'], stdout=w, stderr=subprocess.DEVNULL, timeout=LIMIT).returncode, 3); os.close(w)
    # A signal to stop: the code is never 0, and OUT is as it was. The program waits for the end of a pipe when the signal comes.
    o.write_bytes(b'old')
    for s in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP, signal.SIGKILL):
        p = subprocess.Popen([RUN, '/dev/stdin', o], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, preexec_fn=None if s == signal.SIGKILL else lambda: signal.signal(s, signal.SIG_DFL))
        p.stdin.write(ask); p.stdin.flush(); time.sleep(.2); p.send_signal(s); p.wait(LIMIT); check(f'stopped by {s.name}', (p.returncode, p.stdout.read(), o.read_bytes()), (-s, b'', b'old')); p.stdin.close()
    # {1 Settings of the caller, and a full stack}
    for env in ({'OCAMLRUNPARAM': 'v=0x400'}, {'OCAMLRUNPARAM': 'b'}, {'OCAMLRUNPARAM': 's=4k'}, {'LC_ALL': 'de_DE.UTF-8'}, {'LC_ALL': 'hi_IN.UTF-8'}, {'TZ': 'Asia/Kolkata'}, {'IN': 'x', 'OUT': 'y', 'DEBUG': '1'}): r = run(i, o, env=env); check(f'with {env}', (r[:2], o.read_bytes()), ((0, b'done\n'), right))
    r = subprocess.run([RUN, i, o], env={}, capture_output=True, timeout=LIMIT); check('without settings', (r.returncode, r.stdout, o.read_bytes()), (0, b'done\n', right))
    i.write_bytes(deep); o.write_bytes(b'old'); little = {'OCAMLRUNPARAM': 'l=1k'}
    check('a full stack', (run(i, o, env=little), o.read_bytes()), (LOST, b'old')); check('a full stack, one file for both', (run(i, i, env=little), i.read_bytes() == deep), (LOST, True)); check('a full stack, standard error closed', run(i, o, env=little, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    return gives

def lines(program, RUN, t, answer, q, at, wrong, deep):
    """A file of lines. The word [at] of the question [q] is the one that is changed, [wrong] is the reason when it is far too large, and [deep] a long question."""
    ask, right, wrong, deep = line(q), line(answer(q)), line([wrong]), line(deep); many = 2_000
    gives = common(program, RUN, t, ask, right, ask * many, right * many, deep)
    of = lambda w: b' '.join([*ask.split()[:at], w, *ask.split()[at + 1:]]); told_ = lambda v: line(answer(q[:at] + [v] + q[at + 1:]))
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', ask[:-1], right); gives('an empty line between', ask + b'\n' + ask, right + b'2\n' + right); gives('returns', ask[:-1] + b'\r\n' + ask[:-1] + b'\r\n', right * 2)
    gives('a byte order mark', b'\xef\xbb\xbf' + ask, b'2\n'); gives('other bytes', of(b'\xc2\xa07') + b'\n\x00\n', b'2\n2\n')
    forms = [(b'-0', told_(0)), (b'007', told_(7)), (b'-007', told_(-7)), (b'M', told_(None)), *((w, b'2\n') for w in (b'+0', b'--1', b'1-', b'-', b'0x7', b'7.0', b'7,', b'm', b'MM', b'-M', b'M7', b'NaN', b'1e3', b'7_0'))]
    gives('forms of a number', b''.join(of(f) + b'\n' for f, _ in forms), b''.join(w for _, w in forms))
    # Each byte in front of a number, and in its place.
    for c in range(256):
        x = bytes([c]); gap = x in b' \t\r'; two = x == b'\n'; k = of(b'7').split(); front = b' '.join(k[:at]) + x + b' '.join(k[at:])
        joined = answer(q[:at - 1] + [int(ask.split()[at - 1] + x + b'7')] + q[at + 1:]) if x.isdigit() and ask.split()[at - 1] != b'M' else [2]
        gives(f'byte {c}', front + b'\n' + of(x), (told_(7) if gap else b'2\n2\n' if two else line(joined)) + (told_(int(x)) if x.isdigit() else told_(None) if x == b'M' else b'2\n2\n' if two else b'2\n'))
    gives('1,000,000 blanks', of(b' ' * 10 ** 6 + b'7') + b'\n', told_(7)); gives('20,000 zeros in front', of(b'0' * 20_000 + b'7') + b'\n', told_(7)); gives('a value of 5,000 digits', of(b'9' * 5000) + b'\n', wrong)
    gives('6,000,000 empty lines', b'\n' * 6_000_000, b'2\n' * 6_000_000); gives('100,000,000 blanks', of(b' ' * 10 ** 8 + b'7') + b'\n', told_(7)); gives('many questions on a small stack', ask * many, right * many, env={'OCAMLRUNPARAM': 'l=8k'})
    # Nothing wraps round: each number with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
    l = [q[:j] + [q[j] + s * 2 ** k] + q[j + 1:] for k in (31, 32, 61, 62, 63, 64, 128) for j in range(len(q)) if q[j] is not None for s in (1, -1)]; gives('powers of two', b''.join(map(line, l)), b''.join(line(answer(x)) for x in l))
def main(folder, *programs):
    s = e.load('slopes_examples', pathlib.Path(__file__).resolve().parent / 'slopes/examples.py')
    c = e.load('crop_examples', pathlib.Path(__file__).resolve().parent / 'crop/examples.py')
    # A number of the first weather image, the height in the east, and the first number of the first image.
    asks = {'month': (model.month, e.ask([(0, e.S), (1, e.T)]), 40, e.WEATHER, e.ask([(i, e.S) for i in range(100)], [(i, e.ONES) for i in range(300)])),
            'slopes': (s.model.answer, s.label(5, [s.image(200_000)], (0, 103, 0, 22)), 3, s.HEIGHT, s.label(5, [s.image(200_000)] * 10_000)),
            'crop': (c.model.crop, c.ask(), 29, c.VALUE, c.ask(images=[c.TWO[0]] * 10_000))}
    for p in programs or asks:
        with tempfile.TemporaryDirectory(prefix='chains-') as t: lines(p, str(pathlib.Path(folder).resolve() / f'image_chains_2_{p}'), pathlib.Path(t), *asks[p])
    print(f'{done - bad} of {done} runs as they should be'); return bad
if __name__ == '__main__': sys.exit(main(*sys.argv[1:]) > 0)

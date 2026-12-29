"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. With FIRST=1 it ends at the first fault."""
import json, os, pathlib, random, re, resource, select, signal, subprocess, sys, tempfile, time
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
# A short question with a number of its cells left out, and its answer: that number, a gap that takes it over, and a 3.
FRONT, BACK = b'{"question": "gaps", "low": -9, "reach": 1, "tie": "mean", "a": 2, "b": 1, "cells": [[', b', null, 3]]}'; of = lambda w: FRONT + w + BACK
def told(l): return m.text(model.answer(json.loads(l))).encode()
def total(v): return told(of(b'%d' % v))
m.text = model.text; SIZE, NOTHING = b'{"refused": "Size"}', b'null'
assert total(7) == b'{"values": [[14, 10, 6]], "marks": [[0, 1, 0]]}' and total(-7) == b'{"values": [[-14, -4, 6]], "marks": [[0, 1, 0]]}'
line, right = of(b'6'), total(6); Q, A = of(b'7'), total(7)
MADE = {}
def made(seed, n):
    """Lines made by chance as in examples.py, with the answers of model.py."""
    if seed not in MADE: m.asked.clear(); m.chance(n, seed); MADE[seed] = [(l, w) for _, _, l, w in m.asked]; m.asked.clear()
    return MADE[seed]
def deep(n): return b'{"question": "gaps", "low": 0, "reach": "size", "tie": "mean", "a": 1, "b": 1, "cells": [[5' + b', 5' * (n - 1) + b']]}'
def deep_told(n): return b'{"values": [[5' + b', 5' * (n - 1) + b']], "marks": [[0' + b', 0' * (n - 1) + b']]}'

with tempfile.TemporaryDirectory(prefix='gaps-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    # {1 Exact bytes}
    gives('an empty file', b'', b''); gives('a line feed', b'\n', b'null\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\nnull\n' + right + b'\n')
    gives('returns', Q + b'\r\n' + Q + b'\r\n', (A + b'\n') * 2); gives('a byte order mark', b'\xef\xbb\xbf' + Q, b'null\n'); gives('other bytes', of(b'\xc2\xa07') + b'\n\x00\n', b'null\nnull\n'); gives('the end is missing', Q + b'\n' + Q[:-1], A + b'\nnull\n')
    forms = [(b'-0', total(0)), (b'-7', total(-7)), (b'null', told(of(b'null'))), *((w, NOTHING) for w in (b'+0', b'007', b'00', b'-00', b'--1', b'1-', b'-', b'0x7', b'7.0', b'7.', b'.7', b'7,', b'M', b'nul', b'Null', b'nullnull', b'null7', b'7null', b'NaN', b'1e3', b'7_0', b'"7"', b'[7]', b'true', b''))]; gives('forms of a number', b''.join(of(f) + b'\n' for f, _ in forms), b''.join(w + b'\n' for _, w in forms))
    # Each byte in front of a number, in place of it, behind it, in a name, and behind the last brace.
    for c in range(256):
        c = bytes([c]); gap = c in b' \t\r'; digit = c.isdigit(); end = c == b'\n'; no = [NOTHING] * 2 if end else [NOTHING]
        front = [A] if gap else [total(-7)] if c == b'-' else [total(int(c + b'7'))] if digit and c != b'0' else no
        alone = [total(int(c))] if digit else no; behind = [A] if gap else [total(int(b'7' + c))] if digit else no; name = [A] if c == b'w' else no; last = [A] if gap else [A, NOTHING] if end else no
        if end: last = [A]
        gives(f'byte {c}', b'\n'.join((of(c + b'7'), of(c), of(b'7' + c), Q.replace(b'"low"', b'"lo' + c + b'"'), Q + c)), b''.join(w + b'\n' for w in front + alone + behind + name + last))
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
    # The name of a file says nothing of what is in it.
    others = line + b'\n' + b''.join(line.replace(b' ', c) + b'\n' for c in (b',', b';', b'|', b'"', b'\xc2\xa0', b'\t', b'  ')) + b'# ' + line + b'\n' + line + b'\n'; w = (right + b'\n') + b'null\n' * 5 + (right + b'\n') * 2 + b'null\n' + right + b'\n'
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
    for n, env in ((6_000_000, {}), (3_000_000, {'OCAMLRUNPARAM': 'l=1k'})): gives(f'{n} empty lines, {env}', b'\n' * n, b'null\n' * n, env=env)
    gives('many questions on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'})
    gives('a row of 1,000,000 cells, which is refused', deep(10 ** 6), SIZE + b'\n'); gives('1,000,000 rows without a cell', b'{"question": "gaps", "low": 0, "reach": "size", "tie": "mean", "a": 1, "b": 1, "cells": [[]' + b', []' * (10 ** 6 - 1) + b']}', SIZE + b'\n'); gives('1,000,000 brackets', b'[' * 10 ** 6, b'null\n'); gives('1,000,000 commas', b',' * 10 ** 6, b'null\n')
    gives('1,000,000 blanks', of(b' ' * 10 ** 6 + b'7'), A + b'\n'); gives('a text of 1,000,000 letters', Q.replace(b'low', b'l' * 10 ** 6), b'null\n'); gives('a word of 1,000,000 letters', of(b'n' * 10 ** 6), b'null\n')
    v = 7 ** 20_000; w = (str(v) if not sys.set_int_max_str_digits(0) else '').encode(); gives('a value of 16,902 digits', of(w), b'{"refused": "Value"}\n'); gives('a reach of 16,902 digits', Q.replace(b'"reach": 1', b'"reach": ' + w), b'{"refused": "Reach"}\n'); gives('b of as many digits below 0', Q.replace(b'"b": 1', b'"b": -' + w), b'{"refused": "Scale"}\n')
    # What needs a stack is the length of a row, so 4,000 columns are too many for a very small one.
    big = deep(4000); gives('4,000 columns', big, deep_told(4000) + b'\n'); same('4,000 columns, model.py', deep_told(40), told(deep(40)))
    for size in ('l=8k', 'l=1k'): i.write_bytes(Q + b'\n' + big); same(f'a full stack, {size}', run(i, o, env={'OCAMLRUNPARAM': size}), LOST)
    o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=8k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=8k'}), i.read_bytes() == full_in), (LOST, True))
    same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=8k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
    # More than 256 MB in, and more than 100 MB out. OUT is written when all lines are there, however many.
    gives('300,000,000 blanks', of(b' ' * 300_000_000 + b'7'), A + b'\n'); gives('25,000,000 lines', b'\n' * 25_000_000, b'null\n' * 25_000_000)
    o.write_bytes(b'old'); i.write_bytes(b'\n' * 10_000_000 + big); same('10,000,000 lines and then a full stack', (run(i, o, env={'OCAMLRUNPARAM': 'l=8k'}), o.stat().st_size), (LOST, 3))
    # Nothing wraps round: each number of a question with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show. All of them are out of a range.
    q = model.text(m.gaps([5, None, 7], [None, 9, None], low=3, reach=2, a=7, b=2)); lines = [q[:x.start()] + str(int(x[0]) + s * 2 ** k) + q[x.end():] for x in re.finditer(r'\d+', q) for k in (62, 63, 64, 128) for s in (1, -1)]
    i.write_text(''.join(l + '\n' for l in lines)); same('powers of two', (run(i, o), {l for l in o.read_text().split('\n')} - {model.text({'refused': x}) for x in ('Reach', 'Low', 'Value', 'Scale')} - {''}), (OK, set()))
    # Many made-up questions in one file, against model.py, and the same many times: a large file.
    for seed in range(3): q = made(seed, 5_000); gives(f'made up, seed {seed}', ''.join(l + '\n' for l, _ in q).encode(), ''.join(w + '\n' for _, w in q).encode())
    gives('5,000 questions 30 times', ''.join(l + '\n' for l, _ in q).encode() * 30, ''.join(w + '\n' for _, w in q).encode() * 30)
    # Larger rasters. In one with a single valid cell, and in one with a full column, each gap has a value that is known.
    n = 300; i.write_text(m.model.text(m.gaps(*[[7 if x == 11 and y == 222 else None for x in range(n)] for y in range(n)], a=3, reach=1000)) + '\n' + m.model.text(m.gaps(*[[y if x == 11 else None for x in range(n)] for y in range(n)], tie='row', low=-1)) + '\n'); r = run(i, o); a, b = [json.loads(x) for x in o.read_text().split('\n')[:-1]]
    same('300 by 300, one cell', (r, a['values'], sum(map(sum, a['marks']))), (OK, [[21] * n] * n, n * n - 1)); same('300 by 300, one column', (b['values'][5][11], b['values'][0][11], sum(map(sum, b['marks']))), (5, 0, n * n - n)); same('300 by 300, away from the ends', [b['values'][150][x] for x in (10, 12)], [150, 150])
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

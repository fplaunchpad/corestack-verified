"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM [WORDS]. With WORDS only the large inputs with these words in their name, and with the word files all but these. This is the only check of
run.ml, and a test and no proof. The large inputs have answers that model.py or a short sum here works out in another way."""
import math, os, pathlib, random, resource, signal, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from fractions import Fraction as F
from model import E15, answer, box, crops, edges, fires, grid, made as made_up, maybe, nearest, profile, say, soil, tables, years
from examples import E
PART = ' '.join(sys.argv[2:]); RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0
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
line, right = next((l.encode(), w.encode()) for n, l, w in E if n == '4.2')
SHORT = b'3 0 0 1 1 1 5'; ONE = b'0 1 1 1 0 0'  # one cell of one pixel, which is no crop
def blob(r, n, x, y, radius, rough=.05):
    """A ring that is seen from its centre at one distance in each direction, so its area is that of the shoelace, and it crosses itself nowhere."""
    return [(int((x + s * math.cos(a)) * E15), int((y + s * math.sin(a)) * E15)) for i in range(n) for a in [2 * math.pi * i / n] for s in [radius * (1 + rough * math.sin(17 * a) + rough * r.random() / 5)]]
def cut(r, k, at, up):
    """What of a ring lies on one side of a line, corner by corner. For the ring of a blob the shoelace of this is the area on that side."""
    out = []; there = lambda c: c[k] >= at if up else c[k] <= at
    for a, b in edges(r):
        if there(a): out.append(a)
        if there(a) != there(b): u = F(at - a[k], b[k] - a[k]); out.append(tuple(at if q == k else a[q] + u * (b[q] - a[q]) for q in (0, 1)))
    return out
def ring_area(r): return abs(sum(a[0] * b[1] - b[0] * a[1] for a, b in edges(r)) / F(2))
def cells(side, least, n, m, area, whole):
    """The answer for one shape, from the area that it has in each cell."""
    kept = [(i, j, a) for i in range(n) for j in range(m) for a in [area(i, j)] if 1000 * a >= least * side ** 2]
    return [0, 1, len(kept), *(w for i, j, a in kept for w in (i, j, nearest(F(10 ** 6 * a) / side ** 2))), 1, nearest(F(10 ** 6 * (whole - sum(a for *_, a in kept))) / whole)]

with tempfile.TemporaryDirectory(prefix='grids-') as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    def gives(name, text, want, **more):
        i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None
        if len(want) > 10 ** 6: got, want = got == want, True
        same(name, (r, got), (OK, want))
    if PART in ('', 'files'):
        # {1 Exact bytes}
        gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', line, right + b'\n'); gives('a line', line + b'\n', right + b'\n'); gives('an empty line between', line + b'\n\n' + line, right + b'\n2\n' + right + b'\n')
        gives('returns', SHORT + b'\r\n' + SHORT + b'\r\n', (ONE + b'\n') * 2); gives('a byte order mark', b'\xef\xbb\xbf' + SHORT, b'1\n'); gives('other bytes', b'3\xc2\xa00 0 0\n\x00\n', b'1\n1\n'); gives('a minus at the end', b'3 0 0 0\n3 0 0 -', b'0\n1\n')
        # Each byte between two numbers, in place of the last, and at the end of a line.
        for v in range(256):
            c = bytes([v]); gap = v in (9, 13, 32); digit = 48 <= v <= 57
            gives(f'byte {v}', b'3 0' + c + b'0 0\n3 0 0 ' + c + b'\n3 0 0 0' + c, b'2\n2\n2\n2\n0\n' if v == 10 else b'0\n2\n0\n' if gap else (b'2\n' + (b'0' if v == 48 else b'2') + b'\n' + (b'0' if v == 48 else b'2') + b'\n') if digit else b'1\n1\n1\n')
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
        # OUT is a name of a file, whatever it is.
        r = subprocess.run([RUN, 'in', '-'], cwd=t, capture_output=True); same('OUT named -', (r.returncode, r.stdout, (t / '-').read_bytes() if (t / '-').exists() else None), (0, b'done\n', right + b'\n')); (t / '-').unlink(missing_ok=True)
        (t / '-').write_bytes(line); o.unlink(missing_ok=True); r = subprocess.run([RUN, '-', 'out'], cwd=t, capture_output=True, input=b'3 0 0 0\n'); same('IN named -', (r.returncode, r.stdout, o.exists() and o.read_bytes()), (0, b'done\n', right + b'\n')); (t / '-').unlink()
        # Names of all kinds, and settings of the caller. A name says nothing about what is in a file.
        for name in ('a.csv', 'a.txt', 'a.json', 'a.gz', 'a.CSV', '.hidden', 'two words', '\u0924\u093e\u0932', 'a' * 200, '--help', '*', 'a.tmp'):
            for a, b in ((name, 'out'), ('in', name)):
                (t / a).write_bytes(b'\xef\xbb\xbf' + line + b'\n' + line); r = subprocess.run([RUN, a, b], cwd=t, capture_output=True); same(f'the names {a} and {b}', (r.returncode, r.stdout, (t / b).read_bytes()), (0, b'done\n', b'1\n' + right + b'\n')); (t / a).unlink(); (t / b).unlink()
        i.write_bytes(line + b'\n\xef\xbb\xbf\n' + line)
        for env in ({}, {'LC_ALL': 'C'}, {'LC_ALL': 'tr_TR.UTF-8', 'LANG': 'tr_TR.UTF-8'}, {'TZ': 'Asia/Kolkata'}, {'HOME': '/none', 'TMPDIR': '/none', 'PWD': '/none'}, {'PATH': ''}, {'DEBUG': '1', 'VERBOSE': '1'}, {'OCAMLRUNPARAM': 'b'}, {'CAMLRUNPARAM': 's=4k'}, {'OCAMLRUNPARAM': 'c,s=1M'}):
            p = subprocess.run([RUN, i, o], capture_output=True, env=env); same(f'only the settings {env}', (p.returncode, p.stdout, p.stderr, o.read_bytes()), (0, b'done\n', b'', right + b'\n1\n' + right + b'\n'))
        # More than 256 MB: blanks before a question, and then another line.
        with open(i, 'wb') as f:
            for _ in range(270): f.write(b' ' * 1_000_000)
            f.write(line + b'\n' + line)
        same('270,000,000 bytes', (run(i, o), o.read_bytes()), (OK, (right + b'\n') * 2))
        # 270,000,000 bytes given out: each empty line is a 2 and a line feed.
        with open(i, 'wb') as f:
            for _ in range(135): f.write(b'\n' * 1_000_000)
            f.write(line)
        code = run(i, o); size = o.stat().st_size
        with open(o, 'rb') as f: good = all(f.read(2_000_000) == b'2\n' * 1_000_000 for _ in range(135)) and f.read() == right + b'\n'
        same('270,000,000 bytes given out', (code, size, good), (OK, 270_000_000 + len(right) + 1, True)); i.unlink(); o.unlink()
        # A reader that goes away is a failure, whether the program was started with that signal or without it.
        i.write_bytes(many); os.mkfifo(t / 'pipe')
        for name, how in (('told', dict(preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False)), ('with the signal', {})):
            p = subprocess.Popen([RUN, i, t / 'pipe'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, **how)
            with open(t / 'pipe', 'rb', buffering=0) as f: f.read(5)
            said = p.communicate(timeout=120)[0]; same(f'a reader that goes away, {name}', (p.returncode, said), (3, b''))
        i.write_bytes(line)
        for call in ((), (i,), (i, o, 'more')): o.unlink(missing_ok=True); same(f'{len(call)} words', (run(*call), o.exists()), ((1, b'', True), False))
        o.write_bytes(b''); same('no such file, and an empty OUT', (run(t / 'none', o), o.exists() and o.read_bytes()), (LOST, b'')); o.unlink(); same('no such file, and no OUT', (run(t / 'none', o), o.exists()), (LOST, False))
        o.write_bytes(b'old'); same('no such file', (run(t / 'none', o), o.read_bytes()), (LOST, b'old')); same('a folder to read', (run(t, o), o.read_bytes()), (LOST, b'old')); same('a folder to write', run(i, t), LOST); same('no folder to write in', run(i, t / 'none' / 'out'), LOST)
        # Standard error closed, full or not read, and standard output closed or full. The codes are the same.
        r, unread = os.pipe(); os.close(r); full = open(t / 'said', 'wb')
        for name, how in (('closed', dict(preexec_fn=lambda: os.close(2))), ('full', dict(stderr=full, preexec_fn=lambda: small(0))), ('not read', dict(stderr=unread, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False)), ('not read, with the signal', dict(stderr=unread))):
            for what, call, code in (('no such file', (t / 'none', o), 3), ('a folder to write', (i, t), 3), ('one word', (i,), 1)): same(f'standard error {name}, {what}', run(*call, **how)[:2], (code, b''))
        os.close(unread); full.close()
        same('standard output closed', run(i, o, preexec_fn=lambda: os.close(1))[0], 3)
        with open(t / 'said', 'wb') as f: same('no room for done', run(i, o, stdout=f, preexec_fn=lambda: (f.seek(10 ** 6), small(10 ** 6)))[::2], (3, True))

        # {1 Large inputs and small stacks}
        for n, env in ((3_000_000, {}), (3_000_000, {'OCAMLRUNPARAM': 'l=1k'})): gives(f'{n} empty lines, {env}', b'\n' * n, b'2\n' * n, env=env)
        gives('many lines on a small stack', many, written, env={'OCAMLRUNPARAM': 'l=4k'}); gives('1,000,000 blanks', b'3 0 0' + b' ' * 10 ** 6 + b'0', b'0\n'); gives('20,000 zeros in front', b'3 0 ' + b'0' * 20_000 + b' 0', b'0\n')
    took = []
    def large(name, q, want=None):
        if PART not in name: return
        q = q if isinstance(q, str) else say(q); want = (answer(q) if want is None else want if isinstance(want, str) else say(want)) + '\n'; i.write_text(q + '\n'); at = time.time(); r = run(i, o); took.append(f'{name} {time.time() - at:.1f} s'); got = o.read_text(); same(name, (r, got == want), (OK, True)); os.environ.get('SAY') and print(took[-1], flush=True)
        if got != want: print('   ', got[:150], '\n   ', want[:150], flush=True)
    r = random.Random(5); shuffled = lambda l: r.sample(l, len(l))
    # Section 2: a ring of 10,000 corners and cells of 0.004 degrees, which are cut out of it one by one.
    ring = blob(r, 10_000, 77, 13, .03, .01); side = 4 * 10 ** 12; west, south = (min(c[k] for c in ring) for k in (0, 1)); n, m = ((max(c[k] for c in ring) - v) // side + 1 for k, v in ((0, west), (1, south)))
    columns = [cut(cut(ring, 0, west + a * side, True), 0, west + (a + 1) * side, False) for a in range(n)]; part = lambda a, b: ring_area(cut(cut(columns[a], 1, south + b * side, True), 1, south + (b + 1) * side, False))
    for least in (1, 300): large(f'a ring of 10,000 corners, {least} of a thousand', grid('whole', 'keep', side, least, [[ring]]), cells(side, least, n, m, part, ring_area(ring)))
    # Two walls, one above the other, whose heights are drawn, and the same turned round, with more columns: the time goes with the square of the sides in a row of cells.
    for n, turned, name in ((300, False, 'walls of 1,200 corners'), (5000, True, 'walls of 20,000 corners, turned round')):
        low, high = [r.randint(0, 90) for _ in range(n)], [r.randint(100, 250) for _ in range(n)]; low[0], high[-1] = 0, 250; wall = [p for k, h in enumerate(low) for p in ((k, h), (k + 1, h))] + [p for k, h in reversed(list(enumerate(high))) for p in ((k + 1, h), (k, h))]
        inside = [[sum(max(0, min(high[k], b * 10 + 10) - max(low[k], b * 10)) for k in range(a * 10, min(n, a * 10 + 10))) for b in range(26)] for a in range(n // 10 + 1)]
        large(name, grid('parts', 'fill', 10, 300, [[[(y, x) for x, y in wall] if turned else wall]]), cells(10, 300, *((26, n // 10 + 1) if turned else (n // 10 + 1, 26)), (lambda a, b: inside[b][a]) if turned else (lambda a, b: inside[a][b]), F(sum(high) - sum(low))))
    # 10,000,000 cells is the limit, and none of these is kept.
    large('10,000,000 cells, the limit of cells', grid('whole', 'keep', 1, 300, [[[(0, 0), (9_999, 999)]]]), '0 1 0 0'); large('10,000,001 cells, over the limit of cells', grid('whole', 'keep', 1, 300, [[[(0, 0), (0, 10_000_000)]]]), '24'); large('300,000 cells that are kept', grid('whole', 'keep', 10, 300, [[box(0, 0, 5995, 4994)]]), cells(10, 300, 600, 500, lambda a, b: (10 if a < 599 else 5) * (10 if b < 499 else 4), F(5995 * 4994)))
    large('3,000 parts', grid('parts', 'keep', 100, 300, [[box(7 * k, 3 * k, 7 * k + 100 + k % 90, 3 * k + 120)] for k in range(3_000)]))
    # Section 3: cells of all sizes, and one of 1,000,000 pixels.
    klass = lambda k: k * k % 14 or None; large('100,000 cells', crops(400, [8, 9, 10, 11], [[klass(k + p) for p in range(k % 19)] for k in range(100_000)])); large('1,000,000 pixels of a cell', crops(214, [8, 9], [[klass(k) for k in range(1_000_000)]]))
    # A cell more than the limit, and at the limit the next reason: a share over 1,000.
    for n, w in ((10_000_000, '31'), (10_000_001, '30')): large(f'{n} crop cells', f'3 1001 0 {n}' + ' 0' * n, w)
    # Section 4: tables whose keys come in another order in each, a key that is 1,000 times on both sides, keys that are 30 times on both, and one line too many.
    n = 100_000; key = lambda k: f'{k * 7919 % n:05d}'; lines = lambda j, first: [(key(k * j) if k % 97 or not first else None, [str(k % j) if (k + q) % 5 else None for q in range(2)]) for k in range(n) if first or k % 9]
    for join, clash in (('left', 'last'), ('inner', 'first')): large(f'four tables of 100,000 lines, {join}', tables(join, 'refuse', clash, (['area', 'a'], lines(1, True)), [(['b', 'area'], lines(3, False)), None, (['c', 'd'], lines(7, False)), (['area', 'c'], lines(11, False))]))
    large('a key 1,000 times on both sides, 100 MB', tables('inner', 'all', 'last', (['a'], [('village 0123456789, tank 0123', [str(k)]) for k in range(1_000)]), [(['a'], [('village 0123456789, tank 0123', [str(k * 7 % 1_000)]) for k in range(1_000)])]))
    large('300 keys 30 times on both sides', tables('left', 'all', 'first', (['a'], [(f'k{k}', [str(p)]) for k, p in shuffled([(k, p) for k in range(330) for p in range(30)])]), [(['b', 'a'], [(f'k{k}', [str(p), str(p % 7)]) for k, p in shuffled([(k, p) for k in range(300) for p in range(30)])])]))
    large('1,000,000 lines', tables('inner', 'refuse', 'last', ([], [(None, [])]), [([], [(None, [])] * 999_999 + [('k', [])])]), '0 0 0 0'); large('1,000,001 lines of the first table', tables('inner', 'refuse', 'last', (['a', 'a'], [(None, [])] * 1_000_001), []), '40'); large('1,000,000 lines of the first table', tables('inner', 'refuse', 'last', (['a', 'a'], [(None, [])] * 1_000_000), []), '41'); large('1,000,001 lines', tables('inner', 'refuse', 'last', ([], [(None, [])]), [None, ([], [(None, [])] * 1_000_001)]), '40')
    large('10,000,001 lines after the second table', tables('inner', 'all', 'last', ([], [('k', [])] * 909_091), [([], [('k', [])] * 11)]), '44')
    # Each limit of section 4 from both sides, with nothing or one more line behind it: the last table, which has no line, takes all lines away.
    again = lambda n, *w: (' ' + ' '.join(map(str, w))) * n
    large('10,000,000 lines after the first further table, then none', '4 0 0 1 0 1000000' + again(10 ** 6, 1, 107, 0) + ' 2 1 0 10' + again(10, 1, 107, 0) + ' 1 0 0', '0 0 0 0')
    large('10,000,001 lines after the first further table, then none', '4 0 0 1 0 909091' + again(909_091, 1, 107, 0) + ' 2 1 0 11' + again(11, 1, 107, 0) + ' 1 0 0', '44')
    large('10,000,010 lines, of which 99,999 met none', '4 1 0 1 0 1000000' + again(900_001, 1, 107, 0) + again(99_999, 1, 120, 0) + ' 1 1 0 11' + again(11, 1, 107, 0), '44')
    # Figures that lie on a limit, or one step beside it, only in a large input or with large numbers. The answers are worked out by hand.
    for crop, w in ((400_000, 0), (400_001, 1)): large(f'{crop} pixels of 1,000,000 are crops, over 400', '3 400 1 8 1 1000000' + again(crop, 1, 8) + again(10 ** 6 - crop, 1, 6), f'0 1000000 1000000 1 {crop} {w}')
    # 999,999 pixels: over is passed by less than half a pixel, and then missed by a little more than that.
    for crop, w in ((400_000, '400000 1'), (399_999, '399999 0')): large(f'{crop} pixels of 999,999 are crops, over 400', '3 400 1 8 1 999999' + again(crop, 1, 8) + again(999_999 - crop, 1, 6), f'0 999999 999999 1 {w}')
    large('100,000 cells of one pixel, over 0', '3 0 1 8 100000' + again(99_999, 1, 1, 8) + ' 1 1 6', '0' + again(99_999, 1, 1, 1, 1_000_000, 1) + ' 1 1 1 0 0')
    square = lambda west, east, least: f'2 0 0 {E15} {least} 1 1 4 {west} {59 * E15} {east} {59 * E15} {east} {60 * E15} {west} {60 * E15}'
    for w, want in ((3 * 10 ** 14, '0 1 1 0 0 300000 1 0'), (3 * 10 ** 14 - 1, '0 1 0 1 1000000')): large(f'{w} of a cell of one degree, at the edge of the world', square(180 * E15 - w, 180 * E15, 300), want)
    large('a cell of one degree at the edge of the world', square(179 * E15, 180 * E15, 1000), '0 1 1 0 0 1000000 1 0')
    for e, d, w in ((-E15, E15, 2 * 10 ** 16), (1, 5 * 10 ** 13, 10 ** 16), (1, 5 * 10 ** 13 + 1, 10 ** 16 - 1)): large(f'the largest pixels, {e} {d}', f'5 {E15} {e} {d} {E15}', f'0 {w}')
    for tie, w in ((0, '1 6'), (1, '1 6'), (2, '1 8'), (3, '0')): large(f'50 years and 50 years, tie {tie}', f'6 1 {tie} 100 1 100' + again(50, 1, 6) + again(50, 1, 8), f'0 {w} 50 100 1')
    for zeros, w in ((50_000, 1), (50_001, 0)): large(f'100,000 dates, {zeros} of them 0', '8 1 0 0 0 100000' + again(zeros, 0, 1, 0, 0) + again(100_000 - zeros, 0, 1, 1, 0), '0' + again(zeros, 1, 0) + again(100_000 - zeros, 1, 1) + f' 1 {w} 100000 100000')
    for d, w in ((1000, 16_667), (999, 0)): large(f'{d} days in 1,000,000 pixels, least 1,000', '9 60 1000000 1000000' + again(d, 1_000_000, 0, 0, 1, 1) + again(10 ** 6 - d, 1_000_000, 1, 600_000_000, 1, 10_000_000, 1, 0), f'0 1 1000000000 1 10000000 1 {w} 1000000000000 1000000000000')
    large('the steepest slope', '12 1 242000000 1', '0 1 15556349186')
    # Sections 6, 7, 9 and 10.
    large('100,000 pixels of ten years', years('skip', 'middle', 10, [[(k * p + k // 7) % 14 or None for p in range(1, 11)] for k in range(100_000)])); large('10,000 pixels of 100 years', years('vote', 'late', 100, [[(k * p + p * p) % 14 or None for p in range(1, 101)] for k in range(10_000)]))
    large('1,000,000 soil values', soil([8, 9, 10, 11], [None if k % 11 == 0 else k * 7919 - 10 ** 9 for k in range(1_000_000)], [klass(k // 3) for k in range(1_000_000)])); some = [(k * 7919 % 10 ** 6 + 1, None if k % 3 == 0 else k * 599, None if k % 5 == 0 else k * 7 % 10 ** 7, None if k % 7 == 0 else k % 21_961) for k in range(1_000_000)]
    large('1,000,000 pixels with fires', fires(21, 1000, some)); large('1,000,001 pixels with fires', fires(21, 1000, some + some[:1]), '90'); large('1,500 pieces', profile(','.join(shuffled([f'{k}-{k + 1 + k % 2}' for k in range(1, 1000)] + [f'-{k}.5--{k}' for k in range(1, 200)]))))
    if PART in ('', 'files'):
        print('times: ' + ', '.join(took))
        long = b'3 0 0 300000' + b' 1 1 8' * 300_000
        i.write_bytes(line + b'\n' + long); same('a full stack', run(i, o, env={'OCAMLRUNPARAM': 'l=16k'}), LOST)
        o.write_bytes(b'old'); run(i, o, env={'OCAMLRUNPARAM': 'l=16k'}); same('a full stack leaves OUT as it was', o.read_bytes(), b'old'); full_in = i.read_bytes(); same('a full stack, one file for both', (run(i, i, env={'OCAMLRUNPARAM': 'l=16k'}), i.read_bytes() == full_in), (LOST, True))
        same('a full stack, standard error closed', run(i, o, env={'OCAMLRUNPARAM': 'l=16k'}, preexec_fn=lambda: os.close(2))[:2], (3, b''))
        # Nothing wraps round: each number of some lines with a power of two added or taken away, which 32, 62, 63 or 64 bits would not show.
        q = []
        for name in ('2.5, parts', '3.7', '4.2', '5.3', '6.5, vote, low', '7', '8.1', '9.1', '10.1', '11, 5000', '12, 2/200'):
            w = list(map(int, next(l for n, l, _ in E if n == name).split())); q += [say(w[:j] + [w[j] + s * 2 ** k] + w[j + 1:]) for k in (32, 62, 63, 64, 128) for j in range(len(w)) for s in (1, -1)]
        gives('powers of two', '\n'.join(q).encode(), ''.join(answer(l) + '\n' for l in q).encode())
        # Many made-up questions of all sections in one file, against model.py.
        for seed in range(100, 104):
            r = random.Random(seed); q = [say(made_up(r)) for _ in range(2_500)]; w = [answer(l) for l in q]; i.write_text(''.join(l + '\n' for l in q)); same(f'made up, seed {seed}', run(i, o), OK)
            got = o.read_text().split('\n'); same(f'made up, seed {seed}, lines', len(got), len(q) + 1); wrong = [(l, a, b) for l, a, b in zip(q, got, w) if a != b]; same(f'made up, seed {seed}, wrong', wrong[:1], [])
            same(f'made up, seed {seed}, sections that are answered', {l.split()[0] for l, v in zip(q, w) if v.split()[0] == '0'}, set(map(str, range(2, 13)))); same(f'made up, seed {seed}, ten reasons', len({v for v in w if v.split()[0] != '0'}) >= 10, True)
        gives('100,000 questions', ''.join(l + '\n' for l in q).encode() * 40, ''.join(l + '\n' for l in w).encode() * 40)
if __name__ == '__main__': print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

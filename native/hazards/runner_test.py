"""Runs build/hazards/run, or the runner given, on the examples, on made-up lines and maps, and where files fail. The output is compared byte for byte.
The parts run at the same time, at most 8. usage: runner_test.py [RUN]"""
import multiprocessing, os, pathlib, random, resource, signal, subprocess, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
from examples import *
RUN = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1] / 'build/hazards/run'
def same(a, b, what):
    if a != b: sys.exit(f'{what}: got {str(a)[:300]!r}, expected {str(b)[:300]!r}')
def call(word, text, code=0, limit=None, **env):
    if text is not None: IN.write_bytes(text if isinstance(text, bytes) else text.encode())
    def stop():
        if limit is not None: signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
    r = subprocess.run([RUN, *word.split(), IN, OUT] if word else [RUN], capture_output=True, preexec_fn=stop, env=os.environ | env)
    same(r.returncode, code, f'exit code of {word!r}, {r.stderr!r}'); same(r.stdout, b'done\n' if code == 0 else b'', 'standard output'); same(bool(r.stderr), code != 0, 'a message')
    return OUT.read_bytes().decode() if code == 0 else r.stderr.decode()
say = lambda l: ' '.join(map(str, l))
def lines(l): return ''.join(say(w) + '\n' for w in l)

one = '3 1 1 5 1 1'; R = random.Random(5); pick = R.choice
def cell(shed, area, *years): return [shed, area, 0, len(years), *(v for y in years for v in y)]
B0, B3 = (0, M, M), (3, M, M)

def examples():
    # the examples and limits, all in one file
    got = call('answers', lines([l for _, l, _ in E] + [l for _, l, _ in RAW]) + ''.join(t + '\n' for t, _ in TEXTS) + ''.join(t + '\n' for t, _ in SAME))
    rest = got.split('\n'); same(rest.pop(), '', 'the end of the output'); same(len(rest), len(E) + len(RAW) + len(TEXTS) + len(SAME), 'the number of lines')
    for name, line, want in E:
        r = rest.pop(0)
        if isinstance(want, int): same(r, f'refused {want}', name); continue
        p = parts(r, line[12], line[6]); same(list(map(int, r.split())), second(line), name + ' (second)')
        for k, v in want.items(): same(p[k], v, f'{name}, {k}')
    for name, _, want in RAW: same(rest.pop(0), say(want), name)
    for t, why in TEXTS: same(rest.pop(0), f'refused {why}', repr(t))
    for t, want in SAME: same(rest.pop(0), want, repr(t))

def exact():
    # exact bytes: no line, an empty line, no last line end, two line ends, bytes above 127
    same(call('answers', ''), '', 'an empty file'); same(call('answers', '\n'), 'refused 2\n', 'a line end'); 
    same(call('answers', one), '500 5 1000\n', 'no last line end'); same(call('answers', one + '\n\n' + one), '500 5 1000\nrefused 2\n500 5 1000\n', 'an empty line')
    same(call('answers', b'3 1 1 5 1 1\xc2\xa0\n\x00\n'), 'refused 1\nrefused 1\n', 'other bytes'); same(call('answers', lines([pixel([0, 20], None, [500_000, 400_000, 450_000], **A)])),
        '-1000000000000 -1000000000000 1 1 2 1 2 500000 1 2 -1000000000000 -1000000000000 -1000000000000 -1000000000000 4 -5000 -2000 1 2 1 2\n', 'a pixel')

def each_byte():
    # each byte in place of a blank, in front of a line, in place of its first digit and at its end. Only a tab, a line feed, a return and a blank cut a line
    for v in range(256):
        c = bytes([v]); d = 48 <= v <= 57; gap = v in (9, 13, 32); five = '500 5 1000\n'
        for text, good, number, minus in [(b'3 1 1' + c + b'5 1 1\n', gap, 'refused 2', 1), (c + b'3 1 1 5 1 1\n', gap or v == 48, 'refused 2', 2), (b'3 1 1 5 1 1' + c, gap or v == 10, 'refused 44' if d else '', 1)]:
            want = 'refused 2\nrefused 2\n' if v == 10 and text.startswith(b'3 1 1\n') else 'refused 2\n' + five if v == 10 and text[0] == 10 else five if good else number + '\n' if d else f'refused {minus if v == 45 else 1}\n'
            if text[-1:] == c and d: want = f'500 5 {1000 * (10 + v - 48)}\n'
            same(call('answers', text), want, f'byte {v} in {text!r}')
        same(call('answers', b'3 1 1 ' + c + b' 1 1\n'), f'{100 * (v - 48)} {v - 48} 1000\n' if d else 'refused 2\n' + 'refused 2\n' * (v == 10) if gap or v == 10 else 'refused 1\n', f'byte {v} alone')

def beyond():
    same(call('answers', b'\xef\xbb\xbf' + one.encode()), 'refused 1\n', 'a byte order mark'); same(call('answers', one + '\n-'), '500 5 1000\nrefused 1\n', 'a minus at the end'); same(call('answers', 'x' + one), 'refused 1\n', 'a letter in front')
    for v in (2**62 - 1, 2**62, 2**63, 2**64 + 1, 2**64, 10**30, -2**62, -2**62 - 1, -2**63, -2**64, -10**30):   # no number wraps round
        same(call('answers', f'3 1 1 {v} 1 1\n3 {v} 1 1 1 1\n3 1 1 1 1 {v}\n'), 'refused 43\nrefused 42\nrefused 44\n', str(v)); same(call('areas', f'1 1\n{v} 1 0 0\n'), 'refused 2 21\n', f'{v} in a map')
    same(call('answers', '3 1 1 ' + '0' * 30 + '5 1 1\n'), '500 5 1000\n', 'zeros in front'); full = call('answers', lines([water(60, [M] * 726, [0] * 726)])); same((full, len(full)), (say([M] * 726) + '\n', 10_890), 'the longest line of an answer')
    same(call('areas', '1000000 2\n'), ''.join(f'{k} {t}' + f' {M}' * 14 + '\n' for k in range(1, 1_000_001) for t in (1, 2)), 'a million watersheds'); call('area', one, 1); call('areass', one, 1); call('Answers', one, 1)

def maps():
    # example 14 and the limits of a map
    FIRST = [cell(1, 9_000_000, (4, 1, 2)), cell(1, 9_000_000, (4, 2, 0)), cell(1, 9_004_999, B3), cell(1, 9_000_000, B0)]
    same(call('areas', lines([[2, 1]] + FIRST)), '1 1 900 900 0 0 0 900 0 0 0 900 0 0 900 1800\n2 1' + f' {M}' * 14 + '\n', '14')
    same(call('areas', lines([[1, 1], cell(1, 9_005_000, B3)])), '1 1' + ' 0' * 12 + ' 901 0\n', 'half a square metre'); same(call('areas', '1 1\n'), '1 1' + f' {M}' * 14 + '\n', 'no pixel')
    def bad(at, why, *l, head=(1, 1)): same(call('areas', lines([head, *l])), f'refused {at} {why}\n', f'map refused {at} {why}')
    ok = cell(1, 1, B3)
    for h, why in [((0, 1), 20), ((1_000_001, 1), 20), ((1, 0), 20), ((1, 61), 20), ((1,), 20), ((1, 1, 1), 20), (('x', 1), 1)]: bad(1, why, ok, head=h)
    same(call('areas', ''), 'refused 1 20\n', 'an empty map'); bad(2, 21, cell(-1, 1, B3)); bad(3, 21, ok, cell(2, 1, B3)); bad(2, 22, cell(1, 0, B3)); bad(2, 22, cell(1, 10**11 + 1, B3)); bad(2, 23, cell(1, 1, B3, B3)); bad(2, 23, cell(1, 1))
    bad(2, 2, []); bad(2, 2, [1]); bad(2, 2, [1, 1, 2]); bad(2, 2, [1, 1, 0, 1, 3, M]); bad(2, 2, [1, 1, 0, 1, 3, M, M, 0]); bad(2, 1, ['x']); bad(2, 2, [1, 1, 0, -1]); bad(2, 23, [1, 1, 0, 1000] + [3, M, M] * 1000); bad(2, 2, [1, 1, 0, 1001] + [3, M, M] * 1001)
    for y in [(3, 2, 0), (3, M, 0), (4, M, M), (4, 1, 0), (4, 1, 6), (4, 2, 1), (4, 5, 0), (4, 0, 0), (5, M, M), (-1, M, M), (0, 1, 1)]: bad(3, 25, ok, cell(1, 1, y))
    raw = pixel([0, 20], None, [500_000, 400_000, 450_000], **A); same(call('areas', lines([[1, 2], [1, 10_000] + raw])), '1 1' + ' 0' * 11 + ' 1 0 0\n1 2 1 0 0 0 0 1' + ' 0' * 7 + ' 1\n', 'a pixel with its lists')
    bad(2, 23, [1, 1] + raw, head=(1, 3)); bad(2, 8, [1, 1] + pixel([0], spread=2)); bad(2, 2, [1, 1] + raw + [0])

def large_map():
    # an input of 510 MB
    big = cell(0, 10**11, B3); text = lines([[1, 1]]) + (say(big) + '\n') * 10**7 + lines([cell(1, 1, B3)])
    same(call('areas', text), f'refused {10**7 + 2} 24\n', '10^18 and one more, most of it in no watershed'); same(call('areas', text[:text.rindex('\n', 0, -1) + 1]), '1 1' + f' {M}' * 14 + '\n', '10^18'); del text

def made_up():
    # made-up lines against the rule in Python
    def made(end=None):
        y = pick([1, 2, 3, 4, 5, 6, 8, 12, 21, 60]) if end is None else end + R.randint(0, 2); way = R.randrange(4); top = pick([1, 3, 10, 1000, 10**7])
        edge = pick([1, 500, 577, 578, 1000, 1000, 1732, 1733, 10_000]) if way == 0 else pick([1, 2, 5, 10, 1000]) if way == 3 else pick([-5, 0, 1, 5])
        index = [M if R.random() < .1 else R.randint(0, top) if way == 0 else pick([edge, -edge, edge + 1, edge - 1, 1 - edge, 0, -10**8, 10**8]) for _ in range(y)]
        b = pick([20, 100, 500_000, 999_999]); green = [M if R.random() < .06 else min(10**6, max(0, pick([b, b, b - 1, b + 1, b * 95 // 100, b * 95 // 100 - 1, b * 105 // 100, b * 105 // 100 + 1, 0, R.randint(0, 10**6)]))) for _ in range(y + 1)]
        q = pick([.2, .5, .9, 1]); tree = [M if R.random() < .05 else int(R.random() < q) for _ in range(y)]; start = R.randint(1, y) if R.random() < .3 else 1
        return pixel(index, tree, green, way=way, edge=edge, spread=R.randrange(2), start=start, stop=R.randint(start, y), end=end or (y if R.random() < .5 else R.randint(1, y)), reach=pick([0, 1, 2, 2, 3, 10]), fill=R.randrange(2), latest=R.randrange(2), always=R.randrange(2), least=pick([1, 1, 2, 3, 60]))
    many = [made() for _ in range(20_000)]
    got = call('answers', lines(many)).split('\n')[:-1]; same(len(got), len(many), 'the number of made-up lines')
    for p, r in zip(many, got): same(r, say(second(p)), say(p))
    def three(p): r = second(p); y, e = p[12], p[6]; return [(r[y + e + 5 + 5 * t], r[y + e + 8 + 5 * t], r[y + e + 9 + 5 * t]) for t in range(e)]
    for trial in range(60):
        end = R.randint(1, 6); sheds = pick([1, 2, 5, 40]); cells = [(R.randint(0, sheds), pick([1, 4999, 5000, 9_000_000, 10**11, R.randint(1, 10**7)]), made(end)) for _ in range(R.randint(0, 60))]
        text = lines([[sheds, end]] + [[k, a] + (p if R.random() < .5 else cell(k, a, *three(p))[2:]) for k, a, p in cells]); same(call('areas', text), lines(second_map(sheds, end, [(k, a, three(p)) for k, a, p in cells])), f'map {trial}')

def files():
    OUT.write_bytes(b'9' * 100_000); same(call('answers', one), '500 5 1000\n', 'a longer old output'); call('questions', one, 1); call('', one, 1); call('answers x', one, 1)
    large = (one + '\n') * 400_000; same(call('answers', large), '500 5 1000\n' * 400_000, 'a large file')
    for size in (0, 5, 4096, 70_000): call('answers', large, 3, size)
    call('answers', one, 3, 5); call('areas', lines([[1, 1]]), 3, 0); IN.unlink(); OUT.write_bytes(b'old'); call('answers', None, 3); same(OUT.read_bytes(), b'old', 'the output after a missing input'); IN.mkdir(); call('answers', None, 3); IN.rmdir()
    OUT.unlink(); OUT.mkdir(); call('answers', one, 3); OUT.rmdir(); IN.write_text(one)
    r = os.open(IN.parent, os.O_RDONLY); w = subprocess.run([RUN, 'answers', IN, OUT], stdout=r, stderr=subprocess.PIPE); same(w.returncode, 3, 'no standard output')
    for words, code in ((['answers', IN.with_name('none'), OUT], 3), (['other'], 1)): same(subprocess.run([RUN, *words], stdout=subprocess.PIPE, preexec_fn=lambda: os.close(2)).returncode, code, f'no error channel, {words[0]}')

def one_file():
    # IN and OUT are one file, and IN is a pipe that gives more than it can hold at once
    for word, text, want in [('answers', (one + '\n') * 3, '500 5 1000\n' * 3), ('areas', '1 1\n', '1 1' + f' {M}' * 14 + '\n')]:
        IN.write_text(text); r = subprocess.run([RUN, word, IN, IN], capture_output=True); same((r.returncode, r.stdout, IN.read_bytes().decode()), (0, b'done\n', want), f'{word}: one file for both')
    r = subprocess.run([RUN, 'answers', '/dev/stdin', OUT], input=(one + '\n').encode() * 20_000, capture_output=True); same((r.returncode, r.stdout), (0, b'done\n'), f'a pipe, {r.stderr!r}'); same(OUT.read_bytes().decode(), '500 5 1000\n' * 20_000, 'the output for a pipe')

def many_pieces():
    # many empty lines, each a piece of the output: with the usual stack, and with one of 64 KiB words, which is too small for a loop that keeps something for each piece
    for n, env in [(20_000_000, {}), (3_500_000, dict(OCAMLRUNPARAM='l=64k'))]:
        got = call('answers', '\n' * n, **env); same(len(got), 10 * n, f'{n} empty lines'); same(got == 'refused 2\n' * n, True, f'{n} empty lines, each answer')

PARTS = [large_map, made_up, many_pieces, each_byte, beyond, maps, files, examples, exact, one_file]
def part(f):
    global IN, OUT
    with tempfile.TemporaryDirectory(prefix='hazards-test-') as t: IN, OUT = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; f()
if __name__ == '__main__':
    with ProcessPoolExecutor(min(8, os.cpu_count()), multiprocessing.get_context('fork')) as pool:
        for f, done in [(f, pool.submit(part, f)) for f in PARTS]:
            try: done.result()
            except SystemExit as why: pool.shutdown(cancel_futures=True); sys.exit(f'{f.__name__}: {why}')
    print(f'runner_test: {len(E) + len(RAW) + len(TEXTS) + len(SAME)} examples, 20,000 made-up pixels, 60 maps, files: right')

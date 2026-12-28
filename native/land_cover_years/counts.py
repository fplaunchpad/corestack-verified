"""Counts that section 6 of the rule states for all histories, taken from the program as it runs. Needs `build.sh` first.
Also whole maps against single histories, a file of maps that is cut or has one bad byte, and lines and maps written by hand.

    counts.py                 all
    counts.py hand [RUN]      only what was written by hand, for the program RUN. This is what tests run.ml"""
import itertools, os, pathlib, random, resource, signal, subprocess, sys, tempfile
RUN = pathlib.Path(__file__).resolve().parent.parent/'build/land_cover_years/run'
if len(sys.argv) > 2: RUN = pathlib.Path(sys.argv[2])
KINDS = [1, 2, 6, 7, 8, 12, 13]
MAY = {1: [7, 8, 12, 13], 2: [6], 6: [1, 2, 7, 8, 12, 13], 7: [1, 6, 8, 12, 13], 8: [1, 6, 7, 12, 13], 12: [6, 7, 8, 13], 13: [1, 6, 7, 8, 12]}
TABLE = [int(b in MAY[a]) for a in KINDS for b in KINDS]
kind = lambda c: 2 if 2 <= c <= 4 else 8 if 8 <= c <= 11 else c

def lines(cases):
    out = subprocess.run([RUN, 'lines'], input='\n'.join(' '.join(map(str, c)) for c in cases) + '\n', capture_output=True, text=True, check=True).stdout.split('\n')[:-1]
    assert len(out) == len(cases); return [o if o in ('refused', 'unread') else tuple(map(int, o.split())) for o in out]

def v4(hs, later=0, same=0, again=0):
    return [o[:len(h)] for h, o in zip(hs, lines([[5, later, same, again, *TABLE, len(h), *h, len(h), *[0]*len(h)] for h in hs]))]
def v3(hs, third=0, wet=0, town=0):
    return lines([[4, third, wet, town, len(h), *h, len(h), *[8]*len(h)] for h in hs])

ok = True
def say(what, got, want):
    global ok; ok &= got == want; print(f"{'ok ' if got == want else 'BAD'} {what}: {got}, expected {want}")

def stated():
    six = list(itertools.product([0, 1, 2, 6, 7, 8, 12, 13], repeat=6))
    a = v4(six); kinds = lambda o: tuple(map(kind, o))
    say('histories that change in a second round', sum(kinds(x) != kinds(y) for x, y in zip(a, v4(a))), 1152)
    say('histories that depend on later', sum(x != y for x, y in zip(a, v4(six, later=1))), 3108)
    b = v4(six, again=1); say('histories that change after again', sum(x != y for x, y in zip(b, v4(b, again=1))), 0)
    seven = list(itertools.product(KINDS, repeat=7)); c = v4(seven); d = v4([h[:6] for h in seven])
    say('histories whose year 6 changes with year 7', sum(kind(x[5]) != kind(y[5]) for x, y in zip(c, d)), 68208)
    say('final years that change with year 7', sum(x[:5] != y[:5] for x, y in zip(c, d)), 0)
    old = [1, 2, 6, 7, 8, 12]
    for n, new, again in ((6, 726, 18), (7, None, 213)):
        hs = list(itertools.product(old, repeat=n)); r = v3(hs)
        if new: say(f'version 3, {n} years, histories with a new kind', sum(not set(map(kind, x)) <= set(h) for h, x in zip(hs, r)), new)
        say(f'version 3, {n} years, histories that change in a second run', sum(kinds(x) != kinds(y) for x, y in zip(r, v3(r))), again)

T = '0 0 0 1 1 1 1  0 0 1 0 0 0 0  1 1 0 1 1 1 1  1 0 1 0 1 1 1  1 0 1 1 0 1 1  0 0 1 1 1 0 1  1 0 1 1 1 1 0'
HAND = [  # a line and its answer
 ('1 1 3 7 5 10 4', '1'), ('1 0 0 0 5 10 5', '10'), ('1 0 0 0 5 8 5', '12'), ('1 0 0 0 5 -1 5', '0'), ('1 -1 3 7 6 8 4', '0'), ('1 0 0 0 5 12 4', 'refused'),
 ('2 2010 0 0 0 5 4 1 0 0 0 4 9', '9'), ('2 2017 0 0 0 5 4 1 0 0 0 4 9', '1'), ('2 2010 0 0 0 5 4 9 9 9 9 9 10', '10'), ('2 2017 0 0 0 5 4 9 9 9 9 9 10', 'refused'), ('2 2017 9 9 9 9 9 0 0 0 5 4 10', '10'),
 ('2 2010 0 0 0 5 4 9 9 9.5 9 9 10', 'unread'), ('3 5 5 8 -1', '0'), ('3 5 5 8 11', '11'), ('3 9 10 8 -1', '8'), ('3 13 8 8 -1', 'refused'),
 ('4 1 0 0 7 8 8 12 8 8 8 8 7 9 10 11 8 9 10 11', '8 8 11 8 8 8 8'), ('4 0 0 1 7 8 8 12 8 8 8 8 7 9 10 11 8 9 10 11', '8 8 12 8 8 8 8'), ('4 0 2 0 7 3 3 3 8 3 3 3 7 9 10 11 8 9 10 11', '3 3 3 3 3 3 3'),
 ('4 0 0 0 3 8 13 8 3 0 0 0', 'refused'), ('4 0 0 0 3 8 8 8 2 0 0', 'refused'), ('4 0 0 0 3 8 8 8 3 0 0', 'unread'),
 (f'5 1 0 0 {T} 6 6 7 6 7 12 12 6 9 9 9 9 9 9', '7 7 7 7 12 12 1 1 1 1 1 0'), (f'5 0 1 0 {T} 6 6 7 7 6 6 7 6 9 9 9 9 9 9', '6 6 6 6 6 7 1 1 1 1 1 0'),
 (f'5 0 0 1 {T} 6 6 7 6 7 8 6 6 9 9 9 9 9 9', '6 6 6 6 6 6 1 1 1 1 1 0'), (f'5 0 0 0 {T} 6 0 8 0 8 8 8 6 9 9 9 9 9 9', '0 8 0 8 8 8 1 1 1 1 1 0'),
 (f'5 0 0 0 {T} 6 8 8 1 8 8 8 6 0 0 9 0 0 0', '8 8 9 8 8 8 1 1 1 1 1 0'), (f'5 2 0 0 {T} 6 8 8 1 8 8 8 6 0 0 9 0 0 0', 'refused'), (f'5 0 0 0 {T} 5 8 8 1 8 8 5 0 0 9 0 0', 'refused'),
 ('', 'unread'), ('  ', 'unread'), ('1 0 0 0 5 10.4', 'unread'), ('1 1 0 0 0 8 0 # 3 abc', 'unread'), ('1 1 0 0 0 8 0,', 'unread'), ('1 1 0 0 0 +8 0', 'unread'), ('1 1 0 0 0 8- 0', 'unread'), ('1 1 0 0 0 - 8 0', 'unread'),
 ('\t', 'unread'), ('1 0 0 0 5 -01 5', '0'), ('1 0 0 0 5 0000000000000000000008 5', '12'), ('2 -99999999999999999999 0 0 0 5 4 0 0 0 0 0 9', '9'), ('2 99999999999999999999 0 0 0 0 0 0 0 0 5 4 9', '9'),
 ('\t1  001 -0 0 0 8 007 \r', '1'), ('1 1 0 0 0 8', 'unread'), ('1 1 0 0 0 8 0 0', 'unread'), ('6 1 0 0 0 8 0', 'unread'), ('1 0 0 0 5 99999999999999999999 4', 'refused')]
PIXELS = [('6 7 6 7 8 6', '9 9 9 9 9 9', '6 6 6 6 6 6'), ('1 7 1 8 7 1', '9 9 9 9 9 9', '1 1 1 1 1 1'), ('0 0 0 0 0 0', '0 0 0 0 0 0', '0 0 0 0 0 0'), ('8 8 1 8 8 8', '0 0 11 0 0 0', '8 8 11 8 8 8'), ('3 3 4 4 3 2', '0 0 0 0 0 0', '3 3 4 4 3 2')]
numbers = lambda text: bytes(map(int, text.split()))

def runs(*words, **more):
    """The program with 20 seconds to end. One that does not end has the exit code None."""
    try: return subprocess.run([RUN, *words], **{'capture_output': True, 'timeout': 20, **more})
    except subprocess.TimeoutExpired: return subprocess.CompletedProcess(words, None, b'', b'')
def full():
    """No file may get longer than 5 bytes, as on a full disk."""
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (5, 5))

def hand():
    start = lambda text: runs('lines', input=text.encode('latin-1'))
    text = ''.join(l + '\n' for l, _ in HAND); right = ''.join(a + '\n' for _, a in HAND).encode()
    r = start(text); say('lines written by hand', (r.returncode, r.stdout == right), (0, True))
    if r.stdout != right: print(*[(l, a, g) for (l, a), g in zip(HAND, r.stdout.decode('latin-1').split('\n')) if a != g], sep='\n')
    say('the last line without an end', start(text[:-1]).stdout == right, True); say('no line at all', (start('').returncode, start('').stdout), (0, b''))
    say('bytes that are no text', start('1 1 0 0 0 8 \xff0\n1 1 0 0 0 8 0\n').stdout, b'unread\n1\n')
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); map_ = lambda a, b, **more: runs('map', a, b, **more)
        first = numbers('6 0 0 1 ' + T); data = first + b''.join(numbers(y + ' ' + c) for y, c, _ in PIXELS); (t/'in').write_bytes(data)
        r = map_(t/'in', t/'out'); say('a map of five pixels', (r.returncode, r.stdout, (t/'out').read_bytes()), (0, b'5 pixels, 6 years\n', numbers('1 1 1 1 1 0 ' + ' '.join(o for *_, o in PIXELS))))
        (t/'bad').write_bytes(b'\7' + data[1:]); r = map_(t/'bad', t/'none'); say('a refused map', (r.returncode, r.stdout, (t/'none').exists()), (2, b'refused\n', False))
        r = map_(t/'missing', t/'none'); say('a file that is missing', (r.returncode, r.stdout, (t/'none').exists()), (3, b'', False))
        r = map_(t/'in', t/'no folder/out'); say('a file that cannot be written', (r.returncode, r.stdout), (3, b''))
        silent = lambda *w: subprocess.run([RUN, *w], stdout=subprocess.PIPE, preexec_fn=lambda: os.close(2)).returncode
        say('the exit code with standard error closed', [silent('map', t/'missing', t/'none'), silent('other')], [3, 1])
        say('the reason goes to standard error', [b'missing' in map_(t/'missing', t/'none').stderr, b'no folder' in map_(t/'in', t/'no folder/out').stderr], [True, True])
        (t/'long').write_bytes(b'\7' * 200); map_(t/'in', t/'long'); say('an older and longer OUT is replaced', (t/'long').read_bytes() == (t/'out').read_bytes(), True)
        r = map_(t/'in', t/'cut', preexec_fn=full); say('OUT has no room', (r.returncode, r.stdout, r.stderr != b''), (3, b'', True))
        with open(t/'answers', 'wb') as f: r = runs('lines', input=text.encode('latin-1'), capture_output=False, stdout=f, stderr=subprocess.PIPE, preexec_fn=full)
        say('the answers have no room', (r.returncode, r.stderr != b''), (3, True))
        for words in ((), ('other',), ('map',), ('map', t/'in'), ('lines', 'x'), ('map', t/'in', t/'none', 'x')):
            r = runs(*words); say(f'no such command: {len(words)} words', (r.returncode, r.stdout, b'run lines' in r.stderr), (1, b'', True))
    n = 40; say('a line of 40 years within 20 seconds', start(f"5 0 0 0 {T} {n} {'6 ' * n} {n} {'0 ' * n}\n").stdout.split(), [b'6'] * n + [b'1'] * (n - 1) + [b'0'])

def maps():
    rnd = random.Random(1); n, k = 9, 20000
    ys = [[rnd.choice([0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13]) if rnd.random() < .4 else 6 for _ in range(n)] for _ in range(k)]
    cs = [[rnd.choice([0, 8, 9, 10, 11]) for _ in range(n)] for _ in range(k)]
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        def run(data):
            (t/'in').write_bytes(data); (t/'out').unlink(missing_ok=True)
            r = subprocess.run([RUN, 'map', t/'in', t/'out'], capture_output=True, text=True)
            return (r.returncode, r.stdout.strip(), (t/'out').read_bytes() if (t/'out').exists() else None)
        for later, same, again in itertools.product((0, 1), repeat=3):
            data = bytes([n, later, same, again, *TABLE]) + b''.join(bytes(y) + bytes(c) for y, c in zip(ys, cs))
            code, _, out = run(data)
            one = lines([[5, later, same, again, *TABLE, n, *y, n, *c] for y, c in zip(ys, cs)])
            say(f'map {later}{same}{again} as single histories', code == 0 and out == bytes(one[0][n:]) + b''.join(bytes(o[:n]) for o in one), True)
        bad = bytearray(data); bad[53 + 2*n*777 + 4] = 5
        for what, d in (('one byte 5', bad), ('one byte short', data[:-1]), ('one byte more', data + b'\0'), ('empty', b''), ('n = 5', b'\5' + data[1:]), ('n = 41', b'\51' + data[1:])):
            say(f'{what} is refused', run(bytes(d)), (2, 'refused', None))
        say('no pixel at all', run(data[:53]), (0, '0 pixels, 9 years', bytes([1]*8 + [0])))
hand()
if len(sys.argv) < 2: stated(); maps()
sys.exit(not ok)

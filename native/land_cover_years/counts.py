"""Counts that section 6 of the rule states for all histories, taken from the program as it runs. Needs `build.sh` first.
Also whole maps against single histories, and a file of maps that is cut or has one bad byte."""
import itertools, pathlib, random, subprocess, sys, tempfile
RUN = pathlib.Path(__file__).resolve().parent.parent/'build/land_cover_years/run'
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
    global ok; ok &= got == want; print(f"{'ok ' if got == want else 'BAD'} {what}: {got}, the rule says {want}")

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
stated(); maps(); sys.exit(not ok)

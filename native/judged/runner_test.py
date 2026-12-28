#!/usr/bin/env python3
"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. This is the only check of
run.ml, and a test and no proof. build.sh runs it."""
import os, pathlib, random, resource, signal, struct, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from files import *
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0
def check(name, got, want):
    global bad, done
    done += 1
    if got != want: bad += 1; print('WRONG', name, str(got)[:300], 'and not', str(want)[:300])
def run(*call, **more):
    """A run that does not end within a minute counts as one with the code -99."""
    more = {'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more
    try: r = subprocess.run([RUN, *map(str, call)], timeout=60, **more); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False
def bytes_of(o): return o.read_bytes() if o.exists() else None
def words(*v): return struct.pack(f'<{len(v)}i', *v)
def small(on): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (on, on))
def stack(words): return dict(os.environ, OCAMLRUNPARAM=f'l={words}')

# No memory: a limit on the addresses of this one run, near the lowest that the system takes. Whether a limit is felt depends on the system, so there are
# several. Each run has to end well, or without memory: by the system of OCaml or with 3, with nothing said and no file. One at least is without memory.
def least():
    low, high = 0, 2**42
    while high - low > 2**20:
        m = (low + high) // 2
        try: resource.setrlimit(resource.RLIMIT_AS, (m, resource.RLIM_INFINITY)); high = m
        except (ValueError, OSError): low = m
    return high
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'; s = 4096; short = 0
    # The rest of the file is zeros: maps without a pixel inside.
    with open(i, 'wb') as f: f.write(struct.pack('<17q', s, s, 2, 1, 0, *[s] * 12)); f.truncate(136 + 24 * s * s)
    well = run(i, o); check('with memory', (well[0], well[2], len(bytes_of(o) or b'')), (0, False, 8 * s * s))
    for more in (32, 64, 96, 128, 192, 256, 384):
        o.unlink(missing_ok=True); got = run(i, o, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (least() + more * 2**20, resource.RLIM_INFINITY)))
        if got == well: continue
        short += 1; check(f'no memory, {more}', (got[0] in (3, -signal.SIGABRT), *got[1:], o.exists()), (True, b'', True, False))
    check('one run at least without memory', short > 0, True)

with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    # One row of three pixels: two in the cell (0, 0) and one in (0, 1). The second is lost, the third is not known.
    two = {'late': [0, 1, -1], 'density': [100, P, 7], 'first': [1, 1, 0]}; i.write_bytes(packed(1, 3, two))
    page = b'side 4\nfound 2\nkept 1\ncell 1 0 0 2\nresidual 1 2 625000000 625000100 100\nunjudged 1\neligible 1250000000\nobserved 625000000\npredicted 625000100\ndifference 100\nerror 0\nobserved_share 500000\npredicted_share 500000\n'
    want = words(1, 1, 0, 1, 3, -1); good = i.read_bytes()
    check('exact bytes', (run(i, o), bytes_of(o)), ((0, page, False), want))
    o.write_bytes(b'x' * 1000); check('a longer file from before', (run(i, o), bytes_of(o)), ((0, page, False), want))
    check('the same file for both', (run(i, i), bytes_of(i)), ((0, page, False), want)); i.write_bytes(good)
    o.unlink(); check('a pipe to read', (run('/dev/stdin', o, input=good), bytes_of(o)), ((0, page, False), want))
    r = subprocess.run(f'cat "{i}" | "{RUN}" /dev/stdin /dev/stdout | cat', shell=True, capture_output=True); check('pipes on both sides', r.stdout, want + page)
    # Refused: the file from before stays as it is, and without one there is none.
    for why, b in (('length', b''), ('length', good + b'\0'), ('rows', packed(0, 3, {})), ('period', packed(1, 3, two, period=0)), ('size late', packed(1, 3, two, sizes={'late': (3, 1)})), ('value density', packed(1, 3, two | {'density': P + 1}))):
        i.write_bytes(b); o.write_bytes(b'before'); check(f'refused {why}', (run(i, o), bytes_of(o)), ((2, f'refused {why}\n'.encode(), False), b'before'))
        o.unlink(); check(f'refused {why}, no file', (run(i, o), o.exists()), ((2, f'refused {why}\n'.encode(), False), False))
        check(f'refused {why}, one file', (run(i, i), bytes_of(i)), ((2, f'refused {why}\n'.encode(), False), b))
    # Words and files.
    i.write_bytes(good)
    for call in ((), (i,), (i, o, 'more')): check(f'{len(call)} words', (run(*call), o.exists()), ((1, b'', True), False))
    check('no such file', (run(t / 'none', o), o.exists()), ((3, b'', True), False)); check('a folder to read', (run(t, o), o.exists()), ((3, b'', True), False))
    o.write_bytes(b'before'); check('no such file, and a file OUT from before', (run(t / 'none', o), bytes_of(o)), ((3, b'', True), b'before')); o.unlink(missing_ok=True)
    check('a folder to write', run(i, t), (3, b'', True)); check('no folder to write in', run(i, t / 'none' / 'out'), (3, b'', True))
    # Standard error that is closed, full or not read: the codes are the same. The signal comes before the exception where the system sends one.
    i.write_bytes(good); r, unread = os.pipe(); os.close(r); full = open(t / 'said', 'wb')
    for name, how in (('closed', dict(preexec_fn=lambda: os.close(2))), ('full', dict(stderr=full, preexec_fn=lambda: small(0))), ('unread', dict(stderr=unread, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False))):
        for what, call, code in (('no such file', (t / 'none', o), 3), ('a folder to write', (i, t), 3), ('one word', (i,), 1)):
            check(f'standard error {name}, {what}', run(*call, **how)[:2], (code, b''))
    os.close(unread); full.close()
    check('standard output closed', run(i, o, preexec_fn=lambda: os.close(1))[0], 3)
    # No room, as on a full disk: neither in the first block of the file nor in a later one. Nothing is said.
    for room in (0, 3, 23): check(f'room for {room} of 24 bytes', run(i, o, preexec_fn=lambda: small(room)), (3, b'', True))
    n = 100_000; i.write_bytes(packed(1, n, {}))
    for room in (8 * n - 1, 65_536, 10): check(f'room for {room} bytes', run(i, o, preexec_fn=lambda: small(room)), (3, b'', True))
    check('room for all', run(i, o, preexec_fn=lambda: small(8 * n))[::2], (0, False))
    # No room for the page: a pipe that nobody reads, for a short page and a long one, and a file without room.
    for b in (good, packed(1, n, {})):
        i.write_bytes(b); r, w = os.pipe(); os.close(r); check('nobody reads the page', run(i, o, stdout=w)[0] in (3, -signal.SIGPIPE), True); os.close(w)
        with open(t / 'page', 'wb') as f: check('no room for the page', run(i, o, stdout=f, preexec_fn=lambda: (f.seek(8 * n - 100), small(8 * n)))[::2], (3, True))
    # Larger maps with all numbers mixed, against [model]: nothing in run.ml may depend on the length of a file or on what it holds.
    rng = random.Random(20261229)
    for h, w, period, hectares, whole in ((300, 200, 1, 1, 0), (300, 200, 2, 7, 1), (200, 300, 1, 3, 1), (1000, 1000, 1, 2, 0), (1000, 1000, 2, 30, 0)):
        many = lambda values, weights: rng.choices(values, weights, k=h * w)
        f = dict(h=h, w=w, period=period, hectares=hectares, whole=whole, inside=many((0, 1), (1, 20_000)), start=many((-1, 0, 1), (1, 2, 6)), density=many((-2, -1, 0, 1, 7, P // 2, P - 1, P, 123_456_789), (1,) * 9))
        for m in ('first', 'early', 'late'): f[m] = many((-1, 0, 1), (1, 6, 3))
        i.write_bytes(packed(h, w, f, period, hectares, whole)); code, page, err = run(i, o); want = model(f)
        check(f'{h} by {w} mixed', (code, err, page.decode()), (0, False, want[0])); check(f'{h} by {w} mixed, maps', bytes_of(o) == words(*want[1], *want[2]), True)
        check(f'{h} by {w} mixed, pixels with a number and without', 0 < max(want[1]) and 0 in want[1], True)
    # Many rows and columns, and many cells, on a small stack. The limit is in words of 8 bytes, as OCaml has a stack of its own that `ulimit -s` does not touch.
    n = 1_000_000
    for h, w in ((1, n), (n, 1), (1000, 1000)):
        i.write_bytes(packed(h, w, {'first': 1})); code, page, err = run(i, o, env=stack(1000)); out = bytes_of(o) or b''; lines = page.split(b'\n'); k = 249_999 if h * w != h * h else 249 ** 2
        check(f'{h} by {w} on a small stack', (code, err, lines[2:3], len(lines), len(out), out[4 * n:] == words(1) * n), (0, False, [f'kept {k}'.encode()], 12 + 2 * k, 8 * n, True))
    # Only the last cell is kept, so the page passes over 249,999 others in one step.
    i.write_bytes(packed(1, n, {'inside': [0] * (n - 5) + [1] * 5})); code, page, err = run(i, o, env=stack(1000)); check('many cells that are not kept', (code, err, page.split(b'\n')[2:5]), (0, False, [b'kept 1', b'cell 1 0 249999 3', b'residual 1 3 0 0 0']))
    i.write_bytes(good)
    for l in (65, 75, 90): check(f'a stack of {l} words, which is too small', run(i, o, env=stack(l))[::2], (3, True))
    # The most pixels, with the largest sums: more than 2^53, and a quotient whose parts are above 2^63. One pixel is lost, the one before the last. The cells have 1,000,000 ha.
    s = 4096; n = s * s; one, none, full = words(1), words(0), words(P)
    i.write_bytes(struct.pack('<17q', s, s, 2, 1_000_000, 0, *[s] * 12) + one * n + one * n + one * n + none * n + none * (n - 2) + one + none + full * n)
    code, page, err = run(i, o); out = bytes_of(o) or b''; row = none * 2000 + one * 2096
    check('the most pixels', (code, err, page.decode()), (0, False, f'side 4000\nfound 4\nkept 1\ncell 1 1 1 {2096**2}\nresidual 1 {2096**2} {P} {2096**2 * P} {(2096**2 - 1) * P}\nunjudged 0\neligible {n * P}\nobserved {P}\npredicted {n * P}\n'
          f'difference {(n - 1) * P}\nerror {(n - 1) * 10**6}\nobserved_share 0\npredicted_share 1000000\n'))
    check('the most pixels, maps', out == none * s * 2000 + row * 2096 + one * (n - 2) + words(3, 1), True)
    # One byte more than the largest file that is accepted: all of it is read.
    with open(i, 'ab') as f: f.write(b'\0')
    check('the most pixels and one byte more', run(i, o), (2, b'refused length\n', False))
print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

#!/usr/bin/env python3
"""The built program on files, from their bytes to the bytes that it writes and its exit code. This is the only check of run.ml, and a test and
no proof. build.sh runs it.

    python3 native/trees/runner_test.py [PROGRAM]
"""
import os, pathlib, resource, signal, struct, subprocess, sys, tempfile
RUN = str(pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1] / 'build/trees_proof/trees').resolve())
bad = done = 0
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
def file(entry, h, d, args, *maps): return struct.pack('<8q', entry, h, d, *(args + [0] * 5)[:5]) + b''.join(struct.pack(f'<{len(m)}i', *m) for m in maps)
def small(on): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (on, on))

with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    i.write_bytes(file(212, 2, 2, [0, 1, 1], [0, 1, 2, -1_000_000], [1, 0, -1_000_000, 1]))
    want = b'\x00\x00\x00\x00' b'\xf1\xd8\xff\xff' b'\xc0\xbd\xf0\xff' b'\x02\x00\x00\x00'
    check('exact bytes', (run(i, o), o.read_bytes()), ((0, b'made 2 2\n', False), want))
    o.write_bytes(b'x' * 100); check('a longer file from before', (run(i, o), o.read_bytes()), ((0, b'made 2 2\n', False), want))
    check('the same file for both', (run(i, i), i.read_bytes()), ((0, b'made 2 2\n', False), want))
    wide = file(206, 1, 12, [1, 1], *[list(range(1, 13))] * 3); i.write_bytes(wide); check('a line with two digits', (run(i, o), o.read_bytes()), ((0, b'made 1 12\n', False), wide[64:112]))
    # Every value of a byte in each of the four of a pixel, with the class 51 around it. And in OUT the bytes of every class that is kept.
    forest = {51, 52, 61, 62, 71, 72, 81, 82, 91, 92, 185}
    other = {10, 11, 12, 20, 120, 121, 122, 130, 140, 150, 152, 153, 181, 182, 183, 184, 186, 187, 190, 200, 201, 202, 210, 220}
    cells = [b[:k] + bytes([x]) + b[k + 1:] for b in [b'\x33\0\0\0'] for k in range(4) for x in range(256)]
    i.write_bytes(file(182, 4, 256, []) + b''.join(cells)); numbers = [int.from_bytes(b, 'little', signed=True) for b in cells]
    check('every byte in a map', (run(i, o), o.read_bytes()), ((0, b'made 4 256\n', False), b''.join((1 if v in forest else 0 if v in other else -1_000_000).to_bytes(4, 'little', signed=True) for v in numbers)))
    for name, code, call in (('a missing file', 3, (t / 'none', o)), ('other words', 1, ())): check(f'no error channel, {name}', run(*call, stderr=None, preexec_fn=lambda: os.close(2))[0], code)
    # Refused: the file from before stays as it is, and without one there is none.
    good = file(218, 1, 1, [], [0], [1])
    for why, b in (('length', b''), ('entry', file(1, 1, 1, [])), ('grid', file(218, 0, 1, [])), ('argument', file(218, 1, 1, [1], [0], [1])), ('length', good + b'\0'), ('value', file(218, 1, 1, [], [0], [3])), ('row', struct.pack('<11qi', 217, 1, 1, 8, 0, 0, 1, 0, 999, 1000, 1, 1))):
        i.write_bytes(b); o.write_bytes(b'before'); check(f'refused {why}', (run(i, o), o.read_bytes()), ((2, f'refused {why}\n'.encode(), False), b'before'))
        o.unlink(); check(f'refused {why}, no file', (run(i, o), o.exists()), ((2, f'refused {why}\n'.encode(), False), False))
    # Words and files.
    i.write_bytes(good)
    for words in ((), (i,), (i, o, 'more')): check(f'{len(words)} words', (run(*words), o.exists()), ((1, b'', True), False))
    check('no such file', (run(t / 'none', o), o.exists()), ((3, b'', True), False)); check('a folder to read', (run(t, o), o.exists()), ((3, b'', True), False))
    check('a folder to write', run(i, t), (3, b'', True)); check('no folder to write in', run(i, t / 'none' / 'out'), (3, b'', True))
    # No room: neither in the first block of the file nor in a later one. Nothing is said to be made.
    check('no room for four bytes', run(i, o, preexec_fn=lambda: small(3)), (3, b'', True))
    n = 100_000; i.write_bytes(file(182, 1, n, [], [51] * n))
    for room in (4 * n - 1, 65_536, 10): check(f'room for {room} bytes', run(i, o, preexec_fn=lambda: small(room)), (3, b'', True))
    check('room for all', run(i, o, preexec_fn=lambda: small(4 * n)), (0, f'made 1 {n}\n'.encode(), False))
    # No room for the line: a pipe that nobody reads.
    r, w = os.pipe(); os.close(r); check('nobody reads the line', run(i, o, stdout=w)[0] in (3, -signal.SIGPIPE), True); os.close(w)
    with open(t / 'line', 'wb') as f: check('no room for the line', run(i, o, stdout=f, preexec_fn=lambda: (f.seek(4 * n - 2), small(4 * n)))[::2], (3, True))
    # A large file, with one patch over all of it and with a snake.
    h, d = 1000, 2000; ground = struct.pack('<3q', 1000, 1000, 1) * h; row = b'\1\0\0\0' * d; turn = b'\1\0\0\0' + b'\0\0\0\0' * (d - 1), b'\0\0\0\0' * (d - 1) + b'\1\0\0\0'
    for name, m, tail in (('one patch', row * h, []), ('a snake', b''.join(row if r % 2 == 0 else turn[r % 4 // 2] for r in range(h)), None)):
        pixels = m.count(b'\1'); i.write_bytes(struct.pack('<8q', 217, h, d, 4, 1, 0, pixels, 0) + ground + m); got = run(i, o)
        check(name, (got, o.read_bytes() == b''.join(b'\1\0\0\0' if m[k] else b'\2\0\0\0' for k in range(0, len(m), 4))), ((0, b'made 1000 2000\n', False), True))
        i.write_bytes(struct.pack('<8q', 217, h, d, 4, 1, 0, pixels + 1, 0) + ground + m); run(i, o); check(name + ', one cm2 short', o.read_bytes() == b''.join(b'\0\0\0\0' if m[k] else b'\2\0\0\0' for k in range(0, len(m), 4)), True)
# The stack. The limit is in words of 8 bytes and in OCAMLRUNPARAM, as OCaml has a stack of its own that `ulimit -s` does not touch. A million rows and
# a million pixels need little of it. A window of 2,001 rows needs more than 1,000 words: this ends with 3, and not with 2 as a refusal does.
def stack(words): return dict(os.environ, OCAMLRUNPARAM=f'l={words}')
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'; n = 1_000_000; row = struct.pack('<3q', 1000, 1000, 1)
    i.write_bytes(struct.pack('<8q', 217, n, 1, 8, 1, 0, n, 0) + row * n + b'\1\0\0\0' * n)
    check('a million rows on a small stack', (run(i, o, env=stack('100k')), bytes_of(o) == b'\1\0\0\0' * n), ((0, b'made 1000000 1\n', False), True)); o.unlink(missing_ok=True)
    i.write_bytes(struct.pack('<8q', 207, 3, 1, 8, 1, 1, 1, 1_000_000) + row * 3 + struct.pack('<3i', 0, 1, 1))
    check('a stack that is too small', (run(i, o, env=stack(1000)), o.exists()), ((3, b'', True), False)); check('and one that is not', run(i, o), (0, b'made 3 1\n', False))
    # IN is a pipe, whose length cannot be asked for.
    b = file(218, 1, 1, [], [0], [1]); check('a pipe to read', (run('/dev/stdin', o, input=b), bytes_of(o)), ((0, b'made 1 1\n', False), b'\2\0\0\0'))
    # Many pixels: one row of 6,000,000 for 217, which asks for all three arrays, and below 30,000,000 for 182, as many as the run without memory has.
    n = 6_000_000; i.write_bytes(struct.pack('<8q', 217, 1, n, 8, 1, 1, n, 0) + row + b'\1\0\0\0' * n); check('six million pixels in a patch', (run(i, o), bytes_of(o) == b'\1\0\0\0' * n), ((0, f'made 1 {n}\n'.encode(), False), True))
# No memory: a limit on the addresses of this one run, as low as the system takes it. The system of OCaml ends it, or it ends with 3.
def least():
    low, high = 0, 2**42
    while high - low > 2**20:
        m = (low + high) // 2
        try: resource.setrlimit(resource.RLIMIT_AS, (m, resource.RLIM_INFINITY)); high = m
        except (ValueError, OSError): low = m
    resource.setrlimit(resource.RLIMIT_AS, (high, resource.RLIM_INFINITY))
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'; n = 30_000_000; i.write_bytes(file(182, 1, n, []) + b'\x33\0\0\0' * n)
    check('thirty million pixels', (run(i, o), bytes_of(o) == b'\1\0\0\0' * n), ((0, f'made 1 {n}\n'.encode(), False), True)); o.unlink(missing_ok=True)
    got = run(i, o, preexec_fn=least); check('no memory', (got[0] in (3, -signal.SIGABRT), *got[1:], o.exists()), (True, b'', True, False))
print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

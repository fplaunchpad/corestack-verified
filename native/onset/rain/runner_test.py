#!/usr/bin/env python3
"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM

This is the only check of run.ml, and a test and no proof."""
import os, pathlib, resource, signal, subprocess, sys, tempfile
from files import *
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0


def check(name, got, want):
    global bad, done
    done += 1
    if got != want: bad += 1; print('WRONG', name, str(got)[:300], 'and not', str(want)[:300])


def run(*call, **more):
    """The exit code, what is printed, and whether something is said of an error. A run of more than a minute has the code -99."""
    more = {'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more
    try: r = subprocess.run([RUN, *map(str, call)], timeout=60, **more); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False


def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
def stack(words): return dict(os.environ, OCAMLRUNPARAM=f'l={words}')   # words of 8 bytes: OCaml has a stack of its own, which ulimit does not touch


box = [[[(-7200, -3600), (7200, -3600), (7200, 3600), (-7200, 3600)]]]
def map_of(h, w): return pack(regions(0, 0, h, w, [1] * (h * w), [(3, box)], [box]))
wet = [[15000] * 12] * 117
OK, REFUSED, FAILED = (0, b'', False), (2, b'', False), (3, b'', True)
with tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR')) as t:
    t = pathlib.Path(t); i, o = t / 'in', t / 'out'
    three = onset(1981, 740, 5140, 1, 2, [0, 4], [0, 1], [wet], [[[500, 500]] * 117]); four = [(1, [1] + [0] * 27, [[3] + [0] * 27])]
    for name, numbers, want in [('regions', regions(0, 0, 2, 2, [1, 0, 1, 1], [(3, box)], [box]), b'3 1\n0 0\n3 1\n3 1\n'), ('onset', three, b'15\n-\n21 21 22 1\n'), ('deviation', deviation(four), b'-6667 2 -200 3\n'),
                                ('missing', deviation([(1, [-1] * 28, [[1] * 28])]), b'-1000000 -1 0 0\n'), ('older', older([[0] * 365]), b'18 127 1 0\n'), ('zone', zone([[[(82, 27), (83, 27), (83, 28)]]], unit=1), b'4 65\n')]:
        i.write_bytes(pack(numbers)); o.write_bytes(b'x' * 1000); check(name, (run(i, o), o.read_bytes()), (OK, want))
        check(name + ', one file for both', (run(i, i), i.read_bytes()), (OK, want))
        check(name + ', a pipe to read', (run('/dev/stdin', o, input=pack(numbers)), o.read_bytes()), (OK, want))
    for why, numbers in [(0, []), (0, [7]), (1, regions(-1, 0, 1, 1, [1], [], [])), (2, regions(0, 0, 1, 1, [2], [], [])), (3, regions(0, 0, 1, 1, [1], [(8, [])], [])), (4, regions(0, 0, 1, 1, [1], [(1, [[[(9999, 0)]]])], [])), (5, regions(0, 0, 1, 1, [1], [], [])),
                         (6, three[:-1] + [-2]), (3, zone([], unit=1)), (7, onset(1981, 740, 5140, 1, 1, [4], [1], [[[0] * 12] * 117], [[[0]] * 117]))]:
        i.write_bytes(pack(numbers)); o.write_bytes(b'before'); check(f'refused {why}', (run(i, o), o.read_bytes()), (REFUSED, f'refused {why}\n'.encode()))
    i.write_bytes(pack(three) + b'\0'); check('a byte too many', (run(i, o), o.read_bytes()), (REFUSED, b'refused 0\n'))
    # Every byte in each place of a number, against Python: the number is the season's rain of a deviation whose normal is 1. Beyond the range it is refused.
    for k in range(8):
        for x in (0, 1, 63, 64, 127, 128, 191, 192, 254, 255):
            for fill in (b'\0', b'\xff'):
                raw = fill * k + bytes([x]) + fill * (7 - k); v = int.from_bytes(raw, 'little', signed=True)
                b = pack(deviation([(1, [7] + [0] * 27, [[1] + [0] * 27])])); b = b[:72] + raw + b[80:]; i.write_bytes(b); got = run(i, o)[0], o.read_bytes()
                check(f'the bytes of {v}', got, (2, b'refused 4\n') if not -1 <= v <= 2_000_000 else (0, b'-1000000 -1 0 0\n') if v < 0 else (0, f'{10_000 * (v - 1)} {0 if v else 2} {100 * (v - 1)} 1\n'.encode()))
    # Words and files.
    i.write_bytes(pack(three)); o.unlink()
    for words in ((), (i,), (i, o, 'more')): check(f'{len(words)} words', (run(*words), o.exists()), ((1, b'', True), False))
    check('no such file', (run(t / 'none', o), o.exists()), (FAILED, False)); check('a folder to read', (run(t, o), o.exists()), (FAILED, False))
    check('a folder to write', run(i, t), FAILED); check('no folder to write in', run(i, t / 'none' / 'out'), FAILED)
    # With nowhere to say what is wrong the exit code is the same.
    def closed(): os.close(2)
    for name, call, code in (('no such file', (t / 'none', o), 3), ('wrong words', (i,), 1), ('no folder to write in', (i, t / 'none' / 'out'), 3)):
        check(name + ', the error channel is closed', run(*call, stderr=None, preexec_fn=closed), (code, b'', False))
        with open(t / 'said', 'wb') as said: check(name + ', the error channel is full', (run(*call, stderr=said, preexec_fn=lambda: small(0)), (t / 'said').stat().st_size), ((code, b'', False), 0))
    # The answer is there for a file of any size: zeros, of which the first is no question.
    for size in (*range(2050), 4096, 88_888, 10 ** 6, 5 * 10 ** 7, 12 * 10 ** 7):
        i.write_bytes(b'\0' * size); check(f'{size} zeros', (run(i, o), o.read_bytes()), (REFUSED, b'refused 0\n'))
    # Very many lines, on a small stack too. The answer is right in each of them.
    h, w = 700, 700; i.write_bytes(map_of(h, w)); want = b'3 1\n' * (h * w)
    check('490,000 lines', (run(i, o), o.read_bytes() == want), (OK, True))
    for room in (len(want) - 1, 65_536, 3): check(f'room for {room} bytes', run(i, o, preexec_fn=lambda: small(room)), FAILED)
    check('room for all', run(i, o, preexec_fn=lambda: small(len(want))), OK)
    # A full stack ends with 3, and not with 2 as a refusal does.
    # OUT is not touched before the answer is there.
    o.write_bytes(b'before'); check('a stack that is too small', (run(i, o, env=stack(1000)), o.read_bytes()), (FAILED, b'before'))
    i.write_bytes(map_of(1000, 1000)); check('a million lines', (run(i, o), o.read_bytes() == b'3 1\n' * 10 ** 6), (OK, True))
print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

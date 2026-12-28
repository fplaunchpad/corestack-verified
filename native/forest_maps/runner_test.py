#!/usr/bin/env python3
"""The built program on files, from their bytes to the bytes that it writes and its exit code: python3 -I runner_test.py PROGRAM

This is the only check of run.ml, and a test and no proof."""
import math, os, pathlib, resource, signal, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); from forms import *
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0
def check(name, got, want):
    global bad, done
    done += 1
    if got != want: bad += 1; print('WRONG', name, str(got)[:300], 'and not', str(want)[:300])
def run(*call, **more):
    """A run that does not end within two minutes counts as one with the code -99."""
    more = {'stdout': subprocess.PIPE, 'stderr': subprocess.PIPE} | more
    try: r = subprocess.run([RUN, *map(str, call)], timeout=120, **more); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False
def has(f): return f.read_bytes() if f.exists() else b'(no file)'
def small(on): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (on, on))
def stack(words): return dict(os.environ, OCAMLRUNPARAM=f'l={words}')
P = dict(dx=25_000, dy=25_000)
# For each program a small file, its page and its bytes, written out here.
MAPS = maps_file('metres', 1, 2, [[1, 1], [7, 300], [1, 0], [1, 0], [0, -1]], **P)
PIXELS = (b'\1' b'\7\0\0\0' b'\1\1\0' b'\1\1\0' b'\0\0\0' b'\1\1\0' b'\1\1\0' b'\0\0\0' b'\1\1\0' b'\1\1\0' b'\x19\0\0\0' b'\x19\0\0\0' b'\0\0\0\0'
          b'\1' b'\x2c\1\0\0' b'\0\0\xff' b'\0\0\xff' b'\0\0\0' b'\2\xff\xff' b'\2\xff\xff' b'\0\0\0' b'\2\xff\xff' b'\2\xff\xff' b'\0\0\0\0' b'\0\0\0\0' b'\xff\xff\xff\xff')
ALL = {'maps': (MAPS, b'made 1 2\nsure true\nthreshold 37\n', b'\0\0\0\0' b'\0\0\0\0' b'\1\0\0\0' + PIXELS),
       'classes': (classes_file(30, 1000, [0, 500, -1, 1000, 7], [1, 1, 1, 1, 0]), b'made 5 1000\n', b'\1\x0d\xff\x1e\0'),
       'slope': (slope_file(2, 2, [30_000]*2, [30_000]*2, [0, 300, 0, -1_000_000]), b'made 2 2\n', b'\x4f\x16\0\0\1' b'\xc0\xbd\xf0\xff\1' b'\xc0\xbd\xf0\xff\1' b'\xc0\xbd\xf0\xff\1')}
REFUSED = {'maps': (maps_file('metres', 1, 1, [[1], [1], [2], [1], [1]]), b'refused value s1\n'), 'classes': (classes_file(0, 0, [1], [1]), b'refused classes\n'), 'slope': (slope_file(1, 1, [1], [1], [0]), b'refused east\n')}

with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); i, o = t/'in', t/'out'
    mask = os.umask(0); os.umask(mask)
    for word, (data, page, want) in ALL.items():
        i.write_bytes(data); check(f'{word}: exact bytes', (run(word, i, o), has(o)), ((0, page, False), want))
        o.write_bytes(b'x'*1000); check(f'{word}: a longer file from before', (run(word, i, o), has(o)), ((0, page, False), want))
        check(f'{word}: the same file for both', (run(word, i, i), has(i)), ((0, page, False), want)); o.unlink(missing_ok=True)
        # A new file can be read by all that the settings of the caller allow. One from before stays the same file, so another name for it has the bytes too.
        i.write_bytes(data); run(word, i, o); check(f'{word}: who may read', o.stat().st_mode & 0o777 if o.exists() else None, 0o666 & ~mask); (t/'same').unlink(missing_ok=True); o.write_bytes(b'before'); os.link(o, t/'same'); run(word, i, o)
        check(f'{word}: another name for the file', (has(t/'same'), sorted(f.name for f in t.iterdir() if f.name.startswith(('out', 'same')))), (want, ['out', 'same'])); (t/'same').unlink(); o.unlink(missing_ok=True)
        # IN is a pipe, whose length cannot be asked for.
        check(f'{word}: a pipe to read', (run(word, '/dev/stdin', o, input=data), has(o)), ((0, page, False), want))
        r = subprocess.run([RUN, word, '/dev/stdin', '/dev/stderr'], input=data, capture_output=True); check(f'{word}: a pipe to write', (r.returncode, r.stdout, r.stderr), (0, page, want)); o.unlink(missing_ok=True)
        # Refused: the file from before stays as it is, and without one there is none.
        for d, line in (REFUSED[word], (b'', b'refused length\n')):
            i.write_bytes(d); o.write_bytes(b'before'); check(f'{word}: {line}', (run(word, i, o), has(o)), ((2, line, False), b'before'))
            o.unlink(missing_ok=True); check(f'{word}: {line}, no file', (run(word, i, o), o.exists()), ((2, line, False), False))
        # No room for the file or for the page: nothing is said to be made.
        i.write_bytes(data)
        for room in (len(want)-1, 1, 0): check(f'{word}: room for {room} bytes', (run(word, i, o, preexec_fn=lambda: small(room)), has(o)), ((3, b'', True), want[:room]))
        check(f'{word}: room for all', run(word, i, o, preexec_fn=lambda: small(len(want))), (0, page, False))
        with open(t/'line', 'wb') as f: check(f'{word}: no room for the page', run(word, i, o, stdout=f, preexec_fn=lambda: (f.seek(len(want)-2), small(len(want))))[::2], (3, True))
        r, w = os.pipe(); os.close(r); check(f'{word}: nobody reads the page', run(word, i, o, stdout=w)[0] in (3, -signal.SIGPIPE), True); os.close(w); o.unlink(missing_ok=True)
        # With standard error closed no message can be written, and the codes are the same. A refusal and a map need no message.
        shut = lambda: os.close(2); i.write_bytes(data)
        check(f'{word}: no standard error', (run(word, i, o, preexec_fn=shut)[:2], has(o)), ((0, page), want)); o.unlink(missing_ok=True)
        check(f'{word}: no standard error, no such file', run(word, t/'none', o, preexec_fn=shut)[:2], (3, b'')); check(f'{word}: no standard error, other words', run(word, preexec_fn=shut)[:2], (1, b''))
        check(f'{word}: no standard error, no room', run(word, i, o, preexec_fn=lambda: (shut(), small(1)))[:2], (3, b'')); codes = {run(word, i, o, env=stack(l), preexec_fn=shut)[0] for l in range(60, 201, 10)}; check(f'{word}: no standard error, hardly a stack', (3 in codes, 2 in codes), (True, False)); o.unlink(missing_ok=True)
        i.write_bytes(REFUSED[word][0]); check(f'{word}: no standard error, refused', run(word, i, o, preexec_fn=shut)[:2], (2, REFUSED[word][1])); i.write_bytes(data)
        # Words and files.
        for words in ((), (word,), (word, i), (word, i, o, 'more'), ('other', i, o), (word.upper(), i, o), (word + ' ', i, o), (word[:-1], i, o)): check(f'{word}: the words {words[:1]}, {len(words)}', (run(*words), o.exists()), ((1, b'', True), False))
        check(f'{word}: no such file', (run(word, t/'none', o), o.exists()), ((3, b'', True), False)); check(f'{word}: a folder to read', (run(word, t, o), o.exists()), ((3, b'', True), False))
        check(f'{word}: a folder to write', run(word, i, t), (3, b'', True)); check(f'{word}: no folder to write in', run(word, i, t/'none'/'out'), (3, b'', True))
        # A stack that is too small ends with 3, and not with 2 as a refusal does. The limit is in words of 8 bytes, and OCaml has a stack of its
        # own. None of the programs needs 200 words, and with fewer than about 60 OCaml ends before the program begins.
        codes = {run(word, i, o, env=stack(l))[0] for l in range(60, 201, 4)}; check(f'{word}: hardly a stack', (3 in codes, 0 in codes, 2 in codes), (True, True, False)); o.unlink(missing_ok=True)
    # The first byte of these files is a new line, as they have 10 rows or 10 pixels.
    for word, data, page, want in (('slope', slope_file(10, 2, [30_000]*10, [30_000]*10, [0]*20), b'made 10 2\n', b'\0\0\0\0\1'*20), ('classes', classes_file(1, 5, [0]*10, [1]*10), b'made 10 5\n', b'\1'*10)):
        i.write_bytes(data); check(f'{word}: 10 at the start', (run(word, i, o), has(o)), ((0, page, False), want))
    # A map that the bounds do not decide is a result like others.
    i.write_bytes(maps_file('degrees', 1, 1, [[1]]*5, dx=923058695686141, dy=10**11)); check('not sure', (run('maps', i, o)[::2], run('maps', i, o)[1].split(b'\n')[1:]), ((0, False), [b'sure false', b'no loss', b'']))
    # Every byte in each of the four places of a number of a map.
    cells = [int.from_bytes(b'\0'*k + bytes([x]) + b'\0'*(3-k), 'little', signed=True) for k in range(4) for x in range(256)]; fine = [v for v in cells if v in range(1000)]
    i.write_bytes(maps_file('metres', 1, len(fine), [[1]*len(fine), fine, *[[1]*len(fine)]*3], **P)); got = run('maps', i, o); check('every byte that is allowed', [v for v, in struct.iter_unpack('<x4s36x', has(o)[4+4*len(fine):])], [struct.pack('<i', v) for v in fine])
    for v in cells:
        if v not in range(1000): i.write_bytes(maps_file('metres', 1, 1, [[1], [v], [1], [1], [1]], **P)); check(f'the number {v}', run('maps', i, o), (2, b'refused value division\n', False))
    # Large files with a stack of 100,000 words, which is less than a byte for each pixel. All bytes are compared: all pixels are forest, but for the first
    # source pixel in the third year. The new pixels are as large as the source ones, and then 40 in each direction for one.
    def pixel(d, third): x = (0, 0, 0, 1 - third, 1 - third, 0, 1 - third, 1 - third, 0); return PIXEL.pack(1, 1, 1, 1, third, 1, 1, third, *x, *x, -1, -1, d)
    n = 1_000_000
    for h, w, many in ((n, 1, 1), (1, n, 1), (1000, 1000, 1), (38, 27, 40)):
        one = b'\1\0\0\0'*(h*w); i.write_bytes(maps_file('metres', h, w, [], dx=25_000*many, dy=25_000*many) + one*4 + b'\0\0\0\0' + one[4:]); got = run('maps', i, o, env=stack('100k')); H, W = h*many, w*many
        want = [ints(r//many for r in range(H)), ints(c//many for c in range(W))]
        for r in range(H): y = max(0, r - many + 1); want.append(b''.join(pixel(math.isqrt(625*(y*y + max(0, c - many + 1)**2)), 0 if r < many and c < many else 1) for c in range(W)))
        check(f'maps, {H} by {W}, the page', got, (0, f'made {H} {W}\nsure true\nno edge\n'.encode(), False)); check(f'maps, {H} by {W}, all bytes', has(o) == b''.join(want), True)
    # Class c of 60 begins at the first risk v with (2 V - v)^60 at most 2^(61 - c) V^60.
    n = 1_200_000; V = n - 1; starts = []
    for c in range(1, 61):
        low, high = -1, V
        while high - low > 1: m = (low + high)//2; low, high = (low, m) if (2*V - m)**60 <= 2**(61 - c)*V**60 else (m, high)
        starts.append(high)
    want = b''.join(bytes([c])*(e - s) for c, s, e in zip(range(1, 61), starts, starts[1:] + [n]))
    i.write_bytes(struct.pack('<4q', n, n, 60, 0) + b''.join(struct.pack('<i', v) for v in range(n)) + b'\1\0\0\0'*n); got = run('classes', i, o, env=stack('100k'))
    check('classes, more than a million', (got, has(o) == want), ((0, f'made {n} {V}\n'.encode(), False), True))
    for h, w in ((40_000, 25), (25, 40_000), (2_050, 2_050)):
        i.write_bytes(slope_file(h, w, [30_000]*h, [30_000]*h, []) + struct.pack(f'<{w}i', *(3*c for c in range(w)))*h); got = run('slope', i, o, env=stack('100k'))
        check(f'slope, {h} by {w}', (got, has(o) == struct.pack('<ib', 57, 1)*(h*w)), ((0, f'made {h} {w}\n'.encode(), False), True))
    # As many new pixels as are allowed, from a small file, and one row more.
    for dy, want in ((800_000, (0, b'made 4096 4096\nsure true\nno loss\n', False)), (800_001, (2, b'refused pixels\n', False))):
        i.write_bytes(maps_file('metres', 128, 128, [[1]*128**2]*5, dx=800_000, dy=dy)); check(f'the largest map, {dy}', run('maps', i, '/dev/null'), want)
    # No memory: the file says that it is 2^50 bytes long, more than a program can have. It takes no room on the disk. The system of OCaml ends the program.
    o.unlink(missing_ok=True)
    with open(i, 'wb') as f: f.truncate(2**50)
    for word in ALL: check(f'{word}: no memory', (run(word, i, o), o.exists()), ((-signal.SIGABRT, b'', True), False))
print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

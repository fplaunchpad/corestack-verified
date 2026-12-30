"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. With FIRST=1 it ends at the first fault.
run.ml is that of native/watershed_texts but for its name, which build.sh checks, and the mistakes in it are planted there: links, pipes, signals, names and
settings are tried by the runner_test.py of that folder. Here are the bytes, the exit codes, the largest questions, and many questions by chance."""
import os, pathlib, random, resource, signal, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e, model as m
from examples import put
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0; OK, LOST = (0, b'done\n', False), (3, b'', True)
def same(name, got, want):
    global bad, done
    done += 1
    if got != want:
        bad += 1; print('WRONG', name, repr(got)[:300], 'and not', repr(want)[:300])
        if os.environ.get('FIRST'): sys.exit(1)
def run(*call, env={}, **more):
    try: r = subprocess.run([RUN, *map(str, call)], timeout=600, stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=os.environ | env, **more); return r.returncode, r.stdout, bool(r.stderr)
    except subprocess.TimeoutExpired: return -99, b'', False
def small(size): signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (size, size))
Q, A = m.text(m.line([[[7]]], [], None, [], [(1, 1, 0, [1])], [(1, [(1, 3, 6, 1)])])).encode(), b'0 1 0 1 1 0 1 0 1'; OF = lambda w: Q.replace(b' 7 0 ', b' ' + w + b' 0 '); T = lambda v: A if v > 6 else b'0 0 0 0 0 0 0 0 0'
if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='engine-', dir=os.environ.get('TMPDIR')) as t:
        t = pathlib.Path(t); i, o = t / 'in', t / 'out'
        def gives(name, text, want, **more):
            i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None; same(name, (r, got == want if len(want) > 10 ** 5 else got), (OK, True if len(want) > 10 ** 5 else want))
        gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', Q, A + b'\n'); gives('two lines and an empty one', Q + b'\n\n' + Q + b'\n', A + b'\n2\n' + A + b'\n'); gives('returns and tabs', Q.replace(b' ', b'\t') + b'\r\n', A + b'\n')
        for w, want in ((b'-0', T(0)), (b'007', A), (b'1000000', A), *((w, b'2') for w in (b'+7', b'--7', b'7-', b'0x7', b'7.0', b'7,', b'm', b'\xc2\xa07', b'7_0', b'1e3', b'\x007'))): gives(f'the number {w}', OF(w) + b'\n', want + b'\n')
        for v in (2 ** 31, 2 ** 32 + 7, m.A14, m.A14 + 1, 2 ** 62, 2 ** 63 + 7, 2 ** 64 + 7, 2 ** 128 + 7, 10 ** 5000): gives(f'a number of {len(str(v)) if v < 10 ** 4000 else 5001} digits, {v % 1000}', OF(str(v).encode() if v < 10 ** 4000 else b'1' + b'0' * 5000), A + b'\n' if v <= m.A14 else b'13\n')
        i.write_bytes(Q); same('no words', run(), (1, b'', True)); same('one word', run(i), (1, b'', True)); same('three words', run(i, o, o), (1, b'', True)); o.write_bytes(b'old'); same('no such file', (run(t / 'none', o), o.read_bytes()), (LOST, b'old')); same('a folder to write', run(i, t), LOST)
        i.write_bytes((Q + b'\n') * 20_000); written = (A + b'\n') * 20_000
        for size in (0, 4096, len(written) - 1): same(f'room for {size} bytes', run(i, o, preexec_fn=lambda: small(size)), LOST)
        same('room for all', (run(i, o, preexec_fn=lambda: small(len(written))), o.read_bytes() == written), (OK, True)); o.write_bytes(b'old'); i.write_bytes(m.text(m.line([[[7]] * 100_000], [], None, [], [(1, 1, 0, [1])], [])).encode()); same('a full stack', (run(i, o, env={'OCAMLRUNPARAM': 'l=64k'}), o.read_bytes()), (LOST, b'old'))
        # As many watersheds as the rule allows, and one more, on the stack that OCaml takes by itself. The published table is asked, with 20 villages in each watershed.
        r = random.Random(5); W = 100_000; big = {'OCAMLRUNPARAM': 'l=1M'}; cell = lambda h, holes=.05: (None, r.randint(1, 5)) if r.random() < holes else r.randint(0, h)
        def large(name, q, **more):
            w = m.text(m.pattern_engine(q)).encode() + b'\n'; q = m.text(q).encode() + b'\n'; start = time.time(); gives(name, q, w, **more); same(name + ' has figures', w[:2], b'0 '); print(f'{name}: {len(q):,} bytes, {time.time() - start:.1f} s')
        def tehsil(W, years, each):
            n = 4 * W; columns = [[[cell(h) for _ in range(years if i in (0, 1, 2, 3, 4, 5) else 2 if i == 11 else 1)] for _ in range(W)] for i, h in enumerate((9, 9, 9, 4, 1500, 5000, 40 * e.HA, 40 * e.HA, 60 * e.HA, 99 * e.HA, 1, 90))]
            return m.line(columns, [[r.choice(('Safe', 'Critical', 'Over-exploited', '', 2)) for _ in range(W)]], [(w, [r.randint(1, n) for _ in range(each)]) for w in range(1, W + 1)], [[(v, None if r.random() < .1 else r.randint(0, h)) for v in range(1, n + 1)] for h in (30, 60)], e.FIGURES, e.PATTERNS, W=W)
        large('the published table on a tehsil of 90 watersheds, 8 years', tehsil(90, 8, 20)); large('the published table on 100,000 watersheds, 5 years', tehsil(W, 5, 20))
        gives('100,001 watersheds', m.text(put(m.line([], [], None, [], [], [], W=0), (2, W + 1))).encode() + b'\n', b'11\n')
        # As many of each other thing as the rule allows. A mean of 1,000 shares near 10^14 has a denominator of about 14,000 digits, and each comparison is exact.
        near = lambda: m.A14 - 2 * r.randint(0, 10 ** 13) - 1; rows = [[[near() for _ in range(1000)] for _ in range(50)] for _ in range(2)]
        large('shares of 1,000 years in 50 watersheds, 100 conditions', m.line(rows, [], None, [], [(3, 1, 0, [1, 2])] * 5, [(1, [(1 + (i + j) % 5, 1 + (i * j) % 6, 1000 + i - 10, 1000) for j in range(5)]) for i in range(20)]), env=big)
        large('20 columns of 1,000 years, 50 watersheds', m.line([[[cell(9) for _ in range(1000)] for _ in range(50)] for _ in range(20)], [], None, [], [(5, 1, 90, list(range(1, 21))), (4, 1, 0, list(range(20, 0, -1))), (2, 1, 0, [3])], [(1, [(1, 5, 300, 1)]), (1, [(2, 5, 85_500, 1), (3, 5, 0, 1)])]), env=big)
        large('1,000 figures and 100 patterns of 20 conditions, 20 watersheds', m.line([[[cell(9)] for _ in range(20)] for _ in range(10)], [], None, [], [(1, 1, 0, [1 + i % 10]) for i in range(1000)], [(1, [(r.randint(1, 1000), r.randint(2, 6), r.randint(0, 9), 1) for _ in range(20)]) for _ in range(100)]))
        large('lists of 10,000 villages in 20 watersheds', m.line([], [], [(w, [r.randint(1, 30_000) for _ in range(10_000)]) for w in range(1, 21)], [[(v, None if v % 7 else r.randint(0, 1000)) for v in range(1, 30_001)]], [(8, 1, 0, [1])], [(1, [(1, 5, 1000, 1)]), (1, [(1, 4, 0, 1)])], W=20))
        for seed in (11, 12):
            e.asked.clear(); e.chance(4000, seed); gives(f'questions by chance, seed {seed}, three times', ''.join(m.text(q) + '\n' for _, _, q, _ in e.asked).encode() * 3, ''.join(m.text(a) + '\n' for *_, a in e.asked).encode() * 3)
    print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

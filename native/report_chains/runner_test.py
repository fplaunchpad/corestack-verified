"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. With FIRST=1 it ends at the first fault.
run.ml is that of native/watershed_texts but for its name, which build.sh checks, and the mistakes in it are planted there: links, pipes, signals, names and
settings are tried by the runner_test.py of that folder. Here are the bytes, the exit codes, the largest questions, and many questions by chance."""
import os, pathlib, random, resource, signal, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e, model as m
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
Q, A = m.text(m.line(2, 1, 0, 0, 1, sheds=[[1, 0, 0, 7] + [0] * 13])).encode(), b'0 7 0' + b' 0 0' * 7 + b' 1' * 8 + b' 0 0' * 2; OF = lambda w: Q.replace(b' 7 ', b' ' + w + b' '); T = lambda v: A.replace(b' 7 ', b' %d ' % v)
if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='chains-', dir=os.environ.get('TMPDIR')) as t:
        t = pathlib.Path(t); i, o = t / 'in', t / 'out'
        def gives(name, text, want, **more):
            i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None; same(name, (r, got == want if len(want) > 10 ** 5 else got), (OK, True if len(want) > 10 ** 5 else want))
        gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', Q, A + b'\n'); gives('two lines and an empty one', Q + b'\n\n' + Q + b'\n', A + b'\n2\n' + A + b'\n'); gives('returns and tabs', Q.replace(b' ', b'\t') + b'\r\n', A + b'\n')
        for w, want in ((b'-0', T(0)), (b'007', A), (b'1000000', T(10 ** 6)), *((w, b'2') for w in (b'+7', b'--7', b'7-', b'0x7', b'7.0', b'7,', b'm', b'\xc2\xa07', b'7_0', b'1e3', b'\x007'))): gives(f'the number {w}', OF(w) + b'\n', (want if want != b'2' else b'13') + b'\n')
        for v in (2 ** 31, 2 ** 32 + 7, 2 ** 62, 2 ** 63 + 7, 2 ** 64 + 7, 2 ** 128 + 7, 10 ** 5000): gives(f'a number of {len(str(v)) if v < 10 ** 4000 else 5001} digits', OF(str(v).encode() if v < 10 ** 4000 else b'1' + b'0' * 5000), b'13\n')
        i.write_bytes(Q); same('no words', run(), (1, b'', True)); same('one word', run(i), (1, b'', True)); same('three words', run(i, o, o), (1, b'', True)); o.write_bytes(b'old'); same('no such file', (run(t / 'none', o), o.read_bytes()), (LOST, b'old')); same('a folder to write', run(i, t), LOST)
        i.write_bytes((Q + b'\n') * 20_000); written = (A + b'\n') * 20_000
        for size in (0, 4096, len(written) - 1): same(f'room for {size} bytes', run(i, o, preexec_fn=lambda: small(size)), LOST)
        same('room for all', (run(i, o, preexec_fn=lambda: small(len(written))), o.read_bytes() == written), (OK, True)); o.write_bytes(b'old'); i.write_bytes(b' '.join([Q] * 1000)); same('a full stack', (run(i, o, env={'OCAMLRUNPARAM': 'l=1k'}), o.read_bytes()), (LOST, b'old'))
        # As many watersheds as the rule allows, and one more, on the stack that OCaml takes by itself, and as many years on one of 8 MB, which is given in words.
        r = random.Random(5); big = {'OCAMLRUNPARAM': 'l=1M'}; W = 100_000; near = lambda h: h - r.randint(0, 99) if h > 99 else r.randint(0, h); cell = lambda h: (None, r.randint(1, 5)) if r.random() < .02 else near(h) if r.random() < .5 else r.randint(0, h)
        def large(name, l, **more): q, w = m.text(l).encode() + b'\n', m.text(m.reply(l)).encode() + b'\n'; gives(name, q, w, **more); same(name + ' has figures', w[:2], b'0 ')
        large('100,000 watersheds, section 2', m.line(2, 1, 1, 0, 0, sheds=[[cell(m.A14)] + [cell(10 ** 6) for _ in range(16)] for _ in range(W)]))
        for s, args, highs in ((3, (1, 0, 5, 0, 1, 1, 2, 1), (9, 9, 4)), (4, (1, 1, m.CRIT, 30, 100, 1), (9, 9, 9))):
            large(f'100,000 watersheds, section {s}', m.line(s, *args, sheds=[[cell(m.A14), *[[cell(h) for h in highs] for _ in range(2)]] for _ in range(W)]))
            large(f'100 years, section {s}', m.line(s, *args, sheds=[[cell(m.A14), *[[cell(h) for h in ((100, 100, m.A14) if s == 3 else (m.A14,) * 3)] for _ in range(100)]] for _ in range(30)]), env=big)
            for a in ((1, 0), (0, 0), (0, 1)): large(f'100 years, section {s}, {a}', m.line(s, *a, *args[2:], sheds=[[near(m.A14), *[[near(100), near(100), near(m.A14)] if s == 3 else [near(m.A14) for _ in range(3)] for _ in range(100)]] for _ in range(9)]), env=big)
        for n, l in ((17, [2, 299, W + 1, 0, 1, 1, 1, 1]), (4, [3, 317, W + 1, 1, 1, 1, 5, 0, 0, 2, 2, 1]), (4, [4, 320, W + 1, 1, 1, 1, 5, 1, 2, 0])): gives(f'100,001 watersheds, section {l[0]}', (m.text(l) + ' 1 0' * n * (W + 1)).encode(), b'12\n')
        for seed in (11, 12):
            e.asked.clear(); e.chance(4000, seed); gives(f'questions by chance, seed {seed}, three times', ''.join(l + '\n' for _, _, l, _ in e.asked).encode() * 3, ''.join(w + '\n' for *_, w in e.asked).encode() * 3)
    print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

"""The built program on files, from their bytes to the bytes that it writes and its exit code: runner_test.py PROGRAM. With FIRST=1 it ends at the first fault.
run.ml is that of native/village_texts but for its name and the name of the step, which build.sh checks: links, pipes, signals, names and settings are tried by the
runner_test.py of that folder. Here are the bytes, the exit codes, the largest questions, and many questions by chance."""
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
# One village with 7 works: score 165,000, no class of irrigation, class 3 of works, and the 7.
Q, A = b'5 324 1 1 1 2 0 90 91 0 1 1 1 -1000000000000 4 0 0 7 0 0', b'0 165000 0 -1000000000000 4 -1000000000000 3 0 33 7 0 1'; OF = lambda w: Q.replace(b' 7 ', b' ' + w + b' '); T = lambda v: A.replace(b' 7 ', b' %d ' % v)
if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='chains-', dir=os.environ.get('TMPDIR')) as t:
        t = pathlib.Path(t); i, o = t / 'in', t / 'out'
        def gives(name, text, want, **more):
            i.write_bytes(text); r = run(i, o, **more); got = o.read_bytes() if o.exists() else None; same(name, (r, got == want if len(want) > 10 ** 5 else got), (OK, True if len(want) > 10 ** 5 else want))
        gives('an empty file', b'', b''); gives('a line feed', b'\n', b'2\n'); gives('no last line feed', Q, A + b'\n'); gives('two lines and an empty one', Q + b'\n\n' + Q + b'\n', A + b'\n2\n' + A + b'\n'); gives('returns and tabs', Q.replace(b' ', b'\t') + b'\r\n', A + b'\n')
        for w, want in ((b'-0', T(0)), (b'007', A), (b'80', T(80)), *((w, b'13') for w in (b'+7', b'--7', b'7-', b'0x7', b'7.0', b'7,', b'm', b'\xc2\xa07', b'7_0', b'1e3', b'\x007'))): gives(f'the number {w}', OF(w) + b'\n', want + b'\n')
        for v in (2 ** 31, 2 ** 32 + 7, 2 ** 62, 2 ** 63 + 7, 2 ** 64 + 7, 2 ** 128 + 7, 10 ** 5000): gives(f'a number of {len(str(v)) if v < 10 ** 4000 else 5001} digits', OF(str(v).encode() if v < 10 ** 4000 else b'1' + b'0' * 5000), b'13\n')
        i.write_bytes(Q); same('no words', run(), (1, b'', True)); same('one word', run(i), (1, b'', True)); same('three words', run(i, o, o), (1, b'', True)); o.write_bytes(b'old'); same('no such file', (run(t / 'none', o), o.read_bytes()), (LOST, b'old')); same('a folder to write', run(i, t), LOST)
        i.write_bytes((Q + b'\n') * 20_000); written = (A + b'\n') * 20_000
        for size in (0, 4096, len(written) - 1): same(f'room for {size} bytes', run(i, o, preexec_fn=lambda: small(size)), LOST)
        same('room for all', (run(i, o, preexec_fn=lambda: small(len(written))), o.read_bytes() == written), (OK, True)); o.write_bytes(b'old'); i.write_bytes(Q.replace(b' 1 1 1 -1', b' 1 1 2000 -1') + b' -1000000000000 4 0 0 7 0 0' * 1999); same('a full stack', (run(i, o, env={'OCAMLRUNPARAM': 'l=1k'}), o.read_bytes()), (LOST, b'old'))
        # The largest questions, on the stack that OCaml takes by itself: villages, works of a village, records, watersheds, lists, and villages that are asked for.
        r = random.Random(5); W, R, E9 = 100_000, 10 ** 6, 10 ** 9; cell = lambda h: (None, r.randint(1, 5)) if r.random() < .02 else (r.randint(0, h), 0); some = lambda h: None if r.random() < .02 else r.randint(0, h)
        def large(name, l, **more): q, w = m.text(l).encode() + b'\n', m.text(m.reply(l)).encode() + b'\n'; gives(name, q, w, **more); same(name + ' has figures', w[:2], b'0 ')
        large('100,000 villages, section 5', m.works(1, 1, (330_000, 660_000, 1), (10 ** 6, 3 * 10 ** 6, 0), [(r.choice(e.NAMES), cell(10 ** 6), cell(10 ** 6), [cell(10 ** 6) for _ in range(5)]) for _ in range(W)]))
        large('1,000 works of 300 villages', m.works(1, 0, (330_000, 660_000, 1), (10 ** 6, 49 * 10 ** 7, 0), [('x' * 1000, cell(10 ** 6), cell(10 ** 6), [cell(10 ** 6) for _ in range(1000)]) for _ in range(300)]))
        large('100,000 villages, section 6', m.services(1, 0, 10 ** 10, 10 ** 10, [[cell(m.D23) for _ in range(23)] for _ in range(W)]))
        names = [f'Village {j}' for j in range(20_000)] + [None]; large('300,000 records, section 7', m.settlements(1, [(r.choice(names), None, cell(10 ** 7)) for _ in range(300_000)])); large('100,000 records, each a group', m.settlements(0, [(f'V-{j * 7919 % W}', 'Well', cell(10 ** 7)) for j in range(W)]))
        keys = [r.randint(1, E9) for _ in range(150_000)]; lists = [(w, [r.choice(keys) for _ in range(5)]) for w in range(1, W + 1)]; r.shuffle(lists); asks = list(dict.fromkeys(keys)); data = [(k, [some(100)]) for k in keys if r.random() < .9]
        large('100,000 watersheds and villages, section 8', m.villages(0, 3, 50, 1, 0, 0, W, 1, asks, lists, data)); large('100,000 watersheds, works', m.villages(1, 4, 100, 1, 0, 1, W, 4, asks, lists, [(w, [some(50) for _ in range(4)]) for w in range(1, W + 1)]))
        large('1,000 works of 300 watersheds', m.villages(1, 4, 500_000, 1, 0, 0, 300, 1000, asks[:1000], lists[:300], [(w, [some(1000) for _ in range(1000)]) for w in range(1, 301)])); large('a list of 100,000 villages', m.villages(0, 3, 50, 0, 1, 0, 2, 1, asks, [(1, asks[:W]), (2, asks[W // 2:])], data))
        gives('1,000,000 records of one group', ('7 326 0 0 0 0 1 1000000' + ' 0 0' * R + ' 1 1000000' + ' 7 0' * R).encode(), b'0 1 1000000 7000000 0 1000000\n')
        for name, q in (('100,001 villages, section 5', '5 324 1 1 1 2 0 1 2 0 1 1 100001' + ' 0 0 0 0 0 0 0' * (W + 1)), ('100,001 villages, section 6', '6 322 1 1 1 2 1 100001' + (' 46' + ' 0 0' * 23) * (W + 1)), ('1,000,001 records', '7 326 1 0 0 0 1 1000001' + ' 0 0' * (R + 1) + ' 1 1000001' + ' 0 0' * (R + 1))): gives(name, q.encode(), b'12\n')
        for seed in (11, 12):
            e.asked.clear(); e.chance(4000, seed); gives(f'questions by chance, seed {seed}, three times', ''.join(l + '\n' for _, _, l, _ in e.asked).encode() * 3, ''.join(w + '\n' for *_, w in e.asked).encode() * 3)
    print(f'{done - bad} of {done} runs as they should be'); sys.exit(bad > 0)

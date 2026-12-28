"""Runs build/near/near, or the runner given, on the examples of edges.ml, on made-up questions, and where files fail. The output is
compared byte for byte. The parts run at the same time, 2 of them or PROCESSES. usage: runner_test.py [RUN]"""
import multiprocessing, os, pathlib, random, re, resource, signal, subprocess, sys, tempfile
from concurrent.futures import ProcessPoolExecutor
import effects
from decimal import Decimal as D
from made import Made
from second import PI, second, sine
BUILT = pathlib.Path(__file__).resolve().parents[1] / 'build/near'
RUN = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else BUILT / 'near'
def same(a, b, what):
    if a != b: sys.exit(f'{what}: got {str(a)[:300]!r}, expected {str(b)[:300]!r}')
def call(text, code=0, limit=None, words=None, **env):
    if text is not None: IN.write_bytes(text if isinstance(text, bytes) else text.encode())
    def stop():
        if limit is not None: signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (limit, limit))
    r = subprocess.run([RUN, *([IN, OUT] if words is None else words)], capture_output=True, preexec_fn=stop, env=os.environ | env)
    same(r.returncode, code, f'exit code, {r.stderr!r}'); same(r.stdout, b'done\n' if code == 0 else b'', 'standard output'); same(bool(r.stderr), code != 0, 'a message')
    return OUT.read_bytes().decode() if code == 0 else r.stderr.decode()
say = lambda l: ' '.join(map(str, l))
def lines(l): return ''.join(say(w) + '\n' for w in l)
one, right = '5 1 0 1 1 1 3 0 0 1 0 0 1', '0 0 0 1 1 0 82860746 1'

def examples():
    # those of edges.ml, all in one file, also against the rule in Python
    listed = subprocess.run([BUILT / 'edges', 'list'], capture_output=True, text=True, check=True).stdout.splitlines()
    plain = lambda t: t.replace('\\t', '\t').replace('\\r', '\r').replace('\\n', '\n')
    L = [tuple(map(plain, re.fullmatch(r'"(.*)" "(.*)"', l).groups())) for l in listed]; same(len(L) > 110, True, 'the number of examples')
    same(call(''.join(a + '\n' for a, _ in L)), ''.join(b + '\n' for _, b in L), 'the examples')
    for a, b in L:
        if '99999999999999999999' not in a: same(second(a), b, f'{a!r} (second)')

def made_up():
    for seed in range(5):
        make = Made(random.Random(seed)); many = [make.one() for _ in range(8000)]; got = call(lines(many)).split('\n'); same(got.pop(), '', 'the end'); same(len(got), len(many), 'the number of answers')
        for l, r in zip(many, got): same(r, second(say(l)), say(l))

def quiet(): effects.check(RUN)

def exact():
    # exact bytes: no line, an empty line, no last line end, two line ends, bytes above 127
    same(call(''), '', 'an empty file'); same(call('\n'), '2\n', 'a line end'); same(call(one), right + '\n', 'no last line end'); same(call(one + '\n\n' + one), f'{right}\n2\n{right}\n', 'an empty line')
    same(call(b'5 1 0 0\xc2\xa0\n\x00\n\xef\xbb\xbf5 1 0 0\n'), '1\n1\n1\n', 'other bytes'); same(call(b'\xef\xbb\xbf5 1 0 0'), '1\n', 'a byte order mark'); same(call('5 1 0 0\r\n5 1 0 0\r\n'), '0\n0\n', 'returns'); same(call('5 1 0 0\n-'), '0\n1\n', 'a minus at the end')
    # no line is passed over: neither one that looks like a remark nor one of blanks alone
    same(call('# bodies\n5 1 0 0\n#\n'), '1\n0\n1\n', 'a line that begins with #'); same(call(' \n5 1 0 0\n\t\r\n  '), '2\n0\n2\n2\n', 'a line of blanks')
    # each byte between two numbers, in place of a number, and at the end
    for v in range(256):
        c = bytes([v]); gap = v in (9, 13, 32); digit = 48 <= v <= 57
        same(call(b'5 1' + c + b'0 0'), '0\n' if gap else '2\n2\n' if v == 10 else '2\n' if digit else '1\n', f'byte {v} between'); same(call(b'5 1 ' + c + b' 0'), '2\n2\n' if v == 10 else '2\n' if gap or v > 49 and digit else '0\n' if digit else '1\n', f'byte {v} alone')
        same(call(b'5 1 0 0' + c), '0\n' if gap or v in (10, 48) else '2\n' if digit else '1\n', f'byte {v} at the end')

def large_numbers():
    # nothing wraps round or is cut: the same question over a unit that is as many times larger, up to 10^400
    q = lambda k: say([5, k, 0, 1, 1, 1, 3, 0, 0, k, 0, 0, k]); w = lambda k: right.replace('1 1 0 8', f'1 {k} 0 8')
    for k in (2 ** 31, 2 ** 61, 2 ** 62 - 1, 2 ** 62, 2 ** 63, 2 ** 64, 2 ** 64 + 1, 10 ** 30, 10 ** 400): same(call(q(k)), w(k) + '\n', f'unit {k}')
    for v in (2 ** 62, 2 ** 63, 2 ** 64, 2 ** 64 + 5, 10 ** 30):
        same(call(f'{v + 5} 1 0 0\n5 {-v} 0 0\n5 1 {v} 0\n5 1 0 {v}\n6 1 0 0 {v + 100} 1 0 0 1 1 1 1 1 3\n4 0 0 1 1 {v} 1 0 1 0\n5 1 0 1 {v}\n'), '2\n3\n2\n2\n4\n11\n2\n', str(v))
    # a latitude where ky lies within 10^-12 of a half: the last number says that it is not sure
    def ky(y): f = 1 / D('298.257223563'); e2 = f * (2 - f); s = sine(PI * D(y) / D(10 ** 30) / 180); w = 1 - e2 * s * s; return PI / 180 * D(6378137000) * (1 - e2) / (w * w.sqrt())
    low, high = 20 * 10 ** 30, 21 * 10 ** 30; half = int(ky(low)) + 1000 + D('0.5')
    while high - low > 1: m = (low + high) // 2; low, high = (m, high) if ky(m) < half else (low, m)
    got = [call(say([7, 10 ** 30, 0, y, 0, 0])) for y in (low, low + 10 ** 24)]; same(got, ['0 0\n', '0 1\n'], 'sure')

def large_files():
    OUT.write_bytes(b'9' * 100_000); same(call(one), right + '\n', 'a longer old output')
    # very many lines, also with a stack that is too small for a loop that keeps something for each line
    for n, env in [(6_000_000, {}), (3_500_000, dict(OCAMLRUNPARAM='l=64k'))]: same(call('\n' * n, **env) == '2\n' * n, True, f'{n} empty lines')
    many = (one + '\n') * 30_000; same(call(many) == (right + '\n') * 30_000, True, 'many lines')
    for size in (0, 5, 4096, 70_000): call(many, 3, size)
    call(one, 3, 0); call(one, 3, 5)   # so little that only closing the file writes it
    # long lists: a line of 1,000,000 corners, 300,000 bodies, 1,000,000 blanks, and a map of 1000 by 1000
    n = 10 ** 6; same(call(say([1, 1, 1, 1, n] + [9, 9] * (n - 1) + [0, 0] + [1, 1, 1, 3, 0, 0, 1, 0, 0, 1])), '0 0 1\n', 'a long line'); same(call(say([1, 1, 0, 300_000]) + ' 1 1 3 0 0 1 0 0 1' * 300_000) == '0' + ' 0 0' * 300_000 + '\n', True, 'many bodies')
    # the same line where the stack is too small for it, behind lines that are written before
    said = call(many + say([1, 1, 1, 1, n] + [9, 9] * n + [1, 1, 1, 3, 0, 0, 1, 0, 0, 1]), 3, OCAMLRUNPARAM='l=64k'); same(said, 'Stack overflow\n', 'a full stack')
    # maps of more than 1,000,000 pixels
    same(call('6 1 0 0 0 1 0 0 1 1 1 1 1000001' + ' 1' * (n + 1)), '0 0 1 1 -1 -1 -1 -1 -1\n', 'a map of 1,000,001 pixels without water'); wide = '1001 1000 0 0 1 1 0' + ' 1' * 1_000_999 + ' 4 '
    same(call('3 100 0 0 0 1 1 ' + wide + wide + '1 0 1 1000 999'), '0 0 4 4 0\n', 'maps of 1,001,000 pixels')
    same(call('5' + ' ' * n + '1 0 0'), '0\n', 'blanks'); same(call('5 ' + '0' * 30_000 + '1 0 0'), '0\n', 'zeros')
    codes = ['1'] * n; codes[999_999] = '4'; same(call('6 1000 0 0 10000 1 -500 500 1 1 1 1000 1000 ' + ' '.join(codes)).split()[:2], ['0', '0'], 'a large map')

def files():
    call(one, 1, words=[]); call(one, 1, words=[IN]); call(one, 1, words=[IN, OUT, 'x']); IN.unlink(); OUT.write_bytes(b'old'); call(None, 3); same(OUT.read_bytes(), b'old', 'the output after a missing input'); IN.mkdir(); call(None, 3); IN.rmdir()
    OUT.unlink(); OUT.mkdir(); call(one, 3); OUT.rmdir(); IN.write_text(one); r = os.open(IN.parent, os.O_RDONLY); w = subprocess.run([RUN, IN, OUT], stdout=r, stderr=subprocess.PIPE); same(w.returncode, 3, 'no standard output')
    # without a standard error the message is lost and the exit code is not
    for words, code in ([IN.parent / 'none', OUT], 3), ([IN], 1): same(subprocess.run([RUN, *words], stdout=subprocess.DEVNULL, preexec_fn=lambda: os.close(2)).returncode, code, f'exit code without a standard error, {len(words)} words')
    # OUT itself is written: a link stays a link, a device is written to, and no other file is made beside it
    real = OUT.parent / 'real'; real.write_bytes(b'old'); OUT.unlink(missing_ok=True); OUT.symlink_to(real); same(call(one), right + '\n', 'a link as OUT'); same((OUT.is_symlink(), real.read_text(), sorted(p.name for p in OUT.parent.iterdir())), (True, right + '\n', ['in', 'out', 'real']), 'the files after a link as OUT'); OUT.unlink(); real.unlink()
    r = subprocess.run([RUN, IN, '/dev/stdout'], capture_output=True); same((r.returncode, r.stdout), (0, (right + '\ndone\n').encode()), f'a pipe as OUT, {r.stderr!r}')
    # IN and OUT are one file, and IN is a pipe that gives more than it can hold at once
    IN.write_text((one + '\n') * 3)
    r = subprocess.run([RUN, IN, IN], capture_output=True); same((r.returncode, r.stdout, IN.read_text()), (0, b'done\n', (right + '\n') * 3), 'one file for both')
    r = subprocess.run([RUN, '/dev/stdin', OUT], input=(one + '\n').encode() * 20_000, capture_output=True); same((r.returncode, r.stdout), (0, b'done\n'), f'a pipe, {r.stderr!r}'); same(OUT.read_text() == (right + '\n') * 20_000, True, 'the output for a pipe')

PARTS = [exact, files, large_files, made_up, large_numbers, quiet, examples]
def part(f):
    global IN, OUT
    with tempfile.TemporaryDirectory(prefix='near-test-') as t: IN, OUT = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; f()
if __name__ == '__main__':
    with ProcessPoolExecutor(int(os.environ.get('PROCESSES', 2)), multiprocessing.get_context('fork')) as pool:
        for f, done in [(f, pool.submit(part, f)) for f in PARTS]:
            try: done.result()
            except SystemExit as why: pool.shutdown(cancel_futures=True); sys.exit(f'{f.__name__}: {why}')
    print('runner_test: examples, 40,000 made-up questions, files: right')

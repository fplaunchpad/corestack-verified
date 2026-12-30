"""limits.py PROGRAM [things]: questions at the limits, one below and one above; with things those with 100,000,000 parts, rings and corners."""
import os, subprocess, sys, tempfile, time, resource
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import own
program = sys.argv[1]; U = own.U; bad = 0
def ask(name, pieces, want):
    global bad
    with tempfile.TemporaryDirectory(dir=os.environ.get('BIG', '/tmp')) as d:
        with open(d + '/in', 'w') as f:
            for p in pieces: f.write(p)
            f.write('\n')
        size = os.path.getsize(d + '/in'); t = time.time(); r = subprocess.run([program, d + '/in', d + '/out'], capture_output=True, text=True); got = open(d + '/out').read().strip() if os.path.exists(d + '/out') else ''
    if callable(want): good = want(got)
    else: good = got == ' '.join(map(str, want))
    bad += not good; print('as it should be' if good else 'WRONG', name, f'{size / 1e6:.0f} MB, {time.time() - t:.0f} s, exit {r.returncode} {r.stderr.strip()[:80]}', got[:120], flush=True)
sq = lambda w, s, e, n: [(w, s), (e, s), (e, n), (w, n)]
two = [[sq(0, 0, 10 * U, 10 * U)]]; T = ' '.join(map(str, own.put(two))); c = 5 * 10 ** 9
M = 10 ** 6; geo = [[sq(78 * U, 13495 * 10 ** 12, 78010 * 10 ** 12, 13505 * 10 ** 12)]]; G = ' '.join(map(str, own.put(geo)))
if 'things' not in sys.argv:
    for n in (M - 1, M, M + 1):
        ask(f'{n} places', ['2 1 1 ', T, f' {n}', f' {7 * U} {8 * U}' * (n - 1), f' {4 * U} {8 * U}'], [12] if n > M else ['0'] + ['2 0'] * (n - 1) + ['8 0', c, c])
        ask(f'{n} watersheds', [f'2 0 {n} ', '0 ' * (n - 1), T, f' 1 {7 * U} {5 * U}'], [12] if n > M else [0, 0, 0, c, c])
    for n in (5 * M, 5 * M + 1): ask(f'a region with a ring of {4 * n} corners', ['2 1 1 1 1 ', str(4 * n)] + [f' {a} {b}' * n for a, b in sq(0, 0, 10 * U, 10 * U)] + [f' 1 {7 * U} {4 * U}'], [0, 4, 0, c, c])
    n = 2 * M; ask('compactness, a ring of 8,000,000 corners, stored', ['3 0 1 1 ', str(4 * n)] + [f' {a} {b}' * n for a, b in geo[0][0]] + [' 11977709245'], own.ask3(1, geo, None))
else:
    N = 10 ** 8
    for d in (-1, 0, 1):
        n = N - 6 + d; ask(f'compactness with {N + d} parts, rings and corners', [f'3 0 {n + 1} ', *['0 ' * M] * (n // M), '0 ' * (n % M), G.split(' ', 1)[1], ' 11977709245'], [12] if d > 0 else own.ask3(1, geo, None))
        ask(f'sides with {N + d} parts, rings and corners', [f'2 1 1 {n + 1} ', *['0 ' * M] * (n // M), '0 ' * (n % M), T.split(' ', 1)[1], f' 1 {7 * U} {4 * U}'], [12] if d > 0 else [0, 4, 0, c, c])
print(bad, 'wrong')

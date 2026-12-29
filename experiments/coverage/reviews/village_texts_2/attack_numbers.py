"""Long numbers through the program against Python: as a value (kind 14) and as entries of lists that are compared (kind 6). attack_numbers.py PROGRAM"""
import random, subprocess, sys, pathlib, os
P = sys.argv[1]; r = random.Random(7); M = -10**12; T = pathlib.Path(os.environ['TMPDIR'])
import re
def num(w): return int(w) if re.fullmatch('-?[0-9]+', w) else None
def spell(v): return r.choice(['', '0', '0' * 14, '0' * 15, '0' * 16, '0' * 29, '0' * 30, '0' * 45]) + str(v)
lines, want = [], []
def area(w):
    v = num(w)
    if v is None or not (v == M or 0 <= v <= 10**11): return '13'
    if v == M: return f'0 {M} 4 {M} 4'
    R = lambda a, b: (2 * a + b) // (2 * b)
    return f'0 {R(390625000 * v, 158080329)} 0 {R(v, 10000)} 0'
near = [10**k + d for k in (14, 15, 16, 29, 30, 31, 45) for d in (-2, -1, 0, 1, 2)] + [2**k + d for k in (31, 32, 61, 62, 63, 64, 124, 128) for d in (-1, 0, 1)] + [10**12, 10**11, 7, 0]
words = [s + spell(v) for v in near for s in ('', '-') for _ in range(4)] + ['0' * 15 + '-7', '-' + '0' * 30, '-' * 2 + '7', '1' * 15 + '-', '-', '0' * 15 + 'x' + '0' * 15, '1' * 15 + '-' + '1' * 15, '1' * 16 + '-2', '7-', '9' * 15 + '.0', '-0000000000000001000000000000', '-' + '0' * 15 + '1000000000000', '0' * 14 + '7', '0' * 15 + '7', '0' * 16 + '7']
for w in words: lines.append(f'14 0 0 0 0 0 1 1 {w} 0 0'); want.append(area(w))
# two lists of one watershed with one entry each: the same number spelt in two ways is one list; else they differ and the watershed has none
for _ in range(6000):
    n = r.choice([1, 14, 15, 16, 17, 29, 30, 31, 32, 44, 45, 46, 60, 61, r.randrange(1, 90)]); a = r.choice([10**(n - 1), 10**n - 1, r.randrange(10**(n - 1), 10**n)]); b = a if r.random() < .5 else a + r.choice([1, -1]) * 10**r.choice([0, 13, 14, 15, 16, 29, 30, r.randrange(0, n)]); s = r.choice([1, -1]); t = s if r.random() < .95 else -s
    x, y = ('-' if s < 0 else '') + spell(a), ('-' if t < 0 else '') + (spell(b) if b >= 0 else '0'); same = num(x) == num(y)
    lines.append(f'6 1 1 0 0 0 1 1 5 1 2 1 2 5 {x} 1 2 5 {y} 1 1 1 1'); want.append('0 1 0 0 0 1 0 1 1' if same else f'0 0 0 1 1 {M} 5 0 0')
(T / 'n.in').write_text('\n'.join(lines) + '\n'); subprocess.run([P, T / 'n.in', T / 'n.out'], check=True, stdout=subprocess.DEVNULL); got = (T / 'n.out').read_text().splitlines()
bad = [(l, g, w) for l, g, w in zip(lines, got, want) if g != w]; print(len(lines), 'lines,', len(bad), 'wrong', bad[:3]); sys.exit(bool(bad) or len(got) != len(want))

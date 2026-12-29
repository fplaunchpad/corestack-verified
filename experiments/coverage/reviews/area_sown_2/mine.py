"""The rule of AREA_SOWN.md from its words alone, against the built programs. mine.py DRIVER_FOLDER COMPLETIONS_RUN|- CASES SEED [YEARS]"""
import random, subprocess, sys
from fractions import Fraction as Q
def rule(years, H, W, ground, value):
    """[value](j, r, c) is a map value or None outside. For each season: sown, usual (or None), common, all; sign 0, 1, 2."""
    out = []; P = [(r, c) for r in range(H) for c in range(W)]
    known = lambda j, p: value(j, *p) is not None and 1 <= value(j, *p) <= 13
    for j in range(years):
        common = [p for p in P if all(known(k, p) for k in list(range(8)) + [j])]
        size = lambda ps: sum(ground[r] for r, _ in ps)
        kh = lambda k: size([p for p in common if value(k, *p) in (8, 10, 11)])
        land = size([p for p in P if value(j, *p) is not None])
        if not common: out.append((None, None, 0, land, 0)); continue
        s, u = Q(kh(j)), Q(sum(kh(k) for k in range(8)), 8)
        out.append((s, u, size(common), land, 0 if u == 0 else 2 if s / u <= Q(3, 4) else 1 if s / u < Q(85, 100) else 0))
    return out
def case(g, years, same_mask):
    kind = g.randrange(6)
    if kind == 0:     # ties at 75 and 85 percent, and one off
        n = 20; k = g.choice([14, 15, 16, 17, 18]); H, W = 1, n + 1; ground = [g.choice([1, 100, 7_919, 2_000_000_000])]
        m = [[8] * n + [g.choice([0, 6, 8]) if j == 8 % years else 6] for j in range(years)]
        for j in range(8, years): m[j] = [g.choice([8, 10, 11]) if c < k else g.choice([1, 9, 12]) for c in range(n)] + [m[j][n]]
        return H, W, ground, m, None
    H, W = g.randint(1, 5), g.randint(1, 5); ground = [g.choice([1, 2, 3, g.randint(1, 2_000_000_000), 2_000_000_000]) for _ in range(H)]
    bad = [0, 14, 15, 77, 200, 255]; crop = g.choice([[8, 10, 11], [8, 9, 10, 11, 12], range(1, 14), [6, 9, 7]]); rate = g.choice([0, 0, .02, .1, .5])
    m = [[g.choice(list(crop)) for _ in range(H * W)] for _ in range(years)]
    if kind == 1:     # one gap
        m[g.randrange(years)][g.randrange(H * W)] = g.choice(bad)
    elif kind == 2:   # a year without data
        j = g.randrange(years); m[j] = [g.choice(bad)] * (H * W)
    else: m = [[g.choice(bad) if g.random() < rate else v for v in row] for row in m]
    out = g.choice([0, 0, .3, .9]); o = [g.random() < out for _ in range(H * W)]
    if same_mask: return H, W, ground, m, o
    m = [[-1 if (o[i] if kind != 5 else g.random() < out) else v for i, v in enumerate(row)] for row in m]; return H, W, ground, m, None
def text(rows): return ' | '.join(' '.join(map(str, r)) for r in rows)
def show(rows): return text([(-1 if s is None else 8 * s, -1 if u is None else 8 * u, c, a, l) for s, u, c, a, l in rows])
def feed(cmd, lines): return subprocess.run(cmd, input='\n'.join(lines) + '\n', capture_output=True, text=True).stdout.splitlines()
if __name__ == '__main__':
    folder, comp, n, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]); g = random.Random(seed); fixed = int(sys.argv[5]) if len(sys.argv) > 5 else None
    import os
    for prog, same in (('whole', False), ('source', True)):
        if not os.path.exists(f'{folder}/{prog}'): continue
        lines = []; want = []
        for _ in range(n):
            y = fixed or g.choice([8, 9, 9, 10, 12, 16, 17, 25, 33]); H, W, gr, m, o = case(g, y, same); mask = [0 if o and o[i] else 1 for i in range(H * W)]
            if same and not any(mask): mask[0] = 1
            lines.append(' '.join(map(str, [y, 2017, y, H, W, *gr, *mask, *[v for row in m for v in row]])))
            want.append(show(rule(y, H, W, gr, lambda j, r, c: None if m[j][r * W + c] == -1 or not mask[r * W + c] else m[j][r * W + c])))
        got = feed([f'{folder}/{prog}'], lines); bad = [i for i in range(n) if i >= len(got) or got[i] != want[i]]
        print(prog, n, 'inputs', sum(w.count('|') + 1 for w in want), 'seasons, missing', sum(s.startswith('-1') for w in want for s in w.split(' | ')), 'levels', [sum(s.endswith(f' {k}') for w in want for s in w.split(' | ')) for k in (0, 1, 2)], 'differ', len(bad))
        if bad:
            i = min(bad, key=lambda i: len(lines[i])); print(' input ', lines[i][:700]); a, b = got[i].split(' | ') if i < len(got) else ['?'], want[i].split(' | ')
            print('  first differing', next(((2017 + j, 'got', x, 'want', y) for j, (x, y) in enumerate(zip(a, b)) if x != y), (got[i:i+1], want[i][:200])))
    if comp != '-':
        lines = []; want = []
        for _ in range(n):
            y = fixed or g.choice([8, 9, 10, 16, 17, 25]); H, W, gr, m, o = case(g, y, True); s = g.randrange(y)
            m = [[-1 if o and o[i] else v for i, v in enumerate(row)] for row in m]
            lines.append(' '.join(map(str, ['sown', y, s, H, W, *gr, *[v for row in m for v in row]])))
            a, u, c, land, l = rule(y, H, W, gr, lambda j, r, c: None if m[j][r * W + c] == -1 else m[j][r * W + c])[s]
            want.append((f'no common land' if u is None else 'never' if u == 0 else f'percent {a} {8 * u} {10_000 * a // u} {l}') + f' {c} {land}')
        got = feed([comp], lines); bad = [i for i in range(n) if i >= len(got) or got[i] != want[i]]
        print('completions', n, 'inputs, by answer', {k: sum(w.startswith(k) for w in want) for k in ('no', 'never', 'percent')}, 'differ', len(bad))
        if bad: i = min(bad, key=lambda i: len(lines[i])); print(' input ', lines[i][:600], '\n  got', got[i:i+1], 'want', want[i])

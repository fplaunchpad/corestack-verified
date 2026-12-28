"""Makes input files and reads the results. For the tests."""
import collections, math, pathlib, struct, subprocess, tempfile
P = 625_000_000
M = -10**18
MAPS = ('inside', 'first', 'start', 'early', 'late', 'density')

def packed(h, w, maps, period=2, hectares=1, whole=0, sizes={}, head={}):
    """[maps] has a list of numbers for each map, row after row; a single number stands for the whole map, and one that is left out for 1 in
    `inside` and `start` and for 0 elsewhere. [sizes] gives a map another size than H by W, and [head] another number to a place of the first 17."""
    at = {m: sizes.get(m, (h, w)) for m in MAPS}; numbers = [h, w, period, hectares, whole] + [v for m in MAPS for v in at[m]]
    for k, v in head.items(): numbers[k] = v
    b = [struct.pack('<17q', *numbers)]
    for m in MAPS:
        v = maps.get(m, 1 if m in ('inside', 'start') else 0); n = at[m][0] * at[m][1]
        if isinstance(v, int): v = [v] * n
        b.append(struct.pack(f'<{len(v)}i', *v))
    return b''.join(b)

class Result:
    """The lines of the page as lists, and the two maps."""
    def __init__(self, code, page, out, w=None):
        self.code, self.page = code, page; lines = [l.split() for l in page.splitlines()]
        self.refused = page[8:].strip() if page.startswith('refused ') else None
        self.cells = [tuple(map(int, l[1:])) for l in lines if l[0] == 'cell']; self.residuals = [tuple(map(int, l[1:])) for l in lines if l[0] == 'residual']
        self.one = {l[0]: int(l[1]) for l in lines if len(l) == 2 and l[0] != 'refused'}
        v = struct.unpack(f'<{len(out) // 4}i', out) if out is not None else (); n = len(v) // 2; self.numbers, self.codes = list(v[:n]), list(v[n:])

def ran(program, data, folder):
    i, o = pathlib.Path(folder) / 'in', pathlib.Path(folder) / 'out'; i.write_bytes(data); o.unlink(missing_ok=True)
    r = subprocess.run([program, i, o], capture_output=True, timeout=120)
    return Result(r.returncode, r.stdout.decode(), o.read_bytes() if o.exists() else None)

def model(f):
    """The page and the two maps of an accepted file [f]: h, w, the arguments and the maps. A second program, by the same author."""
    h, w, period, hectares, whole = (f[k] for k in ('h', 'w', 'period', 'hectares', 'whole')); g = math.isqrt(10_000 * hectares) // 25
    inside, start, density, loss = f['inside'], f['start'], f['density'], f['early' if period == 1 else 'late']
    near = [(2 * i + 1 + g) // (2 * g) for i in range(max(h, w))]; cell = [(near[p // w], near[p % w]) for p in range(h * w)]
    size = collections.Counter(c for p, c in enumerate(cell) if inside[p] == 1); top = max(size.values(), default=0)
    kept = sorted(c for c in size if (1000 * size[c] > 999 * top if whole == 0 else size[c] == g * g)); number = {c: i + 1 for i, c in enumerate(kept)}
    known = [loss[p] >= 0 and density[p] >= 0 for p in range(h * w)]; of = {c: [0, 0, 0] for c in kept}
    for p, c in enumerate(cell):
        if inside[p] == 1 and known[p] and c in of: a = of[c]; a[0] += 1; a[1] += P * loss[p]; a[2] += density[p]
    lines = [f'side {g}', f'found {len(size)}', f'kept {len(kept)}'] + [f'cell {number[c]} {c[0]} {c[1]} {size[c]}' for c in kept] + [f'residual {number[c]} {n} {a} {e} {e - a}' for c, (n, a, e) in of.items()]
    able = [p for p in range(h * w) if inside[p] == 1 and start[p] == 1]; mine = [p for p in able if known[p]]
    e, o, d = P * len(mine), P * sum(loss[p] for p in mine), sum(density[p] for p in mine)
    share = lambda a, b: (2 * 10**6 * a + b) // (2 * b) if b else M
    lines += [f'unjudged {len(able) - len(mine)}', f'eligible {e}', f'observed {o}', f'predicted {d}', f'difference {d - o}', f'error {share(d - o, o)}', f'observed_share {share(o, e)}', f'predicted_share {share(d, e)}']
    numbers = [number.get(cell[p], 0) if inside[p] == 1 else 0 for p in range(h * w)]
    codes = [3 if l == 1 else -1 if l == -1 else 2 if y == 1 else -1 if y == -1 else x for x, y, l in zip(f['first'], f['early'], f['late'])]
    return '\n'.join(lines) + '\n', numbers, codes

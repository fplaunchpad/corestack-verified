"""rule.md sections 5 to 13, from the words. All decisions on exact fractions."""
from fractions import Fraction as F
from shared import atoms, nearest, exact, weight, rect


def million(v): return nearest(v * 10**6)


def overlaps(w, layer, surface='steps'):
    """Section 5. layer: list of (key or None, shape). Keys are whole numbers above 0."""
    a = atoms([w] + [s for _, s in layer], surface); keys = sorted({k for k, _ in layer if k})
    at = lambda q: {layer[s - 1][0] for s in q if s} - {None, 0}
    total = sum(a.values(), F(0))
    if total == 0: return None
    I = {k: sum((v for q, v in a.items() if k in at(q)), F(0)) for k in keys}
    I = {k: v for k, v in I.items() if v > 0}
    cover = sum((v for q, v in a.items() if at(q)), F(0))
    return dict(area=total, shared=I, cover=cover, double=sum(I.values(), F(0)) - cover)


def show(o):
    A = o['area']
    return dict(area=nearest(A), shared={k: (nearest(v), million(v / A)) for k, v in o['shared'].items()},
                open=million(1 - o['cover'] / A), double=million(o['double'] / A))


def ordered(o, least=F(0)):
    """Section 6. Keys with at least this share, the largest first, the lower key on a tie."""
    return sorted((k for k, v in o['shared'].items() if v / o['area'] >= least), key=lambda k: (-o['shared'][k], k))


def largest(o, enough=F(0)):
    r = ordered(o)
    if not r: return None
    s = o['shared'][r[0]] / o['area']
    return dict(key=r[0], share=million(s), tie=sum(o['shared'][k] == o['shared'][r[0]] for k in r) > 1, enough=s >= enough)


def yields(w, layer, known=F(1, 2), surface='steps'):
    """Section 7. layer: list of (yield in ten-thousandths or None, shape)."""
    use = [(n, s) for n, (y, s) in enumerate(layer, 1) if y is not None]
    o = overlaps(w, use, surface)
    if o is None: return None
    top = sum((v * layer[k - 1][0] for k, v in o['shared'].items()), F(0)) / 10**4; base = sum(o['shared'].values(), F(0)); share = o['cover'] / o['area']
    return dict(whole=million(top / o['area']), known=million(share),
                part=million(top / base) if base > 0 and share >= known else None, double=million(o['double'] / o['area']))


def rocks(w, layer, alluvium, by='rock', surface='steps'):
    """Section 8. layer: list of (rock number or 0, shape)."""
    o = overlaps(w, layer, surface)
    if o is None: return None
    if by == 'rock': r = ordered(o); top = r[0] if r else None
    else:
        named = [(n, s) for n, (k, s) in enumerate(layer, 1) if k]; p = overlaps(w, named, surface); r = ordered(p)
        top = layer[r[0] - 1][0] if r else None
    A = o['area']
    return dict(shares={k: million(v / A) for k, v in o['shared'].items()}, none=million(1 - o['cover'] / A), top=top,
                cls='No Data' if top is None else 'Alluvium' if top == alluvium else 'Hard-Rock')


def pixels(w, grid):
    """Section 11. (row, column) -> exact shared area; grid = x0, y0, dx, dy, rows, columns."""
    from shared import box_of
    import math
    x0, y0, dx, dy = map(exact, grid[:4]); b = box_of(w); out = {}
    total = sum(atoms([w]).values(), F(0))
    if total == 0: return None, {}
    r0, r1 = max(math.floor((y0 - b[3]) / dy), 0), min(math.ceil((y0 - b[1]) / dy), grid[4])
    c0, c1 = max(math.floor((b[0] - x0) / dx), 0), min(math.ceil((b[2] - x0) / dx), grid[5])
    for r in range(r0, r1):
        row = [rect(x0 + c * dx, y0 - (r + 1) * dy, x0 + (c + 1) * dx, y0 - r * dy) for c in range(c0, c1)]
        for q, v in atoms([w] + row).items():
            for s in q - {0}: out[r, c0 + s - 1] = out.get((r, c0 + s - 1), F(0)) + v
    return total, out


def mean(w, grid, values, enough=F(0)):
    """Section 11. values: (row, column) -> exact number or None."""
    A, I = pixels(w, grid)
    if A is None: return None
    use = {p: v for p, v in I.items() if values(p) is not None and values(p) >= 0}; base = sum(use.values(), F(0))
    share = base / A
    return dict(known=million(share), mean=nearest(sum((v * exact(values(p)) for p, v in use.items()), F(0)) / base * 10**4) if base > 0 and share >= enough else None)


TIMES = {8: 1, 9: 1, 10: 2, 11: 3}


def intensity(w, grid, maps, year, gap='known', enough=F(0)):
    """Section 12. maps: list of functions of (row, column) giving a code; year: which of them."""
    A, I = pixels(w, grid)
    if A is None: return None
    ok = lambda c: 1 <= c <= 13
    I = {p: v for p, v in I.items() if gap == 'zero' or ok(maps[year](p))}
    ever = sum((v for p, v in I.items() if any(m(p) in TIMES for m in maps)), F(0))
    known = sum((v for p, v in I.items() if ok(maps[year](p))), F(0)) / A
    top = sum((v * TIMES.get(maps[year](p), 0) for p, v in I.items()), F(0))
    if known == 0 or known < enough: return dict(known=million(known), ever=None, intensity=None)
    return dict(known=million(known), ever=million(ever / A), intensity=nearest(top / ever * 10**4) if ever > 0 else 0)

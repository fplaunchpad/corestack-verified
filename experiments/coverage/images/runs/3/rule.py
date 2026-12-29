"""The rule of rule_3.md, step by step, in exact arithmetic. A test of the words, no proof. None is missing; a refusal is its name."""
M = None; BIG = 10 ** 13


def nearest(p, q): return (2 * p + q) // (2 * q)
def out(v, a, b): return not a <= v <= b
def bad_class(c): return c is not M and out(c, 0, 255)


def groups(weights, classes, group, images, lo=-BIG, hi=BIG, least=0, a=1, b=1):
    """2. ((n, W, open), [(m, S, share)], [[(mean, reason, k, K, known share)]])"""
    n = len(weights); lists = [g for g in group if g != 'all']
    if n > 10 ** 7 or out(len(group), 1, 300) or len(images) > 1000 or n * len(images) > 10 ** 9 or any(out(len(g), 1, 256) for g in lists): return 'Size'
    if any(out(w, 1, 10 ** 12) for w in weights): return 'Weight'
    if any(map(bad_class, classes)) or any(bad_class(c) for g in lists for c in g): return 'Class'
    if out(lo, -BIG, BIG) or out(hi, -BIG, BIG) or lo > hi: return 'Limits'
    if any(v is not M and out(v, -BIG, BIG) for i in images for v in i): return 'Value'
    if out(least, 0, 10 ** 6): return 'Least'
    if out(a, 1, 10 ** 9) or out(b, 1, 10 ** 12): return 'Scale'
    W = sum(weights); first = (n, W, sum(w for w, c in zip(weights, classes) if c is M)); second = []; third = []
    for g in group:
        member = [j for j in range(n) if g == 'all' or (classes[j] is not M and classes[j] in g)]; S = sum(weights[j] for j in member)
        second.append((len(member), S, nearest(10 ** 6 * S, W) if n else M)); row = []
        for i in images:
            known = [j for j in member if i[j] is not M and lo <= i[j] <= hi]; k = len(known); K = sum(weights[j] for j in known)
            reason = 1 if n == 0 else 2 if not member else 3 if k == 0 else 4 if K * 10 ** 6 < least * S else 0
            row.append((M if reason else nearest(sum(weights[j] * i[j] for j in known) * a, K * b), reason, k, K, nearest(10 ** 6 * K, S) if member else M))
        third.append(row)
    return first, second, third


def rings(point, h, scale, inner, step, R, wanted, pixels):
    """3. the code of each pixel (x, y, class, height)"""
    (px, py), (kx, ky) = point, scale; G = 10 ** 9; place = lambda x, y: out(x, -180 * G, 180 * G) or out(y, -60 * G, 60 * G); height = lambda e: e is not M and out(e, -100_000, 1_000_000)
    if len(pixels) > 10 ** 7 or out(R, 1, 255) or out(len(wanted), 1, 256): return 'Size'
    if place(px, py): return 'Point'
    if out(kx, 1, 112_000_000) or out(ky, 1, 112_000_000): return 'Degree'
    if out(inner, 0, 10 ** 7) or out(step, 1, 10 ** 7): return 'Ring'
    if any(place(p[0], p[1]) for p in pixels): return 'Position'
    if any(bad_class(p[2]) for p in pixels) or any(map(bad_class, wanted)): return 'Class'
    if height(h) or any(height(p[3]) for p in pixels): return 'Height'
    codes = []
    for x, y, c, e in pixels:
        D = ((x - px) * kx) ** 2 + ((y - py) * ky) ** 2; r = lambda k: ((inner + k * step) * G) ** 2
        k = next((k for k in range(1, R + 1) if D <= r(k) and (D > r(k - 1) or inner == 0 == D)), 0)
        codes.append(0 if k == 0 or (c is not M and c not in wanted) or (e is not M and h is not M and e >= h) else M if c is M or e is M or h is M else k)
    return codes

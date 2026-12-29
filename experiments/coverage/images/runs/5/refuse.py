"""The refusals of rule_5.md, for the examples."""
among = lambda v, lo, hi: lo <= v <= hi
G, T = 10**9, 10**12


def refusal(tests=(), bands=(), weights=None, plus=0, over=1, a=1, b=1):
    """bands: (x, lines, limits). `weights` for a weighted sum"""
    if len(tests) > 4 or any(not 1 <= len(t[2]) <= 16 for t in tests) or any(len(l) > 3 for _, l, _ in bands) or (weights is not None and not 1 <= len(bands) <= 8): return 'Size'
    if any((v is not None and not among(v, 0, 65535)) or not among(m, 0, 65535) or any(not among(w, 0, 65535) for w in ok) for v, m, ok in tests): return 'Test'
    if any(x is not None and not among(x, -G, G) for x, _, _ in bands): return 'Value'
    if any(not (among(m, 1, G) and among(c, -T, T) and among(d, 1, G)) for _, l, _ in bands for _, m, c, d in l): return 'Line'
    if any(l is not None and not (among(l[0], -T, T) and among(l[1], -T, T) and among(l[2], 1, G) and l[0] <= l[1]) for _, _, l in bands): return 'Limits'
    if weights is not None and (any(not among(w, -G, G) for w in weights) or not among(plus, -T, T) or not among(over, 1, G)): return 'Weight'
    return None if among(a, 1, G) and among(b, 1, G) else 'Scale'

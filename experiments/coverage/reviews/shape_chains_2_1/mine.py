"""Section 4 of rule_2.md, written from the rule alone, before model.py or the second program was opened."""
M = None
MON = ['jan','feb','mar','apr','may','jun','jul','aug','sep','oct','nov','dec']
KIND = ['swc landscape level impact','agri impact hh, community','plantation','irrigation site level impact',
        'irrigation site level non rwh','household livelihood','others hh, community']
DEG = 10**15

def ring_in(ring, x, y):
    c = 0
    for i, (ax, ay) in enumerate(ring):
        bx, by = ring[(i+1) % len(ring)]
        if (ay > y) != (by > y):
            # longitude of edge at y, minus x, times (by-ay): sign
            d = by - ay
            v = (ax - x)*d + (y - ay)*(bx - ax)
            if (v > 0) == (d > 0) and v != 0: c += 1
    return c % 2
def in_outline(o, p):
    return any(sum(ring_in(r, *p) for r in part) % 2 for part in o)

def digits(s, i, lo, hi):
    j = i
    while j < len(s) and j - i < hi and '0' <= s[j] <= '9': j += 1
    return (s[i:j], j) if j - i >= lo else (None, i)
def year(st):
    if st is M: return M
    s = st.strip(' ')
    if not s: return M
    def good(y, m, d):
        if not (1900 <= y <= 2200 and 1 <= m <= 12): return False
        leap = y % 4 == 0 and (y % 100 != 0 or y % 400 == 0)
        return 1 <= d <= [31, 29 if leap else 28,31,30,31,30,31,31,30,31,30,31][m-1]
    # a
    y, i = digits(s, 0, 4, 4)
    if y and i < len(s) and s[i] in '-/':
        q = s[i]; m, j = digits(s, i+1, 1, 2)
        if m and j < len(s) and s[j] == q:
            d, k = digits(s, j+1, 1, 2)
            if d and (k == len(s) or s[k] in ' T'):
                return int(y) if good(int(y), int(m), int(d)) else M
    d, i = digits(s, 0, 1, 2)
    if d and i < len(s) and s[i] == '-':
        m, j = digits(s, i+1, 1, 2)
        if m: m = int(m)
        else:
            w = s[i+1:i+4]
            if len(w) == 3 and all(ord(c) < 128 for c in w) and w.lower() in MON: m, j = MON.index(w.lower())+1, i+4
            else: return M
        if j < len(s) and s[j] == '-':
            for n in (4, 2):
                t, k = digits(s, j+1, n, n)
                if t and (k == len(s) or s[k] == ' '):
                    v = int(t) if n == 4 else 2000+int(t)
                    return v if good(v, m, int(d)) else M
    return M
def kind(k):
    if k is M: return 0
    s = ''.join(chr(ord(c)+32) if 'A' <= c <= 'Z' else ' ' if c in '-_\t\n\r' else c for c in k)
    s = ' '.join(w for w in s.split(' ') if w)
    return KIND.index(s)+1 if s in KIND else 0

def solve(a, regions, works):
    first, last, unknown, shared, least = a
    if not (1900 <= first <= last <= 2200 and last-first+1 <= 100 and unknown in (0,1,2) and shared in (0,1)
            and 0 <= least <= 10**6): return 'Argument'
    if len(regions) > 10**7 or len(works) > 10**6: return 'Size'
    if any(t is not M and len(t) > 1000 for _, s, k in works for t in (s, k)): return 'Size'
    n = sum(1 + sum(1 + len(r) for r in p) for _, o in regions for p in o)
    if n > 10**8: return 'Size'
    ok = lambda p: abs(p[0]) <= 180*DEG and abs(p[1]) <= 60*DEG
    if any(not 1 <= i <= 10**9 for i, _ in regions) or any(not ok(c) for _, o in regions for p in o for r in p for c in r) \
       or any(p is not M and not ok(p) for p, _, _ in works): return 'Range'
    ids = sorted({i for i, _ in regions})
    t, f, nopos = {}, dict(undated=0, other=0, left=0, outside=0, counted=0), 0
    for p, s, k in works:
        if p is M: nopos += 1
        y, c = year(s), kind(k)
        rs = [] if p is M else sorted({i for i, o in regions if in_outline(o, p)})
        if not shared: rs = rs[:1]
        if y is M: f['undated'] += 1
        elif not first <= y <= last: f['other'] += 1
        elif c == 0 and unknown == 2: f['left'] += 1
        elif not rs: f['outside'] += 1
        else:
            f['counted'] += 1
            if c == 0 and unknown == 1: c = 7
            for r in rs: t[r, y, c] = t.get((r, y, c), 0) + 1
    tot = {i: sum(v for (r, _, _), v in t.items() if r == i) for i in ids}
    return dict(counts=t, total=tot, low={i: int(tot[i] < least) for i in ids}, five=list(f.values()), nopos=nopos)

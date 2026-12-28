"""Made-up questions for the tests, as lists of whole numbers. Few and small numbers, so that ties, corners on sides, sides on sides,
points at a limit and missing numbers are common."""
class Count(int): """A count or the kind of a thing: another value makes other places of all that follows."""
def counted(l, flat=lambda v: v): return [Count(len(l))] + [w for v in l for w in flat(v)]
runs = lambda l: counted(l, lambda r: counted(r))
outline = lambda o: counted(o, runs)
class Made:
    def __init__(s, R): s.R = R
    def corner(s, n, far=False): R = s.R; return (R.randint(-1, n), R.randint(-1, n)) if not far or R.random() < .97 else (R.choice([-181, 180, 181, 0]) * s.u, R.choice([-61, 60, 61]) * s.u)
    def ring(s, n):
        R = s.R
        if R.random() < .4:
            x, y, w, h = R.randint(0, n - 1), R.randint(0, n - 1), R.randint(1, n), R.randint(1, n); r = [(x, y), (x + w, y), (x + w, y + h), (x, y + h)]
            return r[::R.choice([1, -1])]
        return [s.corner(n, True) for _ in range(R.choice([2, 3, 3, 3, 4, 4, 5, 6]) if R.random() < .3 else R.randint(3, 6))]
    def outline(s, n=None):
        n = n or s.n; R = s.R
        return [[s.ring(n) for _ in range(R.choice([0, 1, 1, 1, 1, 1, 1, 2, 2, 3]) if R.random() < .3 else R.randint(1, 2))] for _ in range(R.choice([0, 1, 2, 3]) if R.random() < .15 else R.choice([1, 1, 2]))]
    def line(s): R = s.R; return [[s.corner(s.n + 2, R.random() < .2) for _ in range(R.randint(0 if R.random() < .05 else 1, 4))] for _ in range(R.randint(0 if R.random() < .05 else 1, 2))]
    def feature(s):
        R = s.R; kind = int(R.random() < .3)
        return [kind] + [R.choice([-1, -1, 1, 7]) for _ in range(3)] + (outline(s.outline()) if kind else runs(s.line()))
    def features(s): return [-1] if s.R.random() < .15 else counted([s.feature() for _ in range(s.R.randint(0, 3))], lambda v: v)
    def bodies(s): return counted([s.outline() for _ in range(s.R.randint(1, 3))], outline)
    def grid(s, size): R = s.R; return [R.randint(-2, 2), R.randint(0, 6), R.randint(0 if R.random() < .03 else 1, size), R.randint(0 if R.random() < .03 else 1, size)]
    def table(s):
        R = s.R; rows, cols = R.randint(0, 4), R.randint(0, 4); v = [R.choice([-2, -1, 0, 1, 2, 3, 4, 5, 9, 17, 18, 36, 72, 144]) for _ in range(rows * cols)]
        return [rows, cols] + s.grid(4) + R.choice([[0], [0], [1, R.choice([0, 1, 5])]]) + v
    def limit(s, u): return s.R.choice([0, 1, 100, 1500, 9999, 10_000, 10_000] + [-1, 10_001] * (s.R.random() < .1))
    def one(s, what=None):
        R = s.R; what = what or R.randint(1, 7); s.n = R.choice([3, 5, 8])
        s.u = u = R.choice([1, 2, 5, 10 ** 9]) if what in (1, 5) else R.choice([3, 50, 110, 1000, 110_574, 110_574_276])
        if R.random() < .01: s.u = u = R.choice([0, -1])
        if what == 1: return [1, u] + counted([s.line() for _ in range(R.randint(0, 3))], runs) + s.bodies()
        if what == 2: return [2, u, s.limit(u), R.randint(0, 1), R.randint(0, 1), R.randint(0, 1)] + s.features() + s.features() + s.bodies()
        if what == 3:
            pixels = lambda: [0] + counted([(R.randint(-1, 6), R.randint(-1, 6)) for _ in range(R.randint(0 if R.random() < .1 else 1, 5))])
            return [3, u, R.randint(0, 1)] + s.grid(2) + s.table() + s.table() + counted([pixels() if R.random() < .7 else [1] + outline(s.outline()) for _ in range(R.randint(1, 3))])
        if what == 4:
            y = R.randint(0, 4); top = R.choice([1, 3, 10_000]); share = lambda: R.choice([-1, 0, 0, R.randint(0, top), R.randint(0, top)] + [-2, 10_001] * (R.random() < .01)); size = lambda: y + (R.random() < .01)
            return [4, R.randint(0, 1), R.randint(0, 1)] + counted([[v for _ in range(3) for v in counted([share() for _ in range(size())], lambda v: [v])] for _ in range(R.randint(0, 5))])
        if what == 5: return [5, u, R.randint(0, 1)] + s.bodies()
        if what == 6:
            rows, cols = R.randint(0, 4), R.randint(0, 4); m = R.randint(0 if R.random() < .05 else 1, 3); odd = R.random() < .02
            table = lambda i: [rows + (odd and i == 1), cols] + [R.choice([-1, 0, 1, 2, 3, 4, 5]) for _ in range((rows + (odd and i == 1)) * cols)]
            return [6, u, *s.corner(8, True), s.limit(u), R.randint(0, m + 1) if R.random() < .1 else R.randint(1, max(m, 1)), *s.grid(3)] + counted([table(i) for i in range(m)])
        return [7, u, *s.corner(s.n, R.random() < .1), s.limit(u)] + counted([s.outline() for _ in range(R.randint(0, 4))], outline)

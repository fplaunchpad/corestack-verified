"""The smallest inputs for the changes that nothing refuses: small.py RIGHT NAME=CHANGED ..."""
import sys, json, own
M = None
def q(c, **k): return {'question': 'gaps', 'cells': c, 'low': 0, 'reach': 'size', 'tie': 'mean', 'a': 1, 'b': 1} | k
six = [[M]*19 for _ in range(19)]
for k, (x, y) in enumerate(((1, 18), (6, 17), (10, 15), (15, 10), (17, 6), (18, 1))): six[18-y][18-x] = 0 if k < 4 else 90
Q = {'A1': (q([[M]*4+[0], [M, 0, M, M, M], [1, M, M, M, M], [M]*5, [M]*5, [M]*5], a=100), 5, 4), 'A2': (q([[M], [M], [5]], reach=1), 0, 0), 'A3': (q([[M, M], [M, 5]], reach=1), 0, 0),
     'A4': (q(six), 18, 18), 'A6': (q([[M, 5], [M, M]], reach=1), 1, 0), 'A7h': (q([[5, M], [M, M], [M, M], [M, M]]), 3, 1), 'A7': (q([[5, M], [M, M], [M, M], [M, M]]), 3, 1)}
for a in sys.argv[2:]:
    k, p = a.split('='); x, j, i = Q[k]; r, w, o = own.run(sys.argv[1], [x])[0], own.run(p, [x])[0], own.answer(x); f = lambda d: (d['values'][j][i], d['marks'][j][i]); assert r == o; print(k, json.dumps(x) if k != 'A4' else 'six cells at n = 325', 'row', j, 'column', i, 'right', f(r), 'wrong', f(w))

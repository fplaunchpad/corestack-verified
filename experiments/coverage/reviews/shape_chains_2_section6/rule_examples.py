from own import *
b = lambda x0, y0, x1, y1: [[(x0, y0), (x1, y0), (x1, y1), (x0, y1)]]
d = lambda v: int(D(str(v)) * U)
box = lambda *v: b(*map(d, v)); ln = lambda *v: [(d(v[i]), d(v[i + 1])) for i in range(0, len(v), 2)]
o = [box(78, 13.495, 78.01, 13.505)]
E61 = [('Asha Nadi', [ln(77.99, 13.5, 78.03, 13.5)]), (None, [ln(77.99, 13.5, 78.03, 13.5)]), ('asha-nadi', [ln(77.99, 13.501, 78.03, 13.501)]), ('Asha Nadi', [ln(77.99, 13.499, 78.03, 13.499)]),
  ('Kala', [ln(78, 13.49, 78, 13.51)]), ('Bela', [ln(78.01, 13.49, 78.01, 13.51)]), ('NA', [ln(77.99, 13.6, 78.03, 13.6)])]
p = [box(78.005, 13.5, 78.015, 13.505)]
print(answer((o, E61, [(None, p), (None, [box(70, 13.5, 70.1, 13.6)]), (None, p), (None, [])])))
print(answer((o, [('Asha', [[(0, 0)]]), ('Asha', [])], []))); print(answer((o, [('A', [ln(77.99, 13.5, 78.03, 13.5)] * 2)], []))); print(answer(([], [], [])))
print([K(j) for j in (0, -1, 1300, 1349, 1350, 2860, 3699, 5999)], [scales(int(v * 10**9)) for v in (0, 13.5, 28.6, 60)])

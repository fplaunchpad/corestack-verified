"""An input for each of the 60 changes: the answer of the changed program (prog/N, built by try.py) and of the built one. Writes changes.csv."""
import csv, json, pathlib, re, struct, subprocess, sys
O = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(O/'base/native/recharge')); import model as m
sys.path.insert(0, str(O)); import changes
RIGHT = O/'base/native/build/recharge/recharge'; T = O/'tmp'; M = m.M; say = lambda l: ' '.join(map(str, l)); U = 10 ** 15
sq = lambda a, b, c, d: [[[(a, b), (c, b), (c, d), (a, d)]]]
A = lambda t, f, age='Eocene': (t, t, age, f); rock = lambda name, l, may=None, group=None, age=None, how=0: say(m.rock(how, 1, 1, group, name, age, l, may or list(range(1, len(l) + 1))))
S, L = A('Sandstone', 1200), A('Limestone', 600)
G = 10 ** 13; st = lambda lines, times=1, box=sq(0, 0, 100 * G, 100 * G), k=(10 ** 8, 10 ** 8), area=10 ** 9: say(m.streams(*k, area, times, box, lines))
P = lambda *p, lim=None: ('potential', m.potential_file(lim is None, *(lim or (0, 0)), list(p))); C = lambda *p, fill=0, top=None: ('clart', m.clart_file(fill, top, list(p))); H = lambda h, w, e, s, v, hh=None: ('heights', m.heights_file(hh or h, w, e, s, h, w, v))
r3 = lambda side, e, t, l: say(m.raster(side, e, t, l)); d = lambda v, k=2, l=0, i=1: (v, i, l, k)
tab = say([7, 0, 1, 7, 9, *map(ord, 'Upto 2')]); up2 = lambda s: say(m.yields(0, [s])); mid = lambda s: say(m.yields(1, [s])); last = ('potential', None)
I = {'a1': rock('Meta-basalt', [A('Basalt', 1200)]), 'a2': rock('ZINC', [A('zinc', 1200)]), 'a3': rock('Shale', [A('Shale', 1000)]), 'a4': rock('Sandstone', [S, A('Sandstone', 600)]), 'a5': rock('QX', [S], age='Eocene'),
 'a6': mid('Upto 5-2%'), 'a7': up2('\tUpto 2%'), 'a8': P(d(0), d(334), d(1000)), 'a9': P(d(0), d(5, 0, 1), d(9)), 'a10': P(d(0, 0), d(500), d(1000)), 'a11': C((1, 1, (1, 16)), (1, 1, (1, 1))), 'a12': C((1, 1, (1, 2 * 10 ** 24)), (1, 1, (1, 1))),
 'a13': H(2, 2, [30000] * 2, [30000] * 2, [0, 300, 0, 300]), 'a14': H(2, 2, [30000] * 2, [20000] * 2, [0, 300, 0, 300]), 'a15': st([(1, [[(0, 5), (7000, 5)]])], area=1), 'a16': st([(1, [[(-10 * G, 50 * G), (10 * G, 50 * G)]])]), 'a17': st([(0, [[(10 * G, 10 * G), (50 * G, 10 * G)]])]),
 'a18': r3(10, 1, 0, [(7, sq(0, 0, 20, 20))]), 'a19': r3(10, 0, 1, [(7, sq(0, 0, 20, 10)), (8, sq(0, 10, 10, 20))]), 'a20': r3(10, 0, 0, [(7, sq(0, 0, 14, 20)), (None, sq(0, 0, 20, 1))]),
 'b1': rock('Sand. stone', [A('Sand', 1200)]), 'b4': rock('Shale', [A('Shale', 1500)]), 'b7': up2('\tUpto 2%'), 'b8': P(d(0), d(667), d(1000)), 'b10': P(d(0, i=0), d(500), d(1000)), 'b11': C((1, 3, (0, 1)), (1, 3, (0, 1))), 'b12': C((1, None, (1, 1)), (1, 1, (1, 100))),
 'b13': H(3, 3, [30000] * 3, [30000] * 3, [0, 300, 600, 0, None, 600, 0, 300, 600]), 'b15': st([(0, [[(10 * G, 10 * G), (50 * G, 10 * G)]])]), 'b17': st([(1, [[(0, 10 * G), (0, 90 * G)]])]), 'b18': r3(10, 0, 0, [(7, sq(0, 0, 20, 20)), (8, sq(0, 0, 10, 20))]), 'b19': st([(1, [[(10 * G, 10 * G), (50 * G, 10 * G)]])], times=100), 'b20': st([(1, [[(10 * G, 10 * G), (50 * G, 10 * G)]])], times=7),
 'c1': ('potential', struct.pack('<4q', 1, 0, 10, 1_000_002) + struct.pack('<q3B', 5, 1, 0, 2) * 1_000_002), 'c2': None, 'c3': P(d(10 ** 15 + 1)), 'c4': '\n' + st([]) + '\n', 'c5': st([(1, [[(10 * G, 10 * G), (50 * G, 10 * G)]])], area=1), 'c6': st([]).replace(' ', '\r'), 'c7': st([(1, [[(10 * G, 10 * G), (80 * G, 10 * G)]])]),
 'c8': P(d(0), d(500), d(1000)), 'c9': P(d(0), (5, 1, None, 2), d(9)), 'c10': P(d(0), d(5, 3), d(1000, 2)), 'c11': C((1, 1, (5, 100)), (1, 1, (1, 1))), 'c12': C((1, 1, (1, 10 ** 6)), (1, 1, (9, 10 ** 6))), 'c13': H(1, 2, [30000], [30000], [0, 300], hh=1), 'c14': H(2, 2, [30000] * 2, [20000] * 2, [0, 0, 300, 300]),
 'c15': r3(10, 0, 0, [(7, sq(0, 0, 10, 10)), (8, sq(10, 0, 20, 10))]), 'c16': r3(10, 0, 1, [(None, sq(0, 0, 20, 20)), (7, [[[(3, 1), (17, 1), (17, 4), (3, 4)]]])]), 'c17': r3(10, 0, 1, [(7, sq(0, 0, 40, 40)), (8, [[[(5, 40), (35, 40), (5, 3)]]])]), 'c18': st([(1, [[(50 * G, 90 * G), (50 * G, 10 * G)]])]), 'c19': st([(1, [[(500 * G, 10 * G), (900 * G, 10 * G)]])]), 'c20': 'x'}
for a, b in {'b2': 'a12', 'b3': 'a4', 'b5': None, 'b6': 'a6', 'b9': 'a9', 'b14': 'a14', 'b16': 'a18'}.items(): I[a] = I[b] if b else None
I['b5'] = st([(1, [[(0, 5), (5000, 5)]])], area=1)
q = m.heights_file(1, 2, [30000], [30000], 1, 3, [0, 300, 600]); I['c13'] = ('heights', q)
def run(p, how, data):
    i, o = T/'in', T/'out'; i.write_bytes(data); o.unlink(missing_ok=True); r = subprocess.run([p, *how, i, o], capture_output=True, text=True); out = o.read_bytes() if o.exists() else b''
    if how == ['heights'] and out: s = ' '.join('missing' if not any(out[k + 16:k + 32]) else str(m.F(int.from_bytes(out[k:k + 16], 'little'), int.from_bytes(out[k + 16:k + 32], 'little'))) for k in range(0, len(out), 32))
    elif how: s = f'{len(out)} pixels, the last {out[-1]}' if len(out) > 99 else ' '.join(map(str, out))
    else: s = f'{out.count(10)} lines' if len(out) > 9999 else out.decode().replace('\n', ' / ')
    return f'exit {r.returncode}, {r.stdout.strip()}, {s}'
def show(how, data): 
    if not how: return data.decode().replace('\n', ' / ').replace('\r', ' <return> ') if len(data) < 3000 else f'{data.count(10)} lines, the first {data[:60]}'
    n = {'potential': 11, 'clart': 34}.get(how[0]); 
    return (f'{how[0]} file of {len(data)} bytes' + ('' if len(data) > 3000 else ', hex ' + data.hex()))
if __name__ == '__main__':
    stop = json.loads((O/'stopped.json').read_text()) if (O/'stopped.json').exists() else {}; bad = []
    with open(O/'changes.csv', 'w', newline='') as f:
        w = csv.writer(f); w.writerow('number kind where compiles stopped_by input wrong_result right_result'.split())
        for n, kind, what, how_ in changes.A:
            x = I[n]
            if n == 'c2': x = '\n'.join([r3(1, 0, 0, [(-10 ** 15, sq(0, 0, 1000, 1000))])] * 8)
            how, data = ([], (x + '\n').encode()) if isinstance(x, str) else ([x[0]], x[1])
            a, b = run(O/'prog'/n, how, data), run(RIGHT, how, data)
            if a == b and how == [] and n[0] in 'abc':
                import random
                for seed in range(200):
                    r = random.Random(seed); l = [say(m.made(r)) for _ in range(300)]; (T/'in').write_text('\n'.join(l) + '\n'); z = []
                    for p in (O/'prog'/n, RIGHT): subprocess.run([p, T/'in', T/'out'], check=True, capture_output=True); z.append((T/'out').read_text().split('\n'))
                    k = [j for j in range(300) if z[0][j] != z[1][j]]
                    if k: x = min((l[j] for j in k), key=len); data = (x + '\n').encode(); a, b = run(O/'prog'/n, how, data), run(RIGHT, how, data); break
            if a == b: bad.append(n)
            w.writerow([n, kind, what + ' (' + ', '.join(dict.fromkeys(c[0] for c in how_)) + ')', 'yes', stop.get(n, ''), show(how, data), a[:400], b[:400]]); print(n, '|', a[:110], '|', b[:110], '' if a != b else '  <<<< SAME')
    print('no difference:', bad)

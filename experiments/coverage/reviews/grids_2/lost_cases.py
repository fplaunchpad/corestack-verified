"""The README's way to see lines that met none, on made-up tables: lost_cases.py BASE. `left` with a mark, less the lines without one, against `inner`."""
import sys, random, subprocess, pathlib, tempfile
sys.dont_write_bytecode = True; base = pathlib.Path(sys.argv[1]).resolve(); sys.path.insert(0, str(base / 'native/grids')); import model as M
G = base / 'native/build/grids/grids'
def ask(qs):
    with tempfile.TemporaryDirectory() as t:
        a, b = pathlib.Path(t) / 'i', pathlib.Path(t) / 'o'; a.write_text(''.join(M.say(q) + '\n' for q in qs)); subprocess.run([G, a, b], check=True, capture_output=True); return [[int(v) for v in l.split()] for l in b.read_text().split('\n')[:-1]]
def read(a):
    i = 1
    def text():
        nonlocal i
        n = a[i]; i += 1
        if n < 0: return None
        s = ''.join(map(chr, a[i:i + n])); i += n; return s
    def many(f):
        nonlocal i
        n = a[i]; i += 1; return [f() for _ in range(n)]
    cols = many(text); return cols, many(lambda: (text(), [text() for _ in cols], many(text))), a[i + 1:]
r = random.Random(1); qs, all_ = [], []
for _ in range(6000):
    k = lambda: r.choice(['A', 'B', 'C', '', None]); v = lambda: r.choice(['1', '2', None, '']); names = ['x', 'y', 'z']
    table = lambda n, mark=(): (lambda c: (c + [m for m in mark], [(k(), [v() for _ in c] + ['1' for _ in mark]) for _ in range(r.randint(0, n))]))(r.sample(names, r.randint(0, 3)))
    first = table(4); further = [None if r.random() < .15 else table(3, [f'met{i}']) for i in range(r.randint(0, 3))]; tw, cl = r.choice(['all', 'refuse']), r.choice(['first', 'last'])
    bare = [t and (t[0][:-1], [(q, vs[:-1]) for q, vs in t[1]]) for t in further]; all_.append((first, further, bare, tw)); qs += [M.tables(j, tw, cl, first, l) for j, l in (('left', further), ('inner', further), ('inner', bare))]
A = ask(qs); wrong = refused = more = 0
for n, (first, further, bare, tw) in enumerate(all_):
    a, b, c = A[3 * n:3 * n + 3]
    if a[0] or b[0] or c[0]: refused += 1; wrong += not a == b == c; continue
    (ca, la, xa), (cb, lb, xb), (cc, lc, xc) = map(read, (a, b, c)); marks = [i for i, m in enumerate(ca) if m.startswith('met')]; left = [l for l in la if all(l[1][i] is not None for i in marks)]
    plain = [(k, [v for m, v in zip(ca, vs) if not m.startswith('met')], d) for k, vs, d in left]; wrong += left != lb or plain != lc or xa != xb or xa != xc
    keys = [set(q for q, _ in t[1] if q is not None) for t in further if t]; lost = sum(any(q not in s for s in keys) for q, _ in first[1]); more += len(la) - len(left) != lost
    if len(la) - len(left) != lost: assert tw == 'all'
print(len(all_), 'made-up questions,', refused, 'refused,', wrong, 'where the way fails; the number of lines without a mark is not that of the lines of the first table that are lost in', more, '(only with `all`)')
f = (['a'], [('A', ['1'])]); t = [(['m1'], []), (['m2'], [('A', ['1'])] * 3)]
print('one line, that misses table 1 and is three times in table 2:', len(read(ask([M.tables('left', 'all', 'last', f, t)])[0])[1]), 'lines without a value in m1')
wide = ([str(i) for i in range(1000)], [('A', ['1'] * 1000)])
print('a further table with 1,000 columns, and with the mark:', [a[0] for a in ask([M.tables('inner', 'all', 'last', f, [wide]), M.tables('left', 'all', 'last', f, [(wide[0] + ['m'], [('A', ['1'] * 1001)])])])])
big = (['a'], [('A', [None])] * 4000 + [('B', [None])] * 4000); one = (['b'], [('B', [None])] * 2000); two = (['c'], [('A', [None])] * 2600)
print('inner has 8,000,000 lines and then none, left more than 10,000,000 after table 2:', [a[0] for a in ask([M.tables('inner', 'all', 'last', big, [one, two]), M.tables('left', 'all', 'last', big, [one, two])])])
print('the mark has the name of a column of the first table, which has a value there:', read(ask([M.tables('left', 'all', 'last', (['met'], [('Z', ['1'])]), [(['met'], [('A', ['1'])])])])[0])[1])

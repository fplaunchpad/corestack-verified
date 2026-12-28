"""Questions to add to examples.py, whose answers follow from the words of the rule: fix_examples.py EXAMPLES.py PROGRAM"""
import importlib.util, sys, subprocess, tempfile, pathlib
s = importlib.util.spec_from_file_location('ex', sys.argv[1]); x = importlib.util.module_from_spec(s); s.loader.exec_module(x)
n0 = len(x.E); M, TOP = x.M, x.TOP; x.A, x.G, x.D, x.T = 1, 2, 3, 4
x.name = lambda what, table, text, *want: x.ok(what, [5, table, len(text), *map(ord, text)], *want)
x.name('a name of any length', x.A, 'Hard' + ' ' * 2000 + 'Rock', 0, 0); x.name('a long name that is none', x.A, 'x' * 2000, M, 6)
x.ok('1,001 marks and 1,001 values', [21, 1001, *range(1001), 1001, *(v for i in range(1001) for v in (1, i + 500))], *([M] * 501), *range(1001, 1501))
for c in (0x2010, 0x2011, 0x2012, 0x2014, 0x2212, 0xff0d, 0x2003, 0x2009, 0x200b, 0x2028, 0x3000, 0xfeff): x.name(f'sign {c:x} between', x.A, 'hard' + chr(c) + 'rock', M, 6)
for t, a in ((x.A, 'hard roc\u212a'), (x.G, '\u017fafe'), (x.G, '\u0455afe'), (x.T, '\uff33AND'), (x.T, 's\u0430nd')): x.name(f'a letter that looks alike, {a}', t, a, M, 6)
for t, l in ((x.A, ('hard', 'rock', 'none', 'unknown', 'na', '0', '1')), (x.G, ('saline', 'semi', 'over', 'not', 'semicritical', 'unknown', '-9999')), (x.D, ('drained', 'well', 'poorly', 'moderately drained')), (x.T, ('clay (light)', 'loamy', 'silty', 'sandy', 'rocky'))):
    for n in l: x.name(f'{n} is no name', t, n, M, 6)
for j in (1, 2, 11, 50, 100):
    for v, why in ((TOP + 1, 13), (-1, 13)): x.says(f'6: year {j} is {v}', x.share([(1, 1, *(v if i == j else 0 for i in range(1, 101)))], [(1, 0)]), why); x.says(f'11: year {j} is {v}', x.ever(list(range(2000, 2100)), [(1, 1, *(v if i == j else 0 for i in range(1, 101)))]), why)
x.says('6: 101 years, no layer', x.share([(1,)], [(1, 0)], n=101)[:6] + [1, 0, 1, 1, 1, 0], 12); x.says('11: 101 years, no layer', x.ever(list(range(2000, 2101)), None), 12)
x.ok('one year of 100 is known', x.share([(1, 100, *[M] * 99, 50)], [(1, 100)]), 5000, 0, 1, 100, 10000, 0)
x.ok('100,001 watersheds asked for', x.cells([(1, 5)], [1] * 100001), *[5, 0] * 100001)
x.ok('latest, 100 years back', x.ever([2000], [(1, 7, 9)], 1, 2100), 9, 0, 2000)
x.ok('t of 0 and values of 0', x.soil([0] * 11, 100, 0, 0), 10000, 0, 95, 0, 100, 0, 100, 0)
x.E.append(('the second layer has 10,000,001 lines', '7 0 0 1 1 0 1 1 1 1 0 1 10000001' + ' 1 5' * 10_000_001, '12'))
with tempfile.TemporaryDirectory() as t:
    i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; new = x.E[n0:]; i.write_text('\n'.join(l for _, l, _ in new)); subprocess.run([sys.argv[2], i, o], check=True, stdout=subprocess.DEVNULL); got = o.read_text().split('\n')[:-1]
bad = [(n, l[:80], g[:60], w[:60]) for (n, l, w), g in zip(new, got) if g != w]
print(len(new), 'new questions,', len(bad), 'wrong', bad[:3]); sys.exit(bool(bad))

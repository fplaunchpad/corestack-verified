#!/usr/bin/env python3
"""Changes each number of the input alone and looks for an effect: python3 -I effects.py PROGRAM

A proof cannot show that an input was left out of every statement. Here each number of some files that are accepted is replaced by others.
[result]: another accepted file with another result. [refused]: only a refusal. [none]: nothing changes. What is expected is written below, and
README.md says why the rule wants the last two."""
import pathlib, struct, sys, tempfile
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); from forms import *
binary = sys.argv[1]; folder = pathlib.Path(tempfile.mkdtemp()); bad = done = 0
def effect(program, data, place, size, values):
    code = '<q' if size == 8 else '<i'; before = run(binary, program, data, folder); seen = set() if before[0] == 0 else {'wrong'}
    for v in values:
        r = run(binary, program, data[:place] + struct.pack(code, v) + data[place+size:], folder)
        seen.add('none' if r == before else 'refused' if r[0] == 2 else 'result' if r[0] == 0 else 'wrong')
    return next(w for w in ('wrong', 'result', 'refused', 'none') if w in seen)
def look(program, name, data, numbers, cells):
    """[numbers]: name, values and what is expected for each of eight bytes. [cells]: the same for each of the four bytes after them, or a list."""
    global bad, done
    todo = [(n, 8*i, 8, v, w) for i, (n, v, w) in enumerate(numbers)] + [(n, 8*len(numbers) + 4*i, 4, v, w) for i, (n, v, w) in enumerate(cells)]
    if len(data) != 8*len(numbers) + 4*len(cells): sys.exit(f'{name}: the numbers do not fill the file')
    for n, place, size, values, want in todo:
        got = effect(program, data, place, size, values); done += 1
        if got != want: bad += 1; print(f'WRONG {program}, {name}: {n}: {got} and not {want}')
D = DEGREE
def maps(name, kind, expected, **k):
    # Two losses, at 50 and at 25 m, one pixel outside the district, and one that is not known.
    m = [[1]*8 + [0] + [1]*3, [5]*12, [1, 1, 1, 0]*3, [1, 1, 1, 0, 1, -1, 1, 0, 1, 1, 0, 1], [0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 1]]
    data = maps_file(kind, 3, 4, m, **k); side = [('size', (2, 5), 'refused')]*10
    head = [(n, v, expected.get(n, 'result')) for n, v in (('kind', (1, 2, 3)), ('H', (2, 4)), ('W', (3, 5)), ('x0', (1, -5, 7*D, 2**63-1)), ('y0', (1, -5, 40*D, 2**63-1)), ('dx', (26_000, 50_000, 5*10**11)), ('dy', (26_000, 50_000, 5*10**11)),
        ('regrown', (0, 1)), ('border', (0, 1)), ('blank', (0, 1)), ('share', (1, 1000)))]
    look('maps', name, data, head + side, [(f'{NAMES[i]} {p}', (0, 1, 2), 'result') for i in range(5) for p in range(12)])
# Two new columns of 25 m on five source ones of 10 m: their centres are in the second and the fourth, and no other is looked at but for its range.
skipped = maps_file('metres', 1, 5, [[1]*5, [5]*5, [1]*5, [1]*5, [0]*5], dx=10_000, dy=25_000)
for i in range(5):
    for p in range(5):
        for values, want in (((0, 1, 7 if i == 1 else 0), 'result' if p in (1, 3) else 'none'), ((-2, 5000), 'refused')):
            got = effect('maps', skipped, 168 + 20*i + 4*p, 4, values); done += 1
            if got != want: bad += 1; print(f'WRONG maps, pixels of 10 m: {NAMES[i]} {p}: {got} and not {want}')
SIZES = {'H': 'refused', 'W': 'refused'}
maps('metres', 'metres', SIZES | {'kind': 'result', 'x0': 'none', 'y0': 'none'}, dx=25_000, dy=25_000, regrown=0)
# Pixels of 0.0003 degrees at 30 degrees N. The size of a pixel in units is no size in mm, so the other kind is refused.
maps('degrees', 'degrees', SIZES | {'kind': 'refused', 'x0': 'refused'}, x0=78*D, y0=30*D, dx=3*10**11, dy=3*10**11, regrown=0)
risk, use = [3, 500, 800, 1000, -1, 900], [1, 1, 1, 1, 1, 0]
for top in (0, 1000):
    # The last risk has no use, so it counts only when it is no risk at all.
    look('classes', f'top {top}', classes_file(5, top, risk, use), [('risks', (5, 7), 'refused'), ('uses', (5, 7), 'refused'), ('n', (4, 6), 'result'), ('top', (0, 1000, 5000), 'result')],
        [(f'risk {i}', (0, 400, 1000, -1), 'none' if i == 5 else 'result') for i in range(6)] + [(f'use {i}', (0, 1), 'result') for i in range(6)])
look('classes', 'a risk without use', classes_file(5, 0, risk, use), [('risks', (5,), 'refused'), ('uses', (5,), 'refused'), ('n', (4,), 'result'), ('top', (2000,), 'result')], [(f'risk {i}', (-2,), 'refused') for i in range(6)] + [('use', (2,), 'refused')]*6)
z = [0, 300, 700, 100, 450, 900, -200, 0, 650]
look('slope', '3 by 3', slope_file(3, 3, [30_000, 20_000, 25_000], [30_000, 21_000, 26_000], z), [('H', (2, 4), 'refused'), ('W', (2, 4), 'refused'), ('east', (2, 4), 'refused'), ('south', (2, 4), 'refused'), ('rows', (2, 4), 'refused'), ('columns', (2, 4), 'refused')]
    + [(f'{n} {r}', (10_000, 40_000), 'result') for n in ('east', 'south') for r in range(3)], [(f'height {p}', (-1_000_000, 5000), 'result') for p in range(9)])
if bad: sys.exit(f'{bad} of {done} numbers have another effect')
print(f'{done} numbers have the effect that is expected')

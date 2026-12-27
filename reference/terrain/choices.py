"""How each CHOICE of the draft changes the labels of Chintamani, and how near the labels are to a change.

usage: choices.py PIXELS.json WORK_DIR
"""
import json, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import inputs, second
from published import exact


def gather(landform, maps, ground, inside):
    """One pixel for each combination of a landform and three classes, with the area of all of them."""
    key = ((landform.astype(int) * 256 + maps[0]) * 256 + maps[1]) * 256 + maps[2]
    kinds, place = np.unique(key[inside], return_inverse=True)
    n = np.bincount(np.nonzero(inside)[0] * len(kinds) + place, minlength=len(ground) * len(kinds)).reshape(-1, len(kinds))
    area = [sum(int(a) * g for a, g in zip(n[:, k], ground)) for k in range(len(kinds))]
    return [second.Pixel(int(k) >> 24, (int(k) >> 16 & 255, int(k) >> 8 & 255, int(k) & 255), a, True) for k, a in zip(kinds, area)]


def margin(shares, centres):
    """How far the shares are, in points of percent, from the nearest place with another label."""
    d = second.distances(shares, centres); best = d.index(min(d))
    return min((d[k] - d[best]) / (2 * sum((x - y) ** 2 for x, y in zip(c, centres[best])) ** .5)
               for k, c in enumerate(centres) if k != best) / 100


def main(index, work):
    fine = list(inputs.windows(index, pathlib.Path(work) / 'landform.bin', range(2017, 2026)))
    at = lambda first: {u: gather(l, maps[first - 2017:first - 2014], g, i) for u, l, maps, g, i in fine}
    late = at(2023); draft = second.DRAFT; parts = ('terrain', *second.SIDES)
    base = {u: second.watershed(p, draft) for u, p in late.items()}
    def counts(r, s):
        labels = [x[s] for x in r.values()]
        return ' '.join(f'{labels.count(k):3}' for k in range(4 if s == 'terrain' else 3))
    def line(name, r):
        moved = [sum(r[u][s] != base[u][s] for u in base) for s in parts]
        print(f'{name:46}' + ''.join(f'{m:5}' for m in moved) + '   | ' + ' | '.join(counts(r, s) for s in parts))
    print('Labels that differ from the draft: terrain, plains, slopes | watersheds with label 0 1 2 3 of the terrain | 0 1 2 of plains | of slopes')
    line('draft', base)
    R, V = second.RIDGES, second.VALLEYS
    raw = exact(work); table = json.loads((pathlib.Path(work) / 'centres.json').read_text())
    for name, change in [
            ('landform 3 a valley', {'three': V}), ('landform 9 a ridge', {'nine': R}), ('3 a valley and 9 a ridge', {'three': V, 'nine': R}),
            ('tie: the latest year', {'tie': 'latest'}), ('tie: no class', {'tie': 'none'}), ('divisor: the side alone', {'own': True}),
            ('no class in any year: left out', {'empty': 'leave'}),
            ('equal distance: the last centre', {'first': False}), ('exact centres and shares', raw),
            ('exact shares, rounded centres', {'exact': True}),
            ('more than 0 ha', {'limit': 0}), ('more than 1,000 ha', {'limit': 10 ** 11}),
            ('plains and slopes for every terrain', {'plains': range(4), 'slopes': range(4)})]:
        line(name, {u: second.watershed(p, draft._replace(**change)) for u, p in late.items()})
    for first in range(2017, 2023):
        line(f'years {first} to {first + 2}', {u: second.watershed(p, draft) for u, p in at(first).items()})
    line('one year, 2025', {u: second.watershed([p._replace(years=(p.years[2],) * 3) for p in ps], draft) for u, ps in late.items()})
    line('each pixel counts the same', {u: second.watershed(gather(l, m[6:9], [1] * len(g), i), draft._replace(limit=0)) for u, l, m, g, i in fine})

    print('\nAnother zone (labels have other meanings there): label of the plains, number of watersheds')
    for z, t in table['zones'].items():
        zone = {s: tuple(map(tuple, c['whole'])) for s, c in t.items()}
        r = {u: second.watershed(p, draft._replace(zone=zone)) for u, p in late.items()}
        labels = [x['plains'] for x in r.values()]
        print(f'  zone {z:2}', '; '.join(f'{labels.count(k)} {n}' for k, n in enumerate(t['plains']['names']) if k in labels))

    print('\nHow far the shares are from another label, in points of percent: least, and watersheds within 0.2, 1 and 5')
    for s in parts:
        centres = draft.terrain if s == 'terrain' else draft.zone[s]
        shares = {u: r[s + '_shares'] for u, r in base.items() if r[s + '_shares']}
        used = lambda v: v if s == 'terrain' else [v[i] for i in second.USED[s]]
        m = sorted((margin(used(v), centres), u) for u, v in shares.items())
        print(f'  {s:8} {m[0][0]:.4f} ({m[0][1]}), ' + ', '.join(str(sum(x < b for x, _ in m)) for b in (.2, 1, 5)), 'of', len(m))
    differ = whole = 0
    for u, l, maps, g, i in fine:
        a, b, c = maps[6:9]; own = i & (l == 5); whole += int(own.sum())
        differ += int((own & (a != b) & (b != c) & (a != c)).sum())
    print(f'\nThree different classes in three years: {differ} of {whole} pixels of plains ({100 * differ / whole:.1f}%)')
    from fractions import Fraction
    worst = min(abs(Fraction(x) * 10_000 % 1 - Fraction(1, 2)) for t in [table['terrain'], *(c for z in table['zones'].values() for c in z.values())]
                for v in t['exact'] for x in v)
    print(f'No centre of any zone is nearer than {float(worst):.4f} hundredths of a percent to where rounding turns')


if __name__ == '__main__': main(*sys.argv[1:])

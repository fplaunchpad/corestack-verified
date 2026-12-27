"""How much of the change rests on ties between three years, and on the choice of years?

usage: choices.py RASTER_DIR LAYER_ZIP
Areas are hectares on the sphere, as in the published layers. A pixel in two watersheds counts twice.
"""
import itertools, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import second
maps, at = second.load(sys.argv[1], range(2017, 2026))
times = np.zeros(maps[2017].shape, np.uint8)
for _, where, own in second.zones(sys.argv[2], at, times.shape): times[where] += own
inside = times > 0
n = times[inside].astype(np.int64)
ha = np.repeat(second.row_areas(at.f, -at.e, at.a, times.shape[0])[0] / 1e8, inside.sum(1)) * n
year = {y: m[inside] for y, m in maps.items()}
three = {y: second.triples([year[y], year[y + 1], year[y + 2]]) for y in range(2017, 2024)}
before, after = three[2017], three[2023]
print(f'{n.sum()} pixels, {ha.sum():.1f} ha\n')
def show(mask): return f'{n[mask].sum():9} {ha[mask].sum():9.1f}'
changed = {t: np.isin(np.arange(16), second.TOTAL[t]) for t in second.THEMES}

print('1. Ties, 2017-19 against 2023-25. Pixels and hectares.')
print(f'{"":14}{"tie before":>19} {"tie after":>19} {"tie in either":>19} {"change on a tie":>19}   share of the change')
code, tied = {}, {}
for t in second.THEMES:
    tie = second.vote_table(t)[1]; b, a = tie[before], tie[after]
    code[t] = second.codes(t, before, after); tied[t] = b | a
    here = changed[t][code[t]]
    print(f'{t:14}{show(b)} {show(a)} {show(tied[t])} {show(here & tied[t])} {ha[here & tied[t]].sum() / ha[here].sum():9.1%}')

print('\n2. Total change in ha when a tie is given to another group, and difference from the smallest number')
rules = 'unknown', 'latest', 'largest'
print(f'{"":14}{"smallest":>10}' + ''.join(f'{r:>10}{"":8}' for r in rules))
for t in second.THEMES:
    base = ha[changed[t][code[t]]].sum(); line = f'{t:14}{base:10.1f}'
    for r in rules:
        x = ha[changed[t][second.codes(t, before, after, r)]].sum(); line += f'{x:10.1f} {x / base - 1:+7.1%}'
    print(line)

print('\n3. Ties of crops once, twice and three times a year (the vote gives once), CropIntensity')
g = np.array(second.groups('CropIntensity'))
spread = np.array([sorted(g[list(x)]) == [5, 6, 7] for x in itertools.product(range(14), repeat=3)])
print(f'before {show(spread[before])}   after {show(spread[after])}')

print('\n4. Pixels that two themes give to land with no class in common (each such pair involves a tie)')
names = [t for t in second.THEMES if t != 'Afforestation']          # shares its groups with Deforestation
def land(t):
    """For each triple, the classes of the chosen group as a set of bits."""
    bits = np.array([0] + [sum(1 << k for k in kinds) for kinds in second.THEMES[t][0]])
    return bits[second.vote_table(t)[0]]
bits = {t: land(t) for t in names}
for word, x in (('before', before), ('after', after)):
    any_ = np.zeros(14 ** 3, bool)
    for s, t in itertools.combinations(names, 2):
        d = (bits[s] & bits[t]) == 0; d[(bits[s] == 0) | (bits[t] == 0)] = False; any_ |= d
        print(f'{word:7}{s:14}{t:14}{show(d[x])}')
    print(f'{word:7}{"at least one pair":28}{show(any_[x])}')
    if word == 'before': first = any_[x]
print(f'either {"at least one pair":28}{show(first | any_[after])}')
lost = {t: changed[t][code[t]] for t in names}
print('counted as change by two themes that start from different land:')
for s, t in (('Degradation', 'Deforestation'), ('Degradation', 'ShrubChange'), ('Deforestation', 'ShrubChange')):
    print(f'       {s:14}{t:14}{show(lost[s] & lost[t])}')

print('\n5. Total change in ha for other years, difference from 2017-19 against 2023-25,')
print('   and the share of the pixels of the first line, by area, that still count as change')
cases = [('2017-19 2023-25', before, after), ('2018-20 2023-25', three[2018], after),
         ('2017-19 2022-24', before, three[2022]), ('2018-20 2022-24', three[2018], three[2022])]
alone = {y: second.triples([year[y]] * 3) for y in (2017, 2018, 2019, 2023, 2024, 2025)}
cases += [(f'{a} {b}', alone[a], alone[b]) for a in (2017, 2018, 2019) for b in (2023, 2024, 2025)]
print(f'{"":16}' + ''.join(f'{t:>24}' for t in second.THEMES))
base = {t: changed[t][code[t]] for t in second.THEMES}
seen = {t: [] for t in second.THEMES}
for word, x, y in cases:
    line = f'{word:16}'
    for t in second.THEMES:
        here = changed[t][second.codes(t, x, y)]; total = ha[here].sum(); one = ha[base[t]].sum()
        if len(word) < 12: seen[t].append(total)
        line += f'{total:10.0f} {total / one - 1:+7.0%} {ha[here & base[t]].sum() / one:5.0%}'
    print(line)
print('single years, largest over smallest: ' + ', '.join(f'{t} {max(v) / min(v):.2f}' for t, v in seen.items()))

"""Plants one mistake at a time in a copy of rule_1.py or rule_2.py, and says which test sees it.

    breaks.py [SEED] [COUNT]

The copies are in memory only. For each mistake: how many worked examples of the words, other
sentences of the words and checks by hand of examples.py differ, and in how many of the made-up
cases (COUNT of each kind) the answer is another one.
"""
import contextlib
import io
import sys
import types
from pathlib import Path

HERE = Path(__file__).resolve().parent
NAMES = 'rule_1', 'rule_2', 'made_up', 'examples'     # each after those that it needs
TEXT = {name: (HERE / f'{name}.py').read_text() for name in NAMES}

BREAKS = [
    ('rule_1', 'a half goes down', 'return floor(v + Fraction(1, 2))', 'return ceil(v - Fraction(1, 2))'),
    ('rule_1', 'in the outline: the east side is in, not the west', 'count += there > x', 'count += there >= x'),
    ('rule_1', 'in the outline: an odd number of parts', 'return any(in_part(x, y, part) for part in outline)',
     'return sum(in_part(x, y, part) for part in outline) % 2 == 1'),
    ('rule_1', 'streams: lengths rounded down', '(isqrt(floor(4 * v)) + 1) // 2', 'isqrt(floor(v))'),
    ('rule_1', 'streams: the middle of an edge speaks for all of it', 'cuts = sorted(s for s in cuts if 0 <= s <= 1)', 'cuts = [Fraction(0), Fraction(1)]'),
    ('rule_1', 'streams: a line is joined at its end to its start', 'zip(part, part[1:])', 'zip(part, part[1:] + part[:1])'),
    ('rule_1', 'streams: the weighted density adds rounded orders', 'weighted=nearest(sum(of_order))', 'weighted=sum(nearest(v) for v in of_order)'),
    ('rule_1', 'streams: Times before Corner', "    corners = corners_of(outline) + [corner for _, parts",
     "    refuse_unless(times in (1, 100), 'Times')\n    corners = corners_of(outline) + [corner for _, parts"),
    ('rule_1', 'pixels: an edge on the side of a pixel touches it', 'if not low < start < high:', 'if not low <= start <= high:'),
    ('rule_1', 'pixels: an edge counts beyond its ends', 'return after < before and after < 1 and before > 0', 'return after < before'),
    ('rule_1', 'pixels: the last outline that has a value', 'row.append(taken[-1] if taken else None)',
     'row.append(([None] + [v for v in taken if v is not None])[-1])'),
    ('rule_1', 'rock: fit 0 is not out', 'if fit > 0:\n', 'if fit + same_age > 0:\n'),
    ('rule_1', 'rock: `open` for any tie', 'open=any(c != classes[first] for c in classes.values())', 'open=len(classes) > 1'),
    ('rule_1', 'rock: factor 1,500 is class 1', 'factor <= 1500', 'factor < 1500'),
    ('rule_1', 'rock: capitals are not made small', "    text = made_small(text)\n    for c in CUTS", "    for c in CUTS"),
    ('rule_1', 'potential: own limits also from outside the region', 'if region and density is not None]', 'if density is not None]'),
    ('rule_1', 'potential: a lineament counts without the others', 'elif density is None or lineament is None or rock is None:',
     'elif lineament != 1 and (density is None or lineament is None or rock is None):'),
    ('rule_1', 'clart: 25% exactly is not 4', '16 * T >= Tm:', '16 * T > Tm:'),
    ('rule_1', 'clart: flat land everywhere is 4', 'elif Tm > 0 and 16', 'elif 16'),
    ('rule_1', 'clart: Tm only from pixels with a potential', 'for region, _, T in pixels if region and T is not None',
     'for region, k, T in pixels if region and k and T is not None'),
    ('rule_1', 'squares: one neighbour, twice the distance', 'return Fraction(10 * (own - before), distance)', 'return Fraction(10 * (own - before), 2 * distance)'),
    ('rule_1', 'yields: the place is counted from 0', 'enumerate(texts, 1)', 'enumerate(texts)'),
    ('rule_1', 'streams: Order before Times', "    refuse_unless(times in (1, 100), 'Times')\n    refuse_unless(all(whole(order, -1_000_000, 1_000_000) for order, _ in lines), 'Order')\n",
     "    refuse_unless(all(whole(order, -1_000_000, 1_000_000) for order, _ in lines), 'Order')\n    refuse_unless(times in (1, 100), 'Times')\n"),
    ('rule_1', 'streams: an order of 1,000,000 is refused', 'whole(order, -1_000_000, 1_000_000)', 'whole(order, -999_999, 999_999)'),
    ('rule_1', 'streams: corners are not counted for Long', ' + sum(len(ring) for part in outline for ring in part)', ''),
    ('rule_1', 'texts: 10,000 characters are too long', 'len(text) <= LONGEST_TEXT', 'len(text) < LONGEST_TEXT'),
    ('rule_1', 'rock: a number that no aquifer has is refused', 'whole(number, -1_000_000, 1_000_000)', 'whole(number, 1, len(aquifers))'),
    ('rule_1', 'rock: Factor before May', "    refuse_unless(all(whole(number,", "    refuse_unless(all(factor is None or whole(factor, 0, 10_000) for *_, factor in aquifers), 'Factor')\n    refuse_unless(all(whole(number,"),
    ('rule_1', 'potential: densities are checked in the region only', "for _, density, _, _ in pixels), 'Density')", "for region, density, _, _ in pixels if region), 'Density')"),
    ('rule_1', 'potential: Limits before Bounds', "        refuse_unless(whole(lo,", "        refuse_unless(lo <= hi, 'Limits')\n        refuse_unless(whole(lo,"),
    ('rule_1', 'clart: no limit for the denominator', ' and Fraction(T).denominator <= 16 * 10**24', ''),
    ('rule_1', 'clart: a T of 242,000,000 is refused', '0 <= T <= 242_000_000', '0 <= T < 242_000_000'),
    ('rule_1', 'yields: the length is taken without the blanks', 'all(map(short_enough, texts))', "all(text is None or short_enough(text.strip(' ')) for text in texts)"),
    ('rule_2', 'soil: Value before Size', "    names_given(maps, *SOIL_MEANS, *SOIL_CLASSES)\n", "    names_given(maps, *SOIL_MEANS, *SOIL_CLASSES)\n    refuse_unless(all(v is None or whole(v, -largest_of(name), largest_of(name)) for name in maps for v in maps[name]), 'Value')\n"),
    ('rule_2', 'profile: Variable before Long', "    refuse_unless(len(text) <= 10_000, 'Long')\n", "    refuse_unless(variable in tables, 'Variable')\n    refuse_unless(len(text) <= 10_000, 'Long')\n"),
    ('rule_2', 'aspect: uphill', 'return direction_of', None),
    ('rule_2', 'aspect: sectors by 26.6 degrees', '(a + b)**2 < 2 * b**2', '2 * a < b'),
    ('rule_2', 'aspect: 360,000 is given', 'return sector, first % 360_000,', 'return sector, first,'),
    ('rule_2', 'percentile: over m and not m - 1', '(len(v) - 1) * p, 100', 'min(len(v) * p, 100 * len(v) - 100), 100'),
    ('rule_2', 'figures: the mean without weights', 'sum(v * w for v, w in known), 100 * K', 'sum(v for v, w in known), 100 * len(known)'),
    ('rule_2', 'class: a tie goes to the highest code', 'return min(winners) if min(winners) in table', 'return max(winners) if max(winners) in table'),
    ('rule_2', 'class: `before` and `after` exchanged', "if listed == 'before':", "if listed == 'after':"),
    ('rule_2', 'soil: 0 is a drained class for all `drains`', "if name == 'drainage' and drains == 'from0'", "if name == 'drainage'"),
    ('rule_2', 'site: flat pixels count as north', 'for sector, w in known if sector == k)', 'for sector, w in known if (0 if sector == FLAT else sector) == k)'),
    ('rule_2', 'site: a distance is rounded down', 'nearest(Fraction(smallest, 1000))', 'smallest // 1000'),
    ('rule_2', 'profile: the place counts empty pieces', 'enumerate(names, 1):\n', 'enumerate(pieces, 1):\n        if not name:\n            continue\n'),
]


def planted(name, old, new):
    if new is None:                       # both signs of the direction
        old, new = 'answer[-1].append(direction_of(X, -to_south))', 'answer[-1].append(direction_of(-X, to_south))'
    assert TEXT[name].count(old) == 1, (name, old)
    return TEXT[name].replace(old, new)


def load(**changed):
    """The four files as modules, some of them with another text."""
    for name in NAMES:
        module = sys.modules[name] = types.ModuleType(name)
        module.__file__ = str(HERE / f'{name}.py')
        if name == 'examples':
            with contextlib.redirect_stdout(io.StringIO()):
                try:
                    exec(compile(changed.get(name, TEXT[name]), name, 'exec'), module.__dict__)
                except Exception as e:
                    module.stopped = type(e).__name__
        else:
            exec(compile(changed.get(name, TEXT[name]), name, 'exec'), module.__dict__)
    return {name: sys.modules[name] for name in NAMES}


def answer_of(modules, kind, case):
    answer = next(answer for k, _, answer, _, _ in modules['made_up'].KINDS if k == kind)
    try:
        return answer(**case)
    except modules['rule_1'].Refused as e:
        return {'refused': str(e), 'place': e.place}
    except Exception as e:                # the mistake made the program fail
        return type(e).__name__


def main():
    seed, count = (int(sys.argv[k]) if len(sys.argv) > k else usual for k, usual in ((1, 1), (2, 200)))
    good = load()
    assert not any(bad for _, bad in good['examples'].tally.values())
    made = list(good['made_up'].cases(seed, count))
    print('examples  sentences  by hand  made up   the mistake')
    unseen = []
    for name, what, old, new in BREAKS:
        broken = load(**{name: planted(name, old, new)})
        tally = broken['examples'].tally
        differ = [kind for kind, case, got in made if answer_of(broken, kind, case) != got]
        counts = [tally[k][1] for k in ('example', 'text', 'own')]
        stopped = getattr(broken['examples'], 'stopped', None)
        print(f'{counts[0]:8}  {counts[1]:9}  {counts[2]:7}  {len(differ):7}   {what}' + (f'  (examples.py stops: {stopped})' if stopped else ''))
        if not any(counts) and not stopped or not differ:
            unseen.append(what)
    print(f'{len(BREAKS)} mistakes, of {len(made)} made-up cases. Missed by one of the two files: {unseen or "none"}')


if __name__ == '__main__':
    main()

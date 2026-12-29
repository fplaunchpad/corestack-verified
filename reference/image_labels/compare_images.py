"""Compares the figures and votes of from_images.py with those of reference/images, which
follows rule_1.md, on made-up questions.

    python compare_images.py [SEED [COUNT]]

The year from July 2199 is left out: its windows end after the last day of rule_1.md.
"""
import sys
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

from made_up_images import questions

spec = spec_from_file_location('images', Path(__file__).parent.parent / 'images' / 'images.py')
images = module_from_spec(spec)
spec.loader.exec_module(images)


def frequent(pairs, window, zone):
    return images.most_frequent_class(pairs, *window, zone, 'low')


def largest(q, window, p, q_band):
    """The scenes that count are chosen here, as `reference/images` has no clouds."""
    values = []
    for time, share, qa60, *bands in q['scenes']:
        if images.is_in(time, *window, q['zone']) and share is not None and share < q['cloud']:
            seen = qa60 is not None and not qa60 & (1 << 10 | 1 << 11)
            values.append(images.difference(bands[p], bands[q_band], 'zero') if seen else None)
    return images.figure(values, 'largest', images.NO_LIMIT, 'none', 'none', 'none', 1, 1)['value']


def figures(kind, q):
    """In the order of the answer."""
    y, zone = q['y'], q['zone']
    first, end = images.windows(('year', y), zone)[0]
    if kind == 'trees':
        return [frequent(q['classes'], (first, end), zone)['class']]
    year = first, end - 1
    wet = largest(q, year, 0, 2)
    if kind == 'label':
        return [frequent(q['classes'], year, zone)['class'], wet, largest(q, year, 2, 1)]
    months = [(low, high - 1) for low, high in images.windows(('months', y, 7, 12), zone)]
    radar = [[time, None if vv is None else int(vv <= -16_000_001)] for time, vv in q['radar']]
    votes = [frequent(radar, month, zone)['class'] for month in months[:4]]
    for month in months[4:]:
        found = frequent(q['classes'], month, zone)
        votes.append({0: int(found['class'] == 0), 1: 0, 2: None}[found['reason']])
    return [votes, wet]


def main():
    seed, count = (sys.argv[1:] + ['1', '2000'][len(sys.argv) - 1:])[:2]
    for kind in ('label', 'water', 'trees'):
        compared = 0
        for q, got, _ in questions(kind, seed, int(count)):
            if 'refused' in got or q['y'] == 2199:
                continue
            expected = figures(kind, q)
            if list(got.values())[:len(expected)] != expected:
                sys.exit(f'{kind}: reference/images gives {expected}, and the answer is {got}, for {q}')
            compared += 1
        print(f'{kind}: {compared:,} questions agree')


if __name__ == '__main__':
    main()

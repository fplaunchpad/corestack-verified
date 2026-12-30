"""Faults planted in copies of repaired_outlines.py, and how many of the made-up questions find each. planted.py [SEED [COUNT]].
The variable POOL is the number of processes, 1 without it.
A fault is a piece of the text of the program and what stands in its place. The copies are never written to a file."""
import multiprocessing
import os
import sys

import made_up

HERE = os.path.dirname(os.path.abspath(__file__))
SOURCE = open(os.path.join(HERE, 'repaired_outlines.py')).read()

BORDER = "border.append((a, b) if left else (b, a))"
SIDE = "return sum((1 if n == 0 else -1) * direction * t for part"
ROUND = "return any(its and its[0] != 0 and not any(its[1:]) for its in turns)"

# name, then pairs of old and new text
FAULTS = [
    ('level edges are left out', BORDER, "a[1] == b[1] or " + BORDER),
    ('upright edges are left out', BORDER, "a[0] == b[0] or " + BORDER),
    ('the shape lies to the right of the edges', BORDER, BORDER.replace('if left', 'if right')),
    ('level edges run the other way', "else (2, -2)", "else (-2, 2)"),
    ('every edge runs from its lower end', BORDER, "border.append((a, b))"),
    ('lines with the shape on both sides are edges', "        if left != right:\n", "        if left or right:\n"),
    ('`round` is taken as `odd`', "    if fill == 'odd':", "    if fill in ('odd', 'round'):"),
    ('`side` is taken as `odd`', "    if fill == 'odd':", "    if fill in ('odd', 'side'):"),
    ('`side` is taken as `round`', "    if fill == 'round':", "    if fill in ('side', 'round'):"),
    ('`round` asks whether the turns of the outer ring are odd', ROUND, ROUND.replace('its[0] != 0', 'its[0] % 2')),
    ('`round` asks for turns above 0', ROUND, ROUND.replace('its[0] != 0', 'its[0] > 0')),
    ('`round` adds up the turns of the holes', ROUND, ROUND.replace('not any(its[1:])', 'not sum(its[1:])')),
    ('`round` leaves the holes out', ROUND, ROUND.replace(' and not any(its[1:])', '')),
    ('`side` leaves the direction out', SIDE, SIDE.replace('direction * t', 't')),
    ('`side` adds the holes', SIDE, SIDE.replace('(1 if n == 0 else -1) * ', '')),
    ('`side` looks at each part alone', "    return sum((1 if n == 0 else -1) * direction * t for part, its in zip(outline, turns) for n, (direction, t) in enumerate(zip(part, its))) >= 1", "    return any(sum((1 if n == 0 else -1) * direction * t for n, (direction, t) in enumerate(zip(part, its))) >= 1 for part, its in zip(outline, turns))"),
    ('`side` takes a sum that is not 0', "in enumerate(zip(part, its))) >= 1", "in enumerate(zip(part, its))) != 0"),
    ('`side` takes a sum of 1 only', "in enumerate(zip(part, its))) >= 1", "in enumerate(zip(part, its))) == 1"),
    ('`odd` counts all parts together', "return any(sum(its) % 2 for its in turns)", "return sum(map(sum, turns)) % 2 == 1"),
    ('`odd` looks at the outer rings alone', "return any(sum(its) % 2 for its in turns)", "return any(sum(its[:1]) % 2 for its in turns)"),
    ('the lines are not cut where they cross', "            elif s * t <= 0:\n", "            elif s * t == 0:\n"),
    ('the lines are not cut where a corner lies on them', "            elif s * t <= 0:\n", "            elif s * t < 0:\n"),
    ('the lines are not cut where others lie on them', "            if s == t == 0:\n                cuts |=", "            if s == t == 0:\n                set() |"),
    ('lines on one another count for each', "pieces = set()\n", "pieces = []\n", "pieces |= {(min(pair, key=low), max(pair, key=low)) for pair in zip(ends, ends[1:])}", "pieces += [(min(pair, key=low), max(pair, key=low)) for pair in zip(ends, ends[1:])]"),
    ('the corners are floating numbers', "ends = [(a[0] + k * ux, a[1] + k * uy) for k in cuts]", "ends = [(Fraction(float(a[0] + k * ux)), Fraction(float(a[1] + k * uy))) for k in cuts]"),
    ('the corners are rounded to units', "    return [[v.numerator, v.denominator] for v in corner]", "    return [[round(v), 1] for v in corner]"),
    ('the fractions are not in lowest terms', "[[v.numerator, v.denominator] for v in corner]", "[[v.numerator * (1 + (v.denominator > 1)), v.denominator * (1 + (v.denominator > 1))] for v in corner]"),
    ('pieces in one line are not joined', "        if len(begins[p]) != 1 or len(ends[p]) != 1:\n            return False\n", "        return False\n"),
    ('pieces of one line stay apart where another line only touches them', "        cuts = sorted(k for k in cuts if 0 <= k <= 1)\n", "        cuts = sorted(k for k in cuts if 0 <= k <= 1)\n        touched.update((a[0] + k * ux, a[1] + k * uy) for k in cuts)\n", "        if len(begins[p]) != 1 or", "        if p in touched and p[0] != int(p[0]) or len(begins[p]) != 1 or", "def direction_of", "touched = set()\n\n\ndef direction_of"),
    ('only two pieces are joined', "        while straight(b):\n", "        if straight(b):\n"),
    ('the edges are in the order of the longitude', '    return corner[1], corner[0]\n', '    return corner[0], corner[1]\n'),
    ('the edges are in the order of their first corners only', "key=lambda edge: (low(edge[0]), low(edge[1])))", "key=lambda edge: (low(edge[0]), [-v for v in low(edge[1])]))"),
    ('`M` has the reason 2', "[1 if outline is None else", "[2 if outline is None else"),
    ('an outline without an edge has the reason 0', "0 if edges else 2,", "0,"),
    ('an outline without an edge remains', "if reason == 0]", "if reason != 1]"),
    ('the outlines are counted from 0', "enumerate(lines, 1) if", "enumerate(lines) if"),
    ('those that remain are counted alone', "[n for n, (reason, _) in enumerate(lines, 1) if reason == 0]", "[*range(1, sum(reason == 0 for reason, _ in lines) + 1)]"),
    ('`fill` is not looked at', "    need('Argument', fill in ('odd', 'round', 'side'))\n", ""),
    ('the corners are not looked at', "    need_corners(there)\n", ""),
    ('Range is asked before Argument', "    need('Argument', fill in", "    need_corners([outline for outline in outlines if outline is not None])\n    need('Argument', fill in"),
]


def program(changes):
    text = SOURCE
    for old, new in zip(changes[::2], changes[1::2]):
        if text.count(old) != 1:
            sys.exit(f'{text.count(old)} places for {old!r}')
        text = text.replace(old, new)
    space = {'__name__': 'planted', '__file__': os.path.join(HERE, 'repaired_outlines.py')}
    exec(compile(text, 'planted', 'exec'), space)
    return space['answer']


def found_by(answer, questions):
    found = 0
    for q, wanted in questions:
        try:
            found += answer(q) != wanted
        except (ArithmeticError, AttributeError, KeyError, IndexError, TypeError, ValueError):
            found += 1
    return found


def one(i):
    return found_by(shared['answers'][i], shared['questions'])


# what the processes share: they are copies of this one, made after it is filled
shared = {}


def main():
    seed, count = (sys.argv[1:] + ['1', '2000'][len(sys.argv) - 1:])[:2]
    faults = [(name, program(changes)) for name, *changes in FAULTS]
    questions = [(q, wanted) for q, _, wanted in made_up.made(seed, int(count))]
    shared.update(answers=[answer for _, answer in faults], questions=questions)
    few = 0
    with multiprocessing.get_context('fork').Pool(int(os.environ.get('POOL', '1'))) as pool:
        for (name, _), found in zip(faults, pool.imap(one, range(len(faults)))):
            few += found < 20
            print(f'{found:6}  {name}' + ('  TOO FEW' if found < 20 else ''), flush=True)
    print(f'{len(faults)} faults, {few} found by fewer than 20 questions')
    if few:
        sys.exit(1)


if __name__ == '__main__':
    main()

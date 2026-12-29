"""Changes each number of some questions alone, to many other values, and lists those that never lead to another answer: effects.py PROGRAM
A proof cannot show that an input was forgotten in every statement; this can. A refusal and "no question" are no other answers. The numbers that say how
long a list is have no other value that is accepted, so these have only to be refused. Each question lists the other numbers that do not show, and why the
rule wants that. The list has to be this one exactly."""
import pathlib, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ask import HUN, ask, box, numbers, packed
class C(int):
    """A number that is no size and no kind of a thing: a choice, a number, a corner, a letter or a class."""
def marked(section, *choices, asked=(), one=(), two=()):
    def row(r): return [C(ord(c) if isinstance(c, str) else c) for c in r]
    def place(p): return p if p is None else tuple(map(C, p)) if isinstance(p, tuple) else [[[tuple(map(C, c)) for c in ring] for ring in part] for part in p]
    def lines(l): return [(n if n is None else C(n), [row(r) for r in rows], place(p)) for n, rows, p in l]
    return numbers(section, *map(C, choices), asked=[row(r) for r in asked], one=lines(one), two=lines(two))
def cases():
    """name, the numbers, and a function that says of a place in them why it has no effect, or None."""
    a = ['a', 'b', 'c']; far = box(50, 0, 60, 10); w = [(3, [], box(5, 0, 15, 10)), (7, [], box(-8, 0, 2, 10)), (9, [], box(10, 10, 12, 12))]; v = [w[1], w[0], (9, [], box(3, 3, 5, 5))]
    yield 'tehsil', marked(3, 0, 200_000, asked=a, one=[(None, a, box(0, 0, 10, 10)), (None, ['a', 'x', 'c'], box(10, 0, 20, 10))], two=w)
    yield 'features, largest', marked(4, 0, one=v, two=[(None, [], box(1, 1, 9, 9)), (None, [], (4 * HUN, 4 * HUN))]); yield 'features, first', marked(4, 1, one=v, two=[(None, [], box(1, 1, 9, 9)), (None, [], (4 * HUN, 4 * HUN))])
    yield 'works', marked(5, one=[(None, [], box(0, 0, 10, 10))], two=[(None, [], (HUN, HUN)), (None, [], (20 * HUN, 5 * HUN))])
    yield 'villages', marked(6, one=[(3, [], box(0, 0, 10, 10)), (4, [], box(5, 0, 15, 10)), (None, [], box(20, 0, 30, 10))], two=[(1, ['f'], (7 * HUN, HUN)), (2, [' '], (HUN, HUN)), (5, ['g'], (25 * HUN, HUN))])
    yield 'the point', marked(7, one=[(None, [], [[[(0, 0), (10 * HUN, HUN), (11 * HUN, 9 * HUN), (HUN, 12 * HUN)]]])])
    yield 'distances', marked(8, 2, one=[(None, [], (HUN, 2 * HUN))], two=[(1, [], (3 * HUN, 2 * HUN)), (1, [], (HUN, 5 * HUN)), (2, [], (0, 0))])
    yield 'groups', marked(9, 0, 1, 3, one=[(5, [], None), (None, [], None), (6, [], None)], two=[(None, [[1, 2]], None), (None, [[3, 1]], None), (None, [[2, 3]], None)])
NO_EFFECT = {
    'tehsil': {'the outline of a line that is not found': range(44, 52), 'an outline that shares too little, whatever one of its numbers is': range(90, 98)},
    'features, largest': {'corners outside the feature, whose sides stay outside': (14, 20)},
    'features, first': {'the number of a watershed that stands behind another one': (22,), 'corners of it, which it touches in any case': (31, 33)},
    'works': {'a corner whose sides stay away from the works': (17,), 'the latitude of a work that is far in the east': (30,)},
    'villages': {'corners whose sides stay away from the facilities': (32, 33, 46, 48)},
    'distances': {'a facility that is farther in any case': (19, 22)}}
# Places that are an exception: the file of the point is a question of section 5 too, and K has to be the number of distances.
EXCEPT = {'the point': {0}, 'groups': {3}}
def values(v): return dict.fromkeys(x for x in (0, 1, 2, 3, 4, 5, 6, 8, 10, -1, v - 1, v + 1, v + 2, v - HUN, v + HUN, v + 3 * HUN, v - 3 * HUN, v + 9 * HUN, v - 9 * HUN, v + 30 * HUN, v - 30 * HUN, 97, 98, 99, 65, 32, 100_000, 300_000, 900_000, 7 * HUN, 5 * HUN, HUN // 2) if x != v)
if __name__ == '__main__':
    bad = done = 0
    with tempfile.TemporaryDirectory(prefix='places-') as t:
        for name, l in cases():
            base = ask(sys.argv[1], packed(l), t)
            if not base.startswith('0\n'): bad += 1; print('WRONG', name, base)
            silent = []; sizes = []
            for i, v in enumerate(l):
                got = {ask(sys.argv[1], packed(l[:i] + [x] + l[i + 1:]), t) for x in values(v)}; done += 1
                if all(not g.startswith('0\n') for g in got): sizes.append(i)
                elif not any(g.startswith('0\n') and g != base for g in got): silent.append(i)
            want = [i for i, v in enumerate(l) if isinstance(v, C) == (i in EXCEPT.get(name, ()))], sorted(i for p in NO_EFFECT.get(name, {}).values() for i in p)
            if (sizes, silent) != want: bad += 1; print('WRONG', name, 'only refused', sizes, 'and not', want[0], 'without an effect', silent, 'and not', want[1])
    print(f'{done} numbers of {len(list(cases()))} questions, {bad} questions not as listed'); sys.exit(bad > 0)

"""Questions with known answers, given to the built program: examples.py PROGRAM
First the examples 12 to 20 of rule_8.md, whose answers stand in the rule. Then answers worked out from the words, at the ends of each range and at each limit. Then
questions made by chance and lines with one word changed, against model.py."""
import itertools, pathlib, random, subprocess, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import model
from model import line, text
G = 10 ** 9; DAY = 43_200_000; T0 = 10 ** 12
asked = []  # group, name, line, answer
def add(group, name, words, answer): asked.append((group, name, words if isinstance(words, str) else text(words), answer if isinstance(answer, str) else text(answer)))
# The names of the features 0 to 25 as section 3 of the rule lists them. model.py has a list of its own.
NAMES = ['MSAVI', 'NDMI', 'NDVI', 'NDWI', 'SAVI', 'NDBI', 'NDIIB7', 'Albedo', 'LST', 'Rainf_tavg', 'RootMoist_inst', 'SoilMoi0_10cm_inst', 'CanopInt_inst', 'AvgSurfT_inst', 'Qair_f_inst', 'Wind_f_inst', 'Psurf_f_inst',
         'SoilTMP0_10cm_inst', 'Qsb_acc', 'Swnet_tavg', 'Lwnet_tavg', 'Qg_tavg', 'Qh_tavg', 'Qle_tavg', 'SWdown_f_tavg', 'Tair_f_inst']
doubts = []  # what model.py says else than the hand does, beside the answers
def cells(last, first=(0, 0, 0, 0)): return [list(first)] + [[0] * 4 for _ in range(15)] + [list(last)]
def u(*l): return [None if v is None else round(v * G) for v in l]
PIXEL = [2, 2, 1000, 1000, 2000, 1000, 3000, 2000, 1000, 40000]
A = [(2, G // 2, 1, 2), 30_000_000, 50_000_000]; B = [(8, 285_720_800_000, 1, 2), 20_000_000, 40_000_000]
def q(**more):
    base = dict(leave=0, a=1, b=10 ** 4, time=T0, place=[0, 4, 0, 4], zones=[7], images=[(T0, cells(u(290, 300, 310, 320)))], forests=[(7, [A, B])], pixels=[PIXEL]); assert set(more) <= set(base); return base | more
def at(feature, limit): return [(7, [[(feature, limit, 1, 2), 1_000_000, 2_000_000]])]     # leaves 1 and 2: 100 when at most, 200 when above
def bands(**more): p = dict(zip(('x', 'y', 'b1', 'b2', 'b3', 'b4', 'b5', 'b6', 'b7', 't'), PIXEL)); assert set(more) <= set(p); return [list((p | more).values())]
def said(name, words, *answer): add('rule', name, line(words), [0, *answer] if len(answer) > 1 else [answer[0]])

def of_rule():
    lower = lambda t: [(t[0][0], t[0][1] - 1, 1, 2), *t[1:]]
    said('12', q(), 2500, 0, 7); said('12, A lower', q(forests=[(7, [lower(A), B])]), 3500, 0, 7); said('12, B lower', q(forests=[(7, [A, lower(B)])]), 3500, 0, 7)
    for f, limit in ((1, G // 5), (3, -G // 5), (5, -G // 5), (6, G // 2)): said(f'13, feature {f}', q(forests=at(f, limit)), 100, 0, 7); said(f'13, feature {f}, lower', q(forests=at(f, limit - 1)), 200, 0, 7)
    said('13, feature 4', q(forests=at(4, 749_906_261)), 200, 0, 7); said('13, feature 4, not above', q(forests=at(4, 749_906_262)), 100, 0, 7)
    said('13, feature 7', q(forests=at(7, 1_508_840_551_181)), 200, 0, 7); said('13, feature 7, not above', q(forests=at(7, 1_508_840_551_182)), 100, 0, 7)
    for p, v in ((dict(b4=21, b5=10), -G), (dict(b4=10, b5=10), 0), (dict(b4=0, b5=10), G)): said(f'14, {p}', q(pixels=bands(**p), forests=at(0, v)), 100, 0, 7); said(f'14, {p}, lower', q(pixels=bands(**p), forests=at(0, v - 1)), 200, 0, 7)
    for f, p in ((2, dict(b4=0, b5=0)), (1, dict(b5=0, b6=0)), (3, dict(b3=0, b5=0)), (5, dict(b5=0, b6=0)), (6, dict(b5=0, b7=0))): said(f'14, 0 : 0 in feature {f}', q(pixels=bands(**p), forests=at(f, 0)), 100, 0, 7); said(f'14, 0 : 0 in feature {f}, lower', q(pixels=bands(**p), forests=at(f, -1)), 200, 0, 7)
    for p, v in ((bands(), 305), (bands(x=1, y=0), 293)): said(f'15, {v}', q(pixels=p, forests=at(25, v * G)), 100, 0, 7); said(f'15, {v - 1}', q(pixels=p, forests=at(25, (v - 1) * G)), 200, 0, 7)
    same = lambda *l: [(t, cells(u(*[v] * 4))) for t, v in l]
    day = same((T0 - DAY, 300), (T0, 310), (T0 + DAY, 900)); said('16', q(images=day, forests=at(25, 305 * G)), 100, 0, 7); said('16, lower', q(images=day, forests=at(25, 305 * G - 1)), 200, 0, 7)
    said('16, none', q(images=same((T0 - DAY - 1, 300), (T0 + DAY, 300))), None, 4, 7); said('16, the last millisecond', q(images=same((T0 + DAY - 1, 300))), 2500, 0, 7)
    gap = [(T0, cells(u(None, 300, 310, 320)))]
    said('17', q(images=gap), None, 5, 7); said('17, leave', q(images=gap, leave=1, forests=at(25, 310 * G)), 100, 0, 7); said('17, leave, lower', q(images=gap, leave=1, forests=at(25, 310 * G - 1)), 200, 0, 7)
    said('17, at the right', q(images=gap, pixels=bands(x=4, y=1)), 2500, 0, 7); said('17, an image without a number', q(images=[(T0, [[None] * 4] * 17)]), None, 5, 7); said('17, four times M', q(images=[(T0, cells([None] * 4))], leave=1), None, 5, 7)
    two = [(T0 - 1, cells(u(None, 300, 300, 300))), (T0, cells(u(308, 300, 300, 300)))]; said('17, two images', q(images=two, forests=at(25, 302 * G)), 100, 0, 7); said('17, two images, lower', q(images=two, forests=at(25, 302 * G - 1)), 200, 0, 7)
    both = [(7, [A]), (4, [B])]; said('18', q(zones=[7, 4], forests=both), 3000, 0, 7); said('18, turned', q(zones=[4, 7], forests=both), 2000, 0, 4); said('18, zone 1', q(zones=[1, 7], forests=both), None, 2, 1); said('18, no zone', q(zones=[], forests=both), None, 1, None)
    said('18, B1 and zone 1', q(zones=[1], pixels=bands(b1=None)), None, 2, 1); said('18, B1 and no weather', q(images=[], pixels=bands(b1=None)), None, 3, 7)
    said('19', q(b=10 ** 6, forests=[(7, [[2_500_000]])]), 3, 0, 7); said('19, below 0', q(b=10 ** 6, forests=[(7, [[-2_500_000]])]), -2, 0, 7); said('19, the largest leaf', q(a=1, b=1, forests=[(7, [[G]])]), G, 0, 7); said('19, two', q(b=1, forests=[(7, [[1], [2]])]), 2, 0, 7)
    said('20, Size', q(images=[(T0 + i, cells([0] * 4)) for i in range(101)]), 11); said('20, Scene', q(pixels=bands(b1=65_536)), 12); said('20, Time', q(images=[(T0, cells([0] * 4))] * 2), 13); said('20, Weather', q(images=[(T0, cells([2 * 10 ** 18, 0, 0, 0]))]), 14)
    said('20, node 1 twice', q(forests=[(7, [[(2, 0, 1, 1), 1, 2]])]), 17); said('20, a leaf that nobody names', q(forests=[(7, [[(2, 0, 1, 2), 1, 2, 3]])]), 17)
    said('20, a leaf of -10^9 - 1', q(forests=[(7, [[-G - 1]])]), 17); said('20, a leaf of 10^9 + 1', q(forests=[(7, [[G + 1]])]), 17)
    said('20, Place', q(place=[4, 4, 0, 4]), 15); said('20, Zone', q(zones=[7, 7]), 16); said('20, feature 26', q(forests=at(26, 0)), 17); said('20, to itself', q(forests=[(7, [[(2, 0, 0, 1), 1]])]), 17); said('20, Scale', q(b=0), 18)
    root, low, high = '1) root 9 1.0 2.0 (3.0)\n', '  2) NDVI <= 0.5 4 0.1 1.0 *\n', '  3) NDVI > 0.5 5 0.1 3.0 *\n'; T = lambda *w: q(b=10 ** 6, forests=[(7, [''.join(w)])])
    assert model.said(root + low + high) == [(2, G // 2, 1, 2), 1_000_000, 3_000_000]
    said('20, a text', T('1) root 9 1.0 2.5 (3.0) *\n'), 3, 0, 7); said('20, three lines', T(root, low, high), 1, 0, 7); said('20, three lines, above', q(b=10 ** 6, forests=[(7, [root + low + high])], pixels=bands(b5=3001)), 3, 0, 7)
    for name, *w in (('0.50 in the last', root, low, high.replace('0.5', '0.50')), ('2 and 3 exchanged', root, high, low), ('one blank', root, low[1:], high), ('>=', root, low, high.replace('>', '>=')), ('no star', root, low, high[:-3] + '\n'),
                     ('5e-1', root, low.replace('0.5', '5e-1'), high.replace('0.5', '5e-1'))): said(f'20, {name}', T(*w), 17)

ONE = lambda *v: [(7, [list(v)])]
def refusals():
    """Each refusal alone and before each later one, and the ends of each range with the next number outside."""
    big = 10 ** 18; far = 10 ** 12; late = 10 ** 14; none = [0] * 4
    def with_(k, v): p = list(PIXEL); p[k] = v; return p
    faults = {11: dict(zones=list(range(1, 22))), 12: dict(pixels=[with_(4, 65_536)]), 13: dict(time=late + 1), 14: dict(images=[(T0, cells([big + 1, 0, 0, 0]))]), 15: dict(place=[0, 4, 3, 4]), 16: dict(forests=None), 17: dict(forests=None), 18: dict(a=0)}
    for n in range(256):
        on = [k for i, k in enumerate(faults) if n >> i & 1]; more = {}
        for k in on: more |= {a: b for a, b in faults[k].items() if b is not None}
        zone = [(7, [A, B])] if 17 not in on else [(7, [A, [(2, 0, 1, 3), 1, 2]])]
        if 16 in on: zone = zone * 2
        add('refusals', f'{on}', line(q(forests=zone, **more)), [on[0]] if on else [0, 2500, 0, 7])
    # A name has several causes. Each cause of a name stands beside each cause of each later name, and the earlier name is given. A cause leaves what the later one has done.
    lists = lambda q: q['images']; pixel = lambda q, k, v: dict(pixels=[[v if i == k else w for i, w in enumerate(q['pixels'][0])]])
    causes = {11: [lambda q: dict(images=lists(q) + [(T0 + 1 + i, cells(none)) for i in range(100)]), lambda q: dict(zones=q['zones'] + list(range(30, 50))), lambda q: dict(forests=q['forests'] + [(i, [[1]]) for i in range(30, 50)])],
              12: [lambda q: pixel(q, 2, -1), lambda q: pixel(q, 9, 65_536)], 13: [lambda q: dict(time=-late - 1), lambda q: dict(images=lists(q) * 2), lambda q: dict(images=lists(q) + [(late + 1, cells(none))])],
              14: [lambda q: dict(images=[(T0, cells([-big - 1, 0, 0, 0]))])], 15: [lambda q: dict(place=[2, 2, 0, 4]), lambda q: dict(place=[0, 4, 2, 2]), lambda q: dict(place=[-far - 1, 4, 0, 4]), lambda q: pixel(q, 0, 5)],
              16: [lambda q: dict(zones=[*q['zones'], 7]), lambda q: dict(zones=[*q['zones'], 101]), lambda q: dict(forests=q['forests'] * 2), lambda q: dict(forests=q['forests'] + [(0, [[1]])])],
              17: [lambda q: dict(forests=[(7, [])]), lambda q: dict(forests=[(7, ['1) root 9 9 1 (9)\n'])]), lambda q: dict(forests=[(7, [A, [(2, 0, 1, 1), 1, 2]])]), lambda q: dict(forests=[(7, [[G + 1]])]), lambda q: dict(forests=[(7, [A]), (9, [[(26, 0, 1, 2), 1, 2]])])], 18: [lambda q: dict(a=0), lambda q: dict(b=0), lambda q: dict(b=G + 1)]}
    # A look that ends early where no figure is asked for would miss a fault, so each cause and each pair of them stands with each of these too, when no cause is in the same part of the question.
    bare = {'no zone': dict(zones=[]), 'a zone without a forest': dict(zones=[1]), 'no pixel': dict(pixels=[]), 'a pixel without B1': dict(pixels=bands(b1=None)), 'no image': dict(images=[]), 'no image of the day': dict(images=[(T0 + 10 * DAY, cells(none))])}
    def put(name, w, *there):
        add('refusals', name, line(w), [there[0]])
        if (found := list(model.faults(w))) != list(there): doubts.append(f'{name}: {found}')
    for k in causes:
        for i, one in enumerate(causes[k]):
            a = one(q())
            for name, more in bare.items():
                if not set(more) & set(a): put(f'cause {i} of {k}, {name}', q() | a | more, k)
    for k, n in ((k, n) for k in causes for n in causes if k < n):
        for i, one in enumerate(causes[k]):
            for j, two in enumerate(causes[n]):
                w = q(); b = two(w); w |= b; a = one(w); w |= a; put(f'cause {i} of {k} and {j} of {n}', w, k, n)
                for name, more in bare.items():
                    if not set(more) & {*a, *b}: put(f'cause {i} of {k} and {j} of {n}, {name}', w | more, k, n)
    # (name, question, answer): the last in the range and the first outside.
    E = []; ok = lambda name, words, *answer: E.append((name, words, [0, *answer])); bad = lambda name, words, why: E.append((name, words, [why]))
    images = lambda n: [(T0 + i, cells(none)) for i in range(n)]; forests = lambda n: [(i + 1, [[(i + 1) * 10_000]]) for i in range(n)]
    ok('100 images', q(images=images(100)), 2500, 0, 7); ok('20 zones', q(zones=[7, *range(8, 27)]), 2500, 0, 7); ok('20 forests', q(zones=[20], forests=forests(20)), 20, 0, 20); bad('21 forests', q(zones=[20], forests=forests(21)), 11)
    ok('no forest', q(forests=[]), None, 2, 7); ok('no image', q(images=[]), None, 4, 7); bad('no zone and 101 images', q(zones=[], images=images(101)), 11)
    for k in range(2, 10):
        for v in (0, 1, 65_534, 65_535, None): ok(f'number {k} is {v}', q(pixels=[with_(k, v)], forests=ONE(30_000)), *((3, 0, 7) if v is not None else (None, 3, 7)))
        for v in (-1, 65_536, 2 ** 64): bad(f'number {k} is {v}', q(pixels=[with_(k, v)]), 12); bad(f'number {k} is {v}, in the second pixel, no zone', q(pixels=[PIXEL, with_(k, v)], zones=[]), 12)
    for s in (1, -1):
        ok(f'time {s}', q(time=s * late, images=[(s * late, cells(none))]), 2500, 0, 7); bad(f'time {s}, outside', q(time=s * (late + 1), images=[]), 13); bad(f'an image {s}, outside', q(images=[(s * (late + 1), cells(none))]), 13)
        bad(f'an image {s} outside, no zone', q(images=[(s * (late + 1), cells(none))], zones=[]), 13)
        for k in range(17):
            for c in range(4):
                def l(v): m = cells(none); m[k][c] = v; return m
                ok(f'weather {k} {c} {s}', q(images=[(T0, l(s * big))]), 2500, 0, 7); bad(f'weather {k} {c} {s}, outside', q(images=[(T0, l(s * (big + 1)))]), 14); bad(f'weather {k} {c} {s}, outside, another day', q(images=[(T0, cells(none)), (T0 + 10 * DAY, l(s * (big + 1)))]), 14)
                if s == 1: ok(f'no weather {k} {c}', q(images=[(T0, l(None))]), None, 5, 7); ok(f'no weather {k} {c}, leave', q(images=[(T0, l(None))], leave=1), 2500, 0, 7)
    bad('images turned', q(images=images(3)[::-1]), 13); bad('the last two at one time', q(images=[*images(3), images(3)[-1]]), 13); bad('images back at the end', q(images=[*images(3), images(3)[0]]), 13); ok('images one apart', q(images=images(3)), 2500, 0, 7)
    ok('the largest place', q(place=[-far, far, -far, far], pixels=bands(x=-far, y=far)), 2500, 0, 7)
    for k, v in enumerate((-far - 1, far + 1, -far - 1, far + 1)): bad(f'place {k} outside', q(place=[v if i == k else w for i, w in enumerate((0, 4, 0, 4))]), 15); bad(f'place {k} outside, no pixel', q(place=[v if i == k else w for i, w in enumerate((0, 4, 0, 4))], pixels=[]), 15)
    for place in ([4, 0, 0, 4], [0, 4, 4, 0], [2, 2, 0, 4], [0, 4, 2, 2], [0, 4, 3, 4], [3, 4, 0, 4], [0, 1, 0, 4], [0, 4, 0, 1]): bad(f'place {place}', q(place=place), 15)
    ok('a field of one', q(place=[2, 3, 1, 2]), 2500, 0, 7); bad('the second pixel outside', q(pixels=[PIXEL, with_(0, 5)]), 15); bad('the second pixel below', q(pixels=[PIXEL, with_(1, -1)]), 15)
    for z in (1, 2, 99, 100): ok(f'zone {z}', q(zones=[z], forests=[(z, [[z * 10_000]])]), z, 0, z)
    for z in (0, 101, -7): bad(f'zone {z}', q(zones=[z]), 16); bad(f'forest of zone {z}', q(forests=[(7, [A]), (z, [A])]), 16); bad(f'zone {z} behind', q(zones=[7, z]), 16)
    bad('a zone comes back', q(zones=[7, 3, 7]), 16); bad('a forest comes back', q(forests=[(7, [A]), (3, [A]), (7, [A])]), 16); bad('zone twice, no pixel', q(zones=[7, 7], pixels=[]), 16)
    ok('1,000 trees', q(forests=[(7, [[i * 10_000] for i in range(1000)])]), 500, 0, 7); bad('1,001 trees', q(forests=[(7, [[5]] * 1001)]), 17); bad('no tree', q(forests=[(7, [])]), 17); bad('no tree for another zone', q(forests=[(7, [A]), (8, [])]), 17); bad('no node', q(forests=[(7, [[]])]), 17)
    bad('no node in the second tree', q(forests=[(7, [A, []])]), 17)
    chain = lambda n: [k for i in range(1, n, 2) for k in ((2, -10 ** 18, i, i + 1), 1)] + [70_000]; ok('99,999 nodes in a row', q(forests=[(7, [chain(99_999)])]), 7, 0, 7); bad('100,001 nodes', q(forests=[(7, [chain(100_001)])]), 17)
    for v in (-G, 1 - G, -1, 0, 1, G - 1, G): ok(f'leaf {v}', q(b=1, forests=ONE(v)), v, 0, 7)
    for v in (-G - 1, G + 1, -far, far, 30 * G):
        bad(f'leaf {v}', q(forests=ONE(v)), 17); bad(f'leaf {v} that the pixel does not come to', q(forests=ONE((2, big, 1, 2), 5, v)), 17); bad(f'leaf {v} in a second tree', q(forests=[(7, [A, [v]])]), 17); bad(f'leaf {v} of another zone', q(forests=[(7, [A]), (9, [[v]])]), 17)
    for f in range(26): ok(f'feature {f} at the lowest limit', q(forests=at(f, -big)), 200, 0, 7); ok(f'feature {f} at the highest', q(forests=at(f, big)), 100, 0, 7); bad(f'feature {f}, limit too low', q(forests=at(f, -big - 1)), 17); bad(f'feature {f}, limit too high', q(forests=at(f, big + 1)), 17)
    for f in (-1, 26, 27): bad(f'feature {f}', q(forests=at(f, 0)), 17)
    for way in ((0, 1), (1, 0), (2, 1), (1, 1), (1, 3), (3, 1), (1, -1), (-1, 2), (0, 0)): t = [(2, 0, *way), 10_000, 20_000]; good = sorted(way) == [1, 2]; (ok if good else bad)(f'ways {way}', q(forests=[(7, [t])]), *((way[1], 0, 7) if good else (17,)))
    bad('a loop of two', q(forests=[(7, [[(2, 0, 1, 1), (2, 0, 0, 2), 5]])]), 17); bad('a loop behind the way', q(forests=[(7, [[(2, G, 3, 1), (2, 0, 2, 2), (2, 0, 1, 3), 5]])]), 17); bad('a split at the end', q(forests=[(7, [[(2, 0, 1, 1), (2, 0, 2, 2)]])]), 17)
    bad('a leaf behind a leaf', q(forests=ONE(20_000, 90_000)), 17); bad('two ways to one leaf', q(forests=ONE((2, 0, 1, 3), (2, 0, 2, 3), 10_000, 30_000)), 17)
    # Five nodes, whose splits are the first two: all pairs of names. Twelve of them make a tree: the first split names node 1 and another one, and the second the other two.
    good = 0
    for i in range(6 ** 4):
        w = [i // 6 ** j % 6 for j in range(4)]; is_tree = sorted(w) == [1, 2, 3, 4] and 1 in w[:2]; good += is_tree
        if is_tree or i % 7 == 0: (ok if is_tree else bad)(f'names {w}', q(forests=ONE((2, big, *w[:2]), (2, big, *w[2:]), *[10_000 * k for k in (2, 3, 4)])), *((w[0] if w[0] != 1 else w[2], 0, 7) if is_tree else (17,)))
    assert good == 12
    t = [(2, -big, 1, 2), 1, (2, -big, 3, 4), 1, 70_000]; ok('in a row', q(forests=ONE(*t)), 7, 0, 7); bad('one leaf twice and one never', q(forests=ONE(*t[:2], (2, -big, 3, 3), *t[3:])), 17); bad('a tree without its last leaf', q(forests=ONE(*t[:-1])), 17); bad('a tree and a leaf', q(forests=ONE(*t, 5)), 17)
    bad('no tree in the second place', q(forests=[(7, [t, [5, 6]])]), 17); bad('no tree for another zone', q(forests=[(7, [t]), (9, [[5, 6]])]), 17)
    for k in 'ab':
        for v in (0, -1, 10 ** 9 + 1): bad(f'{k} = {v}', q(**{k: v}), 18); bad(f'{k} = {v}, no pixel', q(pixels=[], **{k: v}), 18)
        ok(f'{k} = 1', q(forests=ONE(30_000), **{k: 1}), *((3, 0, 7) if k == 'a' else (30_000, 0, 7))); ok(f'{k} = 10^9', q(forests=ONE(30_000), **{k: 10 ** 9}), *((3 * 10 ** 9, 0, 7) if k == 'a' else (0, 0, 7)))
    for name, words, answer in E: add('ends', name, line(words), answer)

def worked():
    """Answers from the words: one pixel after the other, weights, sides of the day, and each number of a feature by itself."""
    E = lambda name, words, *answer: add('worked', name, line(words), [0, *answer]); none = [0] * 4
    E('no pixel', q(pixels=[])); E('two pixels', q(pixels=[PIXEL, bands(b5=2999)[0]], forests=[(7, [[(2, 499_874_969, 1, 2), 10_000, 20_000]])]), 2, 0, 7, 1, 0, 7)
    E('three pixels, one without', q(pixels=[PIXEL, bands(t=None)[0], PIXEL]), 2500, 0, 7, None, 3, 7, 2500, 0, 7); E('no pixel has a zone', q(pixels=[PIXEL] * 2, zones=[]), None, 1, None, None, 1, None)
    E('each pixel has its place', q(pixels=[bands(x=x, y=y)[0] for y in (0, 4) for x in (0, 4)], images=[(T0, cells(u(1, 2, 3, 4)))], forests=[(7, [[(25, G, 1, 2), 10_000, (25, 2 * G, 3, 4), 20_000, (25, 3 * G, 5, 6), 30_000, 40_000]])]), 1, 0, 7, 2, 0, 7, 3, 0, 7, 4, 0, 7)
    # The one cell with 16 at (1, 3), whose parts are 3 1 9 3 of 16.
    for c, v in enumerate((3, 1, 9, 3)):
        l = u(*(16 * (i == c) for i in range(4)))
        for d, w in ((0, 100), (-1, 200)): E(f'cell {c}, {d}', q(pixels=bands(x=1, y=3), images=[(T0, cells(l))], forests=at(25, v * G + d)), w, 0, 7); E(f'cell {c} of the first quantity, {d}', q(pixels=bands(x=1, y=3), images=[(T0, cells(none, l))], forests=at(9, v * G + d)), w, 0, 7)
    # Each quantity has its own feature.
    for k in range(17):
        l = [[(i + 1) * 5] * 4 for i in range(17)]
        for d, w in ((0, 100), (-1, 200)): E(f'quantity {k}, {d}', q(images=[(T0, l)], forests=at(9 + k, 5 * (k + 1) + d)), w, 0, 7)
    # A mean over three images, one of them without a number, and the same mean with other counts in the cells: 1/3 and 1/2 weigh alike.
    three = [(T0 + i, cells([v, w, 0, 0])) for i, (v, w) in enumerate(((1, None), (0, 3), (0, 0)))]  # (1/3 + 3/2) / 4 = 11/24
    E('counts of their own', q(images=three, forests=at(25, 0)), 200, 0, 7); E('counts of their own, at most', q(images=three, forests=at(25, 1)), 100, 0, 7); E('counts, larger', q(images=[(t, [[None if v is None else v * 24 for v in c] for c in l]) for t, l in three], forests=at(25, 11)), 100, 0, 7)
    E('counts, larger, lower', q(images=[(t, [[None if v is None else v * 24 for v in c] for c in l]) for t, l in three], forests=at(25, 10)), 200, 0, 7)
    # Below 0 the mean is not cut.
    for d, w in ((0, 100), (-1, 200)): E(f'a mean below 0, {d}', q(images=[(T0, cells([-3, -5, -7, -9]))], forests=at(25, -6 + d)), w, 0, 7)
    # The day of a pixel before 1970, and the sides of the day for each image.
    for t in (0, -5, 10 ** 14):
        for d, there in ((-DAY - 1, 0), (-DAY, 1), (DAY - 1, 1), (DAY, 0)):
            if t + d <= 10 ** 14: E(f'image {d} from {t}', q(time=t, images=[(t + d, cells(none))]), *((2500, 0, 7) if there else (None, 4, 7)))
    # A weight of 0 leaves a cell out, at each side and corner.
    for x, y, away in ((0, 1, (1, 3)), (4, 1, (0, 2)), (1, 0, (2, 3)), (1, 4, (0, 1)), (0, 0, (1, 2, 3)), (4, 4, (0, 1, 2)), (4, 0, (0, 2, 3)), (0, 4, (0, 1, 3))):
        for c in range(4): l = list(none); l[c] = None; E(f'no cell {c} at {x} {y}', q(pixels=bands(x=x, y=y), images=[(T0, cells(l))]), *((2500, 0, 7) if c in away else (None, 5, 7)))
        l = [None if c in away else 0 for c in range(4)]; E(f'all away at {x} {y}', q(pixels=bands(x=x, y=y), images=[(T0, cells(l))]), 2500, 0, 7); E(f'only away at {x} {y}, leave', q(pixels=bands(x=x, y=y), leave=1, images=[(T0, cells([0 if c in away else None for c in range(4)]))]), None, 5, 7)
    # Each band alone in feature 7, whose numbers are 0.356 0.130 0.373 0.085 0.072 over 1.016, less 0.018. With 1016 in one band and 0 else: 1000 times the number less 0.018 / 1.016.
    zero = dict(b1=0, b2=0, b3=0, b4=0, b5=0, b6=0, b7=0, t=0)
    for b, v in (('b1', 356), ('b2', 130), ('b3', 373), ('b4', 85), ('b5', 72)):
        for d, w in ((v * G - 17_716_536, 200), (v * G - 17_716_535, 100)): E(f'brightness of {b}, {d}', q(pixels=bands(**zero | {b: 1016}), forests=at(7, d)), w, 0, 7)  # 18 / 1016 = 0.0177165354...
    for b in ('b6', 'b7', 't'): E(f'no brightness of {b}', q(pixels=bands(**zero | {b: 60_000}), forests=at(7, -17_716_535)), 100, 0, 7); E(f'no brightness of {b}, lower', q(pixels=bands(**zero | {b: 60_000}), forests=at(7, -17_716_536)), 200, 0, 7)
    for t, v in ((0, 149 * G), (1, 149_003_418_020), (10_000, 183_180_200_000), (65_535, 372_999_940_700)):
        E(f'warmth of {t}', q(pixels=bands(t=t), forests=at(8, v)), 100, 0, 7); E(f'warmth of {t}, lower', q(pixels=bands(t=t), forests=at(8, v - 1)), 200, 0, 7)
    # The largest numbers, and feature 4 for two bands of 0 and for one of them.
    for p, f, v in ((dict(b4=0, b5=0), 4, 0), (dict(b4=0, b5=1), 4, G), (dict(b4=1, b5=0), 4, -G), (dict(b4=65_535, b5=65_535), 0, 0), (dict(b4=0, b5=65_535), 0, G), (dict(b4=0, b5=65_535), 2, G), (dict(b4=65_535, b5=0), 2, -G), (dict(b4=1, b5=0), 0, -G), (dict(b4=3, b5=0), 0, -2 * G), (dict(b4=0, b5=0), 0, 0), (dict(b4=0, b5=1), 0, G)):
        E(f'feature {f} of {p}', q(pixels=bands(**p), forests=at(f, v)), 100, 0, 7); E(f'feature {f} of {p}, lower', q(pixels=bands(**p), forests=at(f, v - 1)), 200, 0, 7)
    # A root that is no whole number: B4 = 2, B5 = 0 has (1 - the root of 17) / 2 = -1.5615528128088...
    for d, w in ((-1_561_552_812, 100), (-1_561_552_813, 200)): E(f'the root of 17, {d}', q(pixels=bands(b4=2, b5=0), forests=at(0, d)), w, 0, 7)
    # Halves, each side, and a scale of its own.
    for v, w in ((-15_001, -2), (-15_000, -1), (-5_001, -1), (-5_000, 0), (-4_999, 0), (0, 0), (4_999, 0), (5_000, 1), (14_999, 1), (15_000, 2)): E(f'leaf {v}', q(forests=ONE(v)), w, 0, 7)
    E('three trees', q(b=1, forests=[(7, [[1], [1], [10]])]), 4, 0, 7); E('a and b', q(a=7, b=3, forests=[(7, [[1], [2]])]), 4, 0, 7); E('trees with 5 / 3', q(b=1, forests=[(7, [[1], [2], [2]])]), 2, 0, 7); E('trees with 4 / 3', q(b=1, forests=[(7, [[1], [2], [1]])]), 1, 0, 7)
    E('the forest behind', q(zones=[9, 7], forests=[(7, [[1]]), (8, [[2]]), (9, [[3]])], b=1), 3, 0, 9)
    # Reasons, each before the next.
    gap = [(T0, cells([None] * 4))]; bad = bands(b7=None)
    for name, w, a in (('1 before 2', dict(zones=[], forests=[]), (None, 1, None)), ('2 before 3', dict(forests=[], pixels=bad), (None, 2, 7)), ('3 before 4', dict(images=[], pixels=bad), (None, 3, 7)), ('3 before 5', dict(images=gap, pixels=bad), (None, 3, 7)), ('1 before all', dict(zones=[], forests=[], images=gap, pixels=bad), (None, 1, None))): E(name, q(**w), *a)
    E('a missing quantity that no tree asks for', q(images=gap, forests=ONE(5)), None, 5, 7); E('a missing band that no tree asks for', q(pixels=bands(b2=None), forests=ONE(5)), None, 3, 7)

def alike():
    """Answers that a mistake made in the definition, the second statement, the laws and model.py alike would change."""
    E = lambda name, words, *answer: add('worked', name, line(words), list(answer)); none = [0] * 4
    # Each name leads to its own feature. The features 0 to 8 of this pixel are all different, and so are the 17 quantities.
    p = [2, 2, 100, 200, 300, 10, 30, 70, 90, 1000]; own = [(T0, [[1000 * G + k] * 4 for k in range(17)])]
    for name, v in (('MSAVI', 662_942_505), ('NDMI', -400_000_000), ('NDVI', 500_000_000), ('NDWI', 818_181_819), ('SAVI', 740_740_741), ('NDBI', 400_000_000), ('NDIIB7', -500_000_000), ('Albedo', 173_712_598_426), ('LST', 152_418_020_000),
                    *((n, 1000 * G + k) for k, n in enumerate(NAMES[9:]))):
        for d, w in ((0, 100), (-1, 200)):
            l = f'{"-" * (v + d < 0)}{abs(v + d) // G}.{abs(v + d) % G:09d}'; E(f'the name {name}, {d}', q(images=own, pixels=[p], forests=[(7, [f'1) root 9 9 9 (9)\n  2) {name} <= {l} 9 9 1 *\n  3) {name} > {l} 9 9 2 *\n'])]), 0, w, 0, 7)
    T = lambda v='1', n='9', b='0.5', m='9': [(7, [f'1) root {n} 9 {m} (9)\n  2) NDVI <= {b} 9 9 {v} *\n  3) NDVI > {b} 9 9 2 *\n'])]
    for k in (30, 31, 300): E(f'a leaf with {k} zeros in front', q(forests=T(v='0' * k + '1')), 0, 100, 0, 7); E(f'a limit with {k} zeros in front', q(forests=T(b='0' * k + '.5')), 0, 100, 0, 7); E(f'an N of {k} digits', q(forests=T(n='9' * k)), 0, 100, 0, 7); E(f'a V of a split of {k} digits', q(forests=T(m='-' + '9' * k)), 0, 100, 0, 7)
    for m in ('--9', '-', '9-', '-.'): E(f'the V of a split is {m}', q(forests=T(m=m)), 17)
    E('a blank before a leaf', q(forests=[(7, [' 1) root 9 9 1 (9) *\n'])]), 17); E('two blanks before each line', q(forests=[(7, [''.join('  ' + l + '\n' for l in T()[0][1][0].split('\n')[:-1])])]), 17)
    # What is out of its range is refused without a zone and without a pixel too.
    for name, more in (('no zone', dict(zones=[])), ('no pixel', dict(pixels=[]))):
        for bad, w, why in (('21 forests', dict(forests=[(i, [[1]]) for i in range(1, 22)]), 11), ('a time', dict(images=[(T0, cells(none))] * 2), 13), ('a weather', dict(images=[(T0, cells([10 ** 18 + 1, 0, 0, 0]))]), 14), ('a forest twice', dict(forests=[(7, [A]), (7, [A])]), 16),
                            ('a leaf that nobody names', dict(forests=[(7, [[1, 2]])]), 17), ('no tree', dict(forests=[(7, [])]), 17), ('a text of another form', dict(forests=[(7, ['1) root 9 9 1 (9)\n'])]), 17), ('a scale', dict(b=0), 18)): E(f'{bad}, {name}', q(**more, **w), why)
    # One cell is enough with leave, however small its part is.
    for c, x, y in ((0, 2, 2), (1, 2, 2), (2, 2, 2), (3, 2, 2), (0, 3, 3), (3, 1, 1)):
        l = [5 if i == c else None for i in range(4)]
        for d, w in ((0, 100), (-1, 200)): E(f'only cell {c} at {x} {y}, {d}', q(leave=1, images=[(T0, cells(l))], pixels=bands(x=x, y=y), forests=at(25, 5 + d)), 0, w, 0, 7)
    E('ten trees', q(b=1, forests=[(7, [[1]] * 8 + [[3]] * 2)]), 0, 1, 0, 7); E('ten trees, 1.5', q(b=1, forests=[(7, [[1]] * 9 + [[6]])]), 0, 2, 0, 7)

def lines_without_question():
    good = line(q()); l = text(good).split()
    for i in range(len(l)): add('no question', f'word {i} is odd', ' '.join(l[:i] + ['x'] + l[i + 1:]), '2'); add('no question', f'up to word {i}', ' '.join(l[:i]), '2')
    for i, v in ((0, '2'), (0, '-1'), (0, 'M'), (8, '-1'), (10, '-1'), (80, '-1')): add('no question', f'word {i} is {v}', ' '.join(l[:i] + [v] + l[i + 1:]), '2')
    add('no question', 'a word more', text(good) + ' 5', '2'); add('no question', 'an M more', text(good) + ' M', '2'); add('no question', 'nothing', '', '2')
    one = text(line(q(forests=[(7, [[5]])]))).split(); n = len(one) - 10 - 3; assert one[n:n + 2] == ['0', '5'], one[n - 3:n + 4]
    for k in ('2', '-1', 'M'): add('no question', f'a node of the kind {k}', ' '.join(one[:n] + [k] + one[n + 1:]), '2')

def some_tree(r, size):
    """A tree of up to [size] nodes, in any order in which the children are behind. One in 12 has one name changed."""
    n = 2 * r.randint(0, (size - 1) // 2) + 1; t = []; free = list(range(1, n))
    named = {0}
    for i in range(n):
        left = [k for k in free if k > i]; need = i + 1 not in named and i + 1 < n
        if len(left) >= 2 and (need or r.random() < .7):
            a = left[0] if need or r.random() < .5 else r.choice(left); b = r.choice([k for k in left if k != a]); free.remove(a); free.remove(b); named |= {a, b}; t.append((r.randint(0, 25), 0, *r.sample((a, b), 2)))
        else: t.append(-G - 1 if r.random() < .004 else r.choice((r.randint(-9, 9), r.randint(0, 10 ** 8), r.randint(-10 ** 8, 10 ** 8), G, -G)))
    if free: return some_tree(r, size)
    if n > 2 and r.random() < 1 / 12: k = r.choice([i for i in range(n) if not isinstance(t[i], int)]); t[k] = (*t[k][:3], r.randint(k + 1, n - 1))
    return t
def limits(r, w):
    """Limits at or beside the features of a pixel, so that a small mistake shows."""
    p = r.choice(w['pixels']) if w['pixels'] else PIXEL; v = [r.randint(0, 9) if x is None else x for x in p[2:]]; day = [l for t, l in w['images'] if w['time'] - DAY <= t < w['time'] + DAY]
    weather = [model.quantity(w | dict(leave=1), p[0], p[1], day, k) if day else None for k in range(17)]
    def limit(f):
        if f > 8 and weather[f - 9] is None or r.random() < .2: return r.randint(-2 * G, 2 * G)
        lo, hi = -10 ** 18, 10 ** 18
        while lo < hi:
            mid = (lo + hi) // 2
            if model.at_most(w, v, weather, f, mid): hi = mid
            else: lo = mid + 1
        return max(-10 ** 18, min(10 ** 18, lo + r.choice((0, 0, -1, 1))))
    return [(z, [[n if isinstance(n, int) else (n[0], limit(n[0]), *n[2:]) for n in t] for t in trees]) for z, trees in w['forests']]
def by_chance(r):
    small = r.random() < .5; band = lambda: None if r.random() < .02 else r.randint(0, 4) if small else r.choice((0, 1, 65_535, r.randint(0, 65_535))); size = r.choice((1, 4, 10 ** 9, 10 ** 12)); x1, x2 = sorted(r.sample(range(-size, size + 1), 2)); y1, y2 = sorted(r.sample(range(-size, size + 1), 2))
    t = r.choice((0, T0, -T0)); times = sorted({t + r.choice((0, -DAY, DAY, DAY - 1, -DAY - 1, r.randint(-DAY, DAY), r.randint(-3 * DAY, 3 * DAY))) for _ in range(r.randint(0, 4))}); hole = r.choice((0, 0, .01, .1))
    number = lambda: None if r.random() < hole else r.randint(-9, 9) if small else r.choice((r.randint(-10 ** 18, 10 ** 18), r.randint(-400 * G, 400 * G))); zones = r.sample(range(1, 6), r.choice((0, 1, 1, 1, 2, 3)))
    w = dict(leave=r.randint(0, 1), a=r.choice((1, 7, 1000)), b=r.choice((1, 3, 10 ** 4)), time=t, place=[x1, x2, y1, y2], zones=zones, images=[(s, [[number() for _ in range(4)] for _ in range(17)]) for s in times],
             forests=[(z, [some_tree(r, 9) for _ in range(r.randint(1, 3))]) for z in r.sample(range(1, 6), r.choice((0, 1, 3, 5, 5)))], pixels=[[r.choice((x1, x2, r.randint(x1, x2))), r.choice((y1, y2, r.randint(y1, y2))), *(band() for _ in range(8))] for _ in range(r.choice((1, 1, 2, 3)))])
    return w | dict(forests=limits(r, w))
def some_texts(r, w):
    """The question with the text of a tree in place of about half of its lists. One text in 12 has one character changed, lost or put in."""
    def one(t):
        if not model.is_tree(t) or r.random() < .5: return t
        s = model.text_of(t, r); i = r.randrange(len(s)); return s if r.random() > 1 / 12 else s[:i] + r.choice(('', s[i] + r.choice(' 0.*-9'), r.choice(' \n0.*-9>'))) + s[i + 1:]
    return w | dict(forests=[(z, [one(t) for t in trees]) for z, trees in w['forests']])
def texts():
    """Texts of trees, right ones and damaged ones. The name says what was done. A right one has the answer of the list from which it was written."""
    def put(name, w, good):
        n = put.count = put.count + 1; w = w if isinstance(w, str) else ''.join(l + '\n' for l in w); one = q(b=1, forests=[(7, [w])]); add('texts', f'{n}, {name}', line(one), model.values(line(one | dict(forests=[(7, [good])]))) if good else [17])
        if not good: add('texts', f'{n}, {name}, for another zone', line(q(forests=[(7, [A]), (9, [B, w])])), [17]); add('texts', f'{n}, {name}, and a zone twice', line(q(zones=[7, 7], forests=[(7, [w])])), [16])
    put.count = 0; T = [(2, G // 4, 1, 4), (8, 285_720_800_000, 2, 3), 1_500_000, 2_250_000, (25, -7, 5, 8), (0, 0, 6, 7), 3, -4_000_001, 5_000_000]; L = model.lines_of(T); P = {}
    assert model.said(''.join(l + '\n' for l in L)) == T; put('as it is', L, T)
    for up in (0, 1):  # the pixel goes to each leaf
        for f in range(26):
            for v in (-10 ** 18, 10 ** 18): t = [(f, v, 1, 2), 11, (f, v, 3, 4), 22, 33]; put(f'{NAMES[f]} {v}', model.lines_of(t, random.Random(f) if up else None), t)
    def line_is(i, l): return L[:i] + [l] + L[i + 1:]
    for i, l in enumerate(L):
        put(f'line {i} lost', L[:i] + L[i + 1:], None); put(f'line {i} twice', L[:i + 1] + L[i:], None); put(f'an empty line before {i}', L[:i] + [''] + L[i:], None)
        for j in range(i): m = list(L); m[i], m[j] = m[j], m[i]; put(f'lines {i} and {j} exchanged', m, None)
        put(f'star of line {i} turned', line_is(i, l[:-2] if l.endswith(' *') else l + ' *'), None); put(f'line {i} ends in a comment', line_is(i, l + ' # 1'), None); put(f'line {i} ends in a blank', line_is(i, l + ' '), None); put(f'line {i} ends in a return', line_is(i, l + '\r'), None)
        for n, w in ((-1, l[1:]), (1, ' ' + l), (2, '  ' + l), (-2, l[2:])): put(f'line {i} has {n} blanks more', line_is(i, w), None)
        k = int(l.split(')')[0])
        for n in {k + 1, k - 1, 2 * k, k // 2, 0} - {k}: put(f'line {i} has the number {n}', line_is(i, l.replace(f'{k})', f'{n})', 1)), None)
        put(f'line {i} has a 0 before its number', line_is(i, l.replace(f'{k})', f'0{k})', 1)), None); put(f'line {i} has no bracket', line_is(i, l.replace(')', '', 1)), None); words = l.lstrip().split(' '); front = l[:len(l) - len(l.lstrip())]
        for j in range(len(words)):
            put(f'word {j} of line {i} lost', line_is(i, front + ' '.join(words[:j] + words[j + 1:])), None); star = words[-1] == '*'; unused = (2, 3, 4) if i == 0 else (4, 5) if star else (4, 5, 6)
            if (j, star) != (6, True): put(f'word {j} of line {i} is 9', line_is(i, front + ' '.join(words[:j] + ['9'] + words[j + 1:])), T if j in unused else None)
            put(f'two blanks behind word {j} of line {i}', line_is(i, front + ' '.join(words[:j + 1]) + '  ' + ' '.join(words[j + 1:])), None)
    put('no text', '', None); put('one newline', '\n', None); put('no newline at the end', '\n'.join(L), None); put('two at the end', L + [''], None); put('a leaf without a newline', '1) root 9 9 1 (9) *', None); put('two trees', L + L, None); put('a tree in place of a leaf', ['1) root 9 9 1 (9) *', *L[1:]], None)
    leaf = lambda v, n='9', e='9', i='(9)': [f'1) root {n} {e} {v} {i} *']; both = lambda b, c=None, name='NDVI', other=None: ['1) root 9 9 9 (9)', f'  2) {name} <= {b} 9 9 1 *', f'  3) {other or name} > {c or b} 9 9 2 *']
    for v, w in (('1', 1_000_000), ('1.5', 1_500_000), ('007.0', 7_000_000), ('-0.0', 0), ('-1.000001', -1_000_001), ('0.100000', 100_000), ('1000', G), ('-1000.000000', -G), ('00000000001000', G)): put(f'leaf {v}', leaf(v), [w])
    for v in ('', '-', '.', '.5', '5.', '-.5', '-5.', '1.0000000', '0.1234567', '1e3', '1E3', '+1', '--1', '1-', '1.2.3', '1,5', 'nan', 'inf', 'M', '1000.000001', '-1000.000001', '1000.0000000', '(1)', '*', '0x1', '1_0', 'a'): put(f'leaf {v}', leaf(v), None)
    for v, w in (('0', 0), ('-0', 0), ('0.5', G // 2), ('0.500000001', G // 2 + 1), ('0.499999999', G // 2 - 1), ('00.500000000', G // 2), ('1000000000', 10 ** 18), ('-1000000000.000000000', -10 ** 18)): put(f'limit {v}', both(v), [(2, w, 1, 2), 1_000_000, 2_000_000])
    for v in ('', '.5', '5.', '0.5000000000', '0.1234567891', '5e-1', '1000000000.000000001', '-1000000000.1', '-', '.'): put(f'limit {v}', both(v), None)
    for b, c in (('0.5', '0.50'), ('0.50', '0.5'), ('0.5', '0.6'), ('0', '-0'), ('1', '1.0'), ('0.5', '00.5')): put(f'limits {b} and {c}', both(b, c), None)
    for n in ('ndvi', 'NDVI2', 'NDV', 'NDVIX', 'NDBI ', '2', 'root', '', 'LST_', 'Rainf', 'NDVI\t'): put(f'the name {n}', both('0.5', name=n), None)
    put('two names', both('0.5', other='NDWI'), None); put('two names of a list', both('0.5', name='NDMI', other='NDVI'), None)
    for v in ('9', '0', '.5', '5.', '1.5', '000', '12345678901234567890.123456789012345678901234567890'):
        for n in range(3): put(f'number {n} is {v}', leaf('1', v if n == 0 else '9', v if n == 1 else '9', f'({v})' if n == 2 else '(9)'), [1_000_000])
        for s in ('', '-'): put(f'the V of a split is {s}{v}', ['1) root 9 9 ' + s + v + ' (9)', *both('0.5')[1:]], [(2, G // 2, 1, 2), 1_000_000, 2_000_000])
    for v in ('.', '1..2', '.1.', '-1', '', '1e5', 'x', '+1', '9 9'):
        for n in range(3): put(f'number {n} is {v}', leaf('1', v if n == 0 else '9', v if n == 1 else '9', f'({v})' if n == 2 else '(9)'), None)
        if v != '-1': put(f'the V of a split is {v}', ['1) root 9 9 ' + v + ' (9)', *both('0.5')[1:]], None)
    for v in ('9', '(9', '9)', '()', '((9))', '[9]', '', '(9) (9)'): put(f'the number in brackets is {v}', leaf('1', i=v), None)
    put('Root', ['1) Root 9 9 1 (9) *'], None); put('a star without a blank', ['1) root 9 9 1 (9)*'], None); put('two stars', ['1) root 9 9 1 (9) * *'], None); put('a tab', ['1)\troot 9 9 1 (9) *'], None); put('== as a sign', [l.replace('<=', '==') for l in both('0.5')], None); put('< as a sign', [l.replace('<=', '<') for l in both('0.5')], None)
    put('<= in both', [l.replace('>', '<=') for l in both('0.5')], None); put('> in both', [l.replace('<=', '>') for l in both('0.5')], None); put('a child with brackets', [*both('0.5')[:2], '  3) NDVI > 0.5 9 9 2 (9) *'], None); put('a child that is a root', [*both('0.5')[:2], '  3) root 9 9 2 (9) *'], None)
    # A deep tree, each way, and one with the most nodes that a list may have.
    for way in (0, 1):
        n = 80; t = [k for i in range(n) for k in ((2, -10 ** 18, 2 * i + 1, 2 * i + 2), 5)] + [70] if way else [(2, 10 ** 18, i + 1, 2 * n - i) for i in range(n)] + [70] + [5] * n; put(f'{n} steps deep, {way}', model.lines_of(t), t)
    def full(n):  # preorder
        t = []; left = [(n, None)]
        while left:
            m, p = left.pop()
            if p is not None: t[p][3] = len(t)
            if m == 1: t.append(len(t)); continue
            a = (m - 1) // 2 | 1; t.append([2, 10 ** 18 if len(t) % 3 else -10 ** 18, len(t) + 1, None]); left += [(m - 1 - a, len(t) - 1), (a, None)]
        return [x if isinstance(x, int) else tuple(x) for x in t]
    t = full(99_999); put('99,999 nodes', model.lines_of(t), t); t = full(100_001); put('100,001 nodes', model.lines_of(t), None)
    # A list and a text in one forest, and texts in two forests.
    w = model.text_of(A); v = model.text_of(B)
    for i, f in enumerate(([(7, [w, B])], [(7, [A, v])], [(7, [w, v])], [(9, [v]), (7, [w, v])])): add('texts', f'mixed {i}', line(q(forests=f)), [0, 2500, 0, 7])
    good = line(q(forests=[(7, [w])])); i = good.index(-1); l = text(good).split(); assert l[i + 1] == str(len(w))
    for name, j, v in (('a character of 256', i + 5, '256'), ('a character of -1', i + 5, '-1'), ('a character M', i + 5, 'M'), ('the size -1', i + 1, '-1'), ('the size M', i + 1, 'M'), ('one character too many', i + 1, str(len(w) + 1)), ('a word for the size', i + 1, 'x'), ('a size of 10^30', i + 1, '1' + '0' * 30)): add('texts', name, ' '.join(l[:j] + [v] + l[j + 1:]), '2')
    for c in (0, 128, 255): add('texts', f'a character {c}', ' '.join(l[:i + 5] + [str(c)] + l[i + 6:]), '17')
def chance(count, seed):
    r = random.Random(seed)
    for n in range(count):
        w = by_chance(r); l = line(w); add('by chance', f'{seed}, {n}', l, model.values(l))
        if n % 3 == 0: l = line(some_texts(r, w)); add('texts by chance', f'{seed}, {n}', l, model.values(l))
        if n % 4 == 0:
            i = r.randrange(len(l)); l = l[:i] + [r.choice((None, 0, 1, 2, -1, 25, 26, (l[i] or 0) + 1, (l[i] or 0) - 1, 10 ** 13, 10 ** 19, 65_536))] + l[i + 1:]; add('one word changed', f'{seed}, {n}', l, model.values(l))

def check(run):
    bad = 0; wrong_model = [name for g, name, l, a in asked if g in ('rule', 'ends', 'worked', 'refusals', 'texts') and text(model.values([None if w == 'M' else '?' if w == 'x' else int(w) for w in l.split()])) != a]
    if model.NAMES != NAMES: wrong_model.insert(0, 'the names of the features')
    if wrong_model or doubts: bad += 1; print('model.py says something else for', (wrong_model + doubts)[:9])
    with tempfile.TemporaryDirectory(prefix='forest-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(''.join(l + '\n' for _, _, l, _ in asked)); subprocess.run([run, i, o], check=True, capture_output=True); got = o.read_text().split('\n')[:-1]
    if len(got) != len(asked): bad += 1; print(len(got), 'lines for', len(asked))
    groups = {}
    for (g, name, l, a), b in zip(asked, got):
        n = groups.setdefault(g, [0, 0]); n[0] += 1
        if a != b: n[1] += 1; bad += 1; n[1] < 4 and print(f'WRONG {g}: {name}: {b[:200]} and not {a[:200]}')
    print('examples:', ', '.join(f'{n} {g}' for g, (n, _) in groups.items()) + f'; {bad} wrong'); return bad
if __name__ == '__main__': of_rule(); refusals(); worked(); alike(); texts(); lines_without_question(); chance(12_000, 1); sys.exit(check(sys.argv[1]) > 0)

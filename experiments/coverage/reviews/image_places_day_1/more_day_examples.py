"""More examples of `evapotranspiration of a day`, with answers worked out from the words: what is refused is refused for every question, whatever else it has, and every corner, ring and part of
an outline is looked at. more_day_examples.py FOLDER asks the program image_places_day in FOLDER, and more_day_examples.py model asks model.py."""
import pathlib, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e, model
from examples import *

def everywhere():
    """Each refusal in a question that has a reason, and no figure, already, and at the last place of a long list."""
    X = 181 * E15; bad = [[[(X, 0)]]]; empty = dict(zones=()); far = 10 ** 9; none = dict(weather=[])
    for name, more in (('without a zone', empty), ('without a forest', dict(forests=()))):
        h(f'Weather, {name}', ask(weather=[image(T0, {0: [E18 + 1]})], **more), WEATHER); h(f'Outline, {name}', ask(area=bad, **more), OUTLINE); h(f'Scale, {name}', ask(a=0, **more), SCALE)
        h(f'Time, {name}', ask(weather=[image(T0, {}), image(T0, {})], **more), TIME); h(f'Cells, {name}', ask(block=(0, 0, 1, 1), **more), CELLS)
    h('Tree, without a zone', ask(zones=(), forests=[(8, [[]])]), TREE); h('101 zones without a forest', ask(zones=[(z, FAR) for z in range(1, 102)], forests=()), SIZE)
    h('Block, without an image', ask(block=(-1, 359, 1, 1), **none), BLOCK); h('Cells, without an image', ask(block=(0, 0, 1, 1), **none), CELLS); h('Position, without an image', ask(point(181, 0), **none), POSITION)
    h('Cells, with a number of the pixel missing', ask(block=(0, 0, 1, 1), bands=(M,) * 8), CELLS); h('Weather, with a number of the pixel missing', ask(weather=[image(T0, {0: [E18 + 1]})], bands=(M,) * 8), WEATHER)
    for i in (1, 7): h(f'Scene, the number {i} behind a missing one', ask(bands=[M, *(65_536 if j == i else 1 for j in range(1, 8))]), SCENE)
    h('two images at one time on another day', ask(weather=[image(T0 + far, {}), image(T0 + far, {})]), TIME)
    h('Weather, the last number of 400 cells', ask(block=(600, 359, 400, 1), weather=[image(T0, {16: [0] * 399 + [E18 + 1]}, 400)]), WEATHER); h('Weather, the last of 100 images', ask(weather=[image(T0 + i, {16: [E18 + (i == 99)]}) for i in range(100)]), WEATHER)
    h('Tree, the last of 20 forests', ask(forests=LEAF + [(z, [[1] if z < 38 else []]) for z in range(20, 39)]), TREE)
    h('Outline, the last of 1,001 corners', ask(area=[[[(E15, E15)] * 1000 + [(X, 0)]]]), OUTLINE); h('Outline, the last of 5,001 corners of a zone', ask(zones=[(4, [[[(E15, E15)] * 5000 + [(X, 0)]]])]), OUTLINE)
    h('Outline, the last of 30 parts', ask(area=AREA * 29 + bad), OUTLINE); h('Outline, the last of 30 rings', ask(area=[AREA[0] * 29 + bad[0]]), OUTLINE)
    h('two zones with one number and no outline', ask(zones=[EIGHT, (5, []), (5, [])]), ZONE)
    # A place that is 4 * 10^-18 of a cell to the east of the centre of the cell 720: the cell 721 counts, and is not in the block.
    h('a cell with a weight of 4 * 10^-18', ask(point(E18 // 8 + 1, E18 // 8, E18)), CELLS); h('the same with the cell', ask(point(E18 // 8 + 1, E18 // 8, E18), (720, 359, 2, 1)), 0, 1_000, 0, 8)

def outlines():
    """The zone 4 has one ring or one part that touches the area, which has the corners 0, 0 and 10, 10, and others that do not."""
    near, far = square(4, 4, 5, 5)[0][0], FAR[0][0]; at = lambda name, o, *more: h(name, ask(zones=[(4, o), EIGHT], forests=[(4, [[4]]), *LEAF], **more[0] if more else {}), 0, 4, 0, 4)
    at('a part without a ring before', [[], [near]]); at('an empty ring before', [[[], near]]); at('a part with an empty ring before', [[[]], [near]]); at('30 far parts before', [[far]] * 30 + [[near]]); at('30 far rings before', [[far] * 30 + [near]])
    line = [(4 * E15, 4 * E15), (5 * E15, 5 * E15)]; at('a second ring of two corners', [[far, line]]); at('a second ring of one corner', [[far, line[:1]]]); at('a ring of one corner behind an empty one', [[[], line[:1]]])
    for n in (999, 1_000, 1_001, 1_999, 3_999, 4_001, 5_001): at(f'the last of {n} corners', [[[(20 * E15 + i, 20 * E15) for i in range(n - 1)] + [(5 * E15, 5 * E15)]]])
    # The area is a part of a hole that ends on the side of the zone: this side belongs to the zone.
    hole = [[square(-20, -20, 30, 30)[0][0], square(0, 0, 10, 10)[0][0]]]; inside_ = lambda s: dict(area=square(*s))
    for side, s in (('west', (0, 2, 5, 5)), ('south', (2, 0, 5, 5)), ('east', (5, 5, 10, 8)), ('north', (5, 5, 8, 10))): at(f'an area in a hole, at its {side} side', hole, inside_(s))
    h('an area in a hole that has no side in common', ask(area=square(2, 2, 8, 8), zones=[(4, hole)], forests=[(4, [[4]])]), 0, M, 1, M)
    at('an area in two parts that lie on each other', [square(-5, -5, 30, 30)[0], square(-6, -6, 31, 31)[0]]); at('an area in two equal parts', [[square(-5, -5, 30, 30)[0][0]], [square(-5, -5, 30, 30)[0][0]]])

ALL = everywhere, outlines
def main(where):
    asks.clear(); bad = 0
    for f in ALL: e.group = f.__name__; f()
    if where == 'model': got = [text(model.day(q)) for *_, q, _ in asks]
    else:
        with tempfile.TemporaryDirectory(prefix='places-') as t: got = answers(where, [x[3] for x in asks], pathlib.Path(t))
    for (_, g, name, q, want), a in zip(asks, got):
        if text(want) != a: bad += 1; print('WRONG', g, name, 'wanted', text(want), 'got', a)
    print(len(asks), 'questions,', bad, 'wrong'); return bad > 0 or len(got) != len(asks)
if __name__ == '__main__': sys.exit(main(sys.argv[1]))

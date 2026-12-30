"""Questions with the answer worked out by hand from the words of the rule: python3 examples.py [PROGRAM]. Without PROGRAM they are asked of image_places_month.py."""
import pathlib, subprocess, sys, tempfile
import image_places_month as second

M = None
NDVI = [[2, 500_000_000, 1, 2], [1_000_000], [2_250_000]]       # the two trees of rule 10, example 14
ONE = [[1_200_000]]
def rain(limit): return [[[9, limit, 1, 2], [1], [2]]]          # one tree: 1 when the rain is at most the limit in billionths, else 2
S = [1, 1, 1, 1, 3, 1, 1, 1]                                    # B5 : B4 is 3 : 1, so 0.5

def ask(x, y, block, images, trees, degree=0, leave=1, a=1, b=1, scenes=((0, S),), window=(0, 0, 31, 0, 0, 0)):
    """[images] has for each image its time and the numbers of its block, which each of the 17 quantities has."""
    w = [*window, x, y, *block, degree, leave, a, b, len(scenes)]
    for t, l in scenes: w += [t, *l]
    w.append(len(images))
    for t, l in images: w += [t, *l * 17]
    w.append(len(trees))
    for t in trees:
        w.append(len(t))
        for n in t: w += [0, *n] if len(n) == 1 else [1, *n]
    return ' '.join('M' if v is M else str(v) for v in w)

E9 = 10 ** 9; G = 125_000_000
# Longitude 77.5 and latitude 12.5 are the centre of the whole-degree cell 257, 77, which has the columns 1028 to 1031 and the rows 308 to 311 of GLDAS.
COAST = [10 * E9, 10 * E9, 50 * E9, M, 10 * E9, 10 * E9, M, M] + [M] * 8
AT = 77_500_000_000, 12_500_000_000, (1028, 308, 4, 4)
def two(*l): return list(l) + [M] * (16 - len(l))
HAND = {
 '35 a, only the cell in the centre of which the pixel lies': (ask(G, G, (720, 359, 2, 2), [(0, [7, M, M, M])], [NDVI, ONE], leave=0), '0 1100000 0 1 1'),
 '35 a, this cell is missing': (ask(G, G, (720, 359, 2, 2), [(0, [M, 7, 7, 7])], [NDVI, ONE], leave=0), '0 M 2 1 0'),
 '35 a, this cell is missing, with leave': (ask(G, G, (720, 359, 2, 2), [(0, [M, 7, 7, 7])], [NDVI, ONE]), '0 M 2 1 0'),
 '35 a, a block with this cell alone': (ask(G, G, (720, 359, 1, 1), [(0, [7])], [NDVI, ONE], leave=0), '0 1100000 0 1 1'),
 '35 b, the coast: (4 * 10 + 50) / 5 = 18': (ask(*AT, [(0, COAST)], rain(18_010_000_000), degree=1), '0 1 0 1 1'),
 '35 b, 18 is at the limit': (ask(*AT, [(0, COAST)], rain(18 * E9), degree=1), '0 1 0 1 1'),
 '35 b, the limit is a billionth below 18': (ask(*AT, [(0, COAST)], rain(18 * E9 - 1), degree=1), '0 2 0 1 1'),
 # The cells have 0 and 30 in the first image, and 0 and nothing in the second. The images have the means 15 and 0, so 7.5. The mean over the images for each cell first would give 0 and 30, so 15.
 'a cell that one of two images misses: 7.5, not 15': (ask(*AT, [(0, two(0, 30 * E9)), (1, two(0, M))], rain(7_500_000_000), degree=1), '0 1 0 1 1'),
 'a cell that one of two images misses, a billionth less': (ask(*AT, [(0, two(0, 30 * E9)), (1, two(0, M))], rain(7_499_999_999), degree=1), '0 2 0 1 1'),
 # Longitude 1/8 + 1/16 is a quarter of a cell to the east of the centre: 3/4 * 0 + 1/4 * 40 = 10. Latitude 1/8 - 1/16 is a quarter to the south.
 'a quarter of a cell to the east': (ask(G + G // 2, G, (720, 359, 2, 1), [(0, [0, 40 * E9])], rain(10 * E9)), '0 1 0 1 1'),
 'a quarter of a cell to the east, a billionth less': (ask(G + G // 2, G, (720, 359, 2, 1), [(0, [0, 40 * E9])], rain(10 * E9 - 1)), '0 2 0 1 1'),
 'a quarter of a cell to the south': (ask(G, G - G // 2, (720, 359, 1, 2), [(0, [0, 40 * E9])], rain(10 * E9)), '0 1 0 1 1'),
 'a quarter of a cell to the south, a billionth less': (ask(G, G - G // 2, (720, 359, 1, 2), [(0, [0, 40 * E9])], rain(10 * E9 - 1)), '0 2 0 1 1'),
 'longitude 180 needs a cell behind the end of the grid': (ask(180 * E9, G, (1439, 359, 1, 1), [], [ONE]), '19'),
 'latitude 60 south needs a row behind the end of the grid': (ask(G, -60 * E9, (720, 599, 1, 1), [], [ONE]), '19'),
 '1/8 of a degree before 60 south is the last centre': (ask(G, -60 * E9 + G, (720, 599, 1, 1), [], [ONE], scenes=()), '0 M 1 0 0'),
 'longitude above 180, and a block of width 0': (ask(180 * E9 + 1, G, (720, 359, 0, 1), [], []), '16'),
}
def main():
    lines = [q for q, _ in HAND.values()]
    if len(sys.argv) > 1:
        with tempfile.TemporaryDirectory() as t:
            i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text('\n'.join(lines) + '\n'); subprocess.run([sys.argv[1], i, o], check=True, stdout=subprocess.DEVNULL); got = o.read_text().split('\n')
    else: got = [second.answer(l) for l in lines]
    bad = 0
    for (name, (q, want)), g in zip(HAND.items(), got):
        if g != want: bad += 1; print('DIFFERENT', name, g, 'and not', want, q[:300])
    print(f'{len(lines)} questions by hand, {bad} different'); sys.exit(bad > 0)
if __name__ == '__main__': main()

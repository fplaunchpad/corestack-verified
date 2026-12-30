"""A second program for `evapotranspiration of a month` (entry 35), from the longitude and latitude of a pixel to the figure of each month.

It follows the words of experiments/coverage/images/rule_11.md, sections 2, 3, 4 and 6, and of what they name: rule_10.md, section 2, rule_8.md, section 3, and
rule_1.md, sections 1 and 2. Its author had read the README of native/image_places/month_et, et_asked.ml and et_format.ml, which say the form of a line, and the first
lines of runner_test.py, but not the arithmetic of the place, the proofs, model.py, chains.py or the other tests. It is a plain program in exact fractions, a test for another program, and proves nothing.

    python3 second.py IN OUT       one question in each line of IN, one answer in each line of OUT
    from second import answer      answer(line) gives the text of the answer

`answer(line, order='image')` takes the mean of the 16 cells of a whole degree in each weather image first and then the mean over the images, as rule 11, section 4
has it. The usual order, 'cell', takes the mean over the images for each stored cell first, as rule 10, section 2, step 2 has it.
"""
import datetime, re, sys
from fractions import Fraction as F
from math import floor

DAY = 86_400_000
LAST = 84_005
BILLION = 10 ** 9
NAMES = ('MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst '
         'SoilTMP0_10cm_inst Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst').split()
CODES = dict(NoQuestion=2, Window=11, Size=13, Scene=14, Time=15, Position=16, Block=17, Weather=18, Cells=19, Tree=20, Scale=21)


class Refused(Exception):
    pass


def refuse(name):
    raise Refused(name)


# --- the words of a line -------------------------------------------------------------------------------------------------------------------------------------------

class Words:
    def __init__(self, line):
        self.words, self.at = line.split(), 0

    def more(self):
        if self.at == len(self.words): refuse('NoQuestion')
        self.at += 1
        return self.words[self.at - 1]

    def number(self):
        word = self.more()
        if not re.fullmatch('-?[0-9]+', word): refuse('NoQuestion')
        return int(word)

    def maybe(self):
        if self.at < len(self.words) and self.words[self.at] == 'M':
            self.at += 1
            return None
        return self.number()

    def count(self):
        n = self.number()
        if n < 0 or n > len(self.words): refuse('NoQuestion')
        return n

    def choice(self, n):
        k = self.number()
        if not 0 <= k < n: refuse('NoQuestion')
        return k


def read(line):
    w, q = Words(line), {}
    way = w.choice(4)
    five = [w.number() for _ in range(5)]
    used = (2, 3, 1, 5)[way]
    if any(five[used:]) or way == 3 and five[4] not in (0, 1, 2): refuse('NoQuestion')
    q['windows'] = (way, five[:used])
    q['x'], q['y'] = w.number(), w.number()
    q['block'] = column, row, width, height = [w.number() for _ in range(4)]
    q['degree'], q['leave'] = w.choice(2) == 1, w.choice(2) == 1
    q['a'], q['b'] = w.number(), w.number()
    q['scenes'] = [(w.number(), [w.maybe() for _ in range(8)]) for _ in range(w.count())]
    cells = max(width, 0) * max(height, 0)
    images = w.count()
    if images and cells * 17 * images > len(w.words): refuse('NoQuestion')
    q['weather'] = [(w.number(), [[w.maybe() for _ in range(cells)] for _ in range(17)]) for _ in range(images)]
    trees = []
    for _ in range(w.count()):
        n = w.number()
        if n == -1:
            size = w.count()
            letters = [w.number() for _ in range(size)]
            if any(not 0 <= c < 256 for c in letters): refuse('NoQuestion')
            trees.append(bytes(letters))
            continue
        if n < 0 or n > len(w.words): refuse('NoQuestion')
        nodes = []
        for _ in range(n):
            nodes.append((w.number(),) if w.choice(2) == 0 else tuple(w.number() for _ in range(4)))
        trees.append(nodes)
    q['trees'] = trees
    if w.at != len(w.words): refuse('NoQuestion')
    return q


# --- rule 1, section 2 --------------------------------------------------------------------------------------------------------------------------------------------

def first_of_month(y, m):
    """The day on which month m of the year y begins. m can be above 12."""
    y, m = y + (m - 1) // 12, (m - 1) % 12 + 1
    return datetime.date(y, m, 1).toordinal() - datetime.date(1970, 1, 1).toordinal()


def windows(way, n):
    if way == 0:
        begin, end = n
        if not (0 <= begin <= LAST and 0 <= end <= LAST) or end < begin: refuse('Window')
        return [(begin, end)]
    if way == 1:
        y, m, count = n
        if not 1 <= m <= 12 or not 1970 <= y <= 2199: refuse('Window')
        # The last month that ends on or before the last day is November 2199.
        if (y * 12 + m - 1) + count - 1 > 2199 * 12 + 10: refuse('Window')
        if not 1 <= count <= 1000: refuse('Size')
        return [(first_of_month(y, m + k), first_of_month(y, m + k + 1)) for k in range(count)]
    if way == 2:
        y, = n
        if not 1970 <= y <= 2198: refuse('Window')
        return [(first_of_month(y, 7), first_of_month(y + 1, 7))]
    a, b, s, l, end = n
    if not (0 <= a <= LAST and 0 <= b <= LAST) or b < a or not 1 <= s <= 366 or not 1 <= l <= 366: refuse('Window')
    starts = range(a, b + 1, s)
    both = [(d, min(d + l, b) if end == 0 else d + l) for d in starts]
    if end == 2: both = [(d, e) for d, e in both if e <= b]
    if any(e > LAST for _, e in both): refuse('Window')
    if not 1 <= len(starts) <= 1000: refuse('Size')
    return both


# --- the trees of rule 8, section 3 --------------------------------------------------------------------------------------------------------------------------------

LOOSE = r'(?=[.]?[0-9])[0-9]*[.]?[0-9]*'
DECIMAL = r'-?[0-9]+(?:[.][0-9]+)?'


def exact(text, digits):
    """The number of a text in units of 10^-digits."""
    if not re.fullmatch(DECIMAL, text): refuse('Tree')
    head, _, tail = text.partition('.')
    if len(tail) > digits: refuse('Tree')
    size = int(head.lstrip('-') + tail.ljust(digits, '0'))
    return -size if text.startswith('-') else size


def from_text(raw):
    """The nodes of a stored text."""
    text = raw.decode('latin-1')
    if not text.endswith('\n'): refuse('Tree')
    lines, at, nodes = text[:-1].split('\n'), 0, []
    if len(lines) > 100_000: refuse('Tree')
    # What is still to come, the last first: the number of the node, its depth, the question that has to stand there, and where its place is written.
    waiting = [(1, 0, None, None)]
    questions = {}
    while waiting:
        k, depth, sign, parent = waiting.pop()
        if at == len(lines): refuse('Tree')
        line = lines[at]; at += 1
        if k == 1:
            m = re.fullmatch(rf'1\) root {LOOSE} {LOOSE} (-?{LOOSE}) \({LOOSE}\)( \*)?', line)
            if not m: refuse('Tree')
            value, star = m.group(1), m.group(2)
        else:
            m = re.fullmatch(rf'{"  " * depth}{k}\) (\S+) (<=|>) (\S+) {LOOSE} {LOOSE} (-?{LOOSE})( \*)?', line)
            if not m or m.group(2) != sign: refuse('Tree')
            name, limit, value, star = m.group(1), m.group(3), m.group(4), m.group(5)
            if sign == '<=':
                if name not in NAMES: refuse('Tree')
                questions[parent] = name, limit
                nodes[parent] = [NAMES.index(name), exact(limit, 9), len(nodes), None]
            else:
                if questions[parent] != (name, limit): refuse('Tree')
                nodes[parent][3] = len(nodes)
        here = len(nodes)
        if star:
            nodes.append((exact(value, 6),))
        else:
            nodes.append(None)
            waiting.append((2 * k + 1, depth + 1, '>', here))
            waiting.append((2 * k, depth + 1, '<=', here))
    if at != len(lines): refuse('Tree')
    return [tuple(n) for n in nodes]


def a_tree(given):
    nodes = from_text(given) if isinstance(given, bytes) else given
    if not 1 <= len(nodes) <= 100_000: refuse('Tree')
    named = [0] * len(nodes)
    for i, node in enumerate(nodes):
        if len(node) == 1:
            if abs(node[0]) > BILLION: refuse('Tree')
            continue
        feature, limit, first, second = node
        if not 0 <= feature <= 25 or abs(limit) > 10 ** 18: refuse('Tree')
        for to in (first, second):
            if not i < to < len(nodes): refuse('Tree')
            named[to] += 1
    if any(n != 1 for n in named[1:]): refuse('Tree')
    return nodes


def quotient(u, v):
    return F(u - v) / F(u + v) if u + v else F(0)


def features(pixel, quantities):
    b1, b2, b3, b4, b5, b6, b7, t = pixel
    return [None, quotient(b5, b6), quotient(b5, b4), quotient(b3, b5), F(3, 2) * (b5 - b4) / (b5 + b4 + F(1, 2)), quotient(b6, b5), quotient(b5, b7),
            (F(356, 1000) * b1 + F(130, 1000) * b2 + F(373, 1000) * b3 + F(85, 1000) * b4 + F(72, 1000) * b5 - F(18, 1000)) / F(1016, 1000),
            F(341802, 10 ** 8) * t + 149, *quantities]


def at_most(pixel, values, feature, limit):
    limit = F(limit, BILLION)
    if feature: return values[feature] <= limit
    # (2 B5 + 1 - root) / 2 <= limit says that the root is at least 2 B5 + 1 - 2 limit.
    b4, b5 = pixel[3], pixel[4]
    side = 2 * b5 + 1 - 2 * limit
    return side <= 0 or side * side <= (2 * b5 + 1) ** 2 - 8 * (b5 - b4)


def leaf(tree, pixel, values):
    at = 0
    while len(tree[at]) == 4:
        feature, limit, first, second = tree[at]
        at = first if at_most(pixel, values, feature, limit) else second
    return tree[at][0]


# --- the place and the weather, rule 11, sections 3 and 4 --------------------------------------------------------------------------------------------------------

def four_cells(x, y, degree):
    """The cells with a weight above 0, as (column, row, weight), in the grid of whole degrees or in that of GLDAS."""
    per = 1 if degree else 4
    c = per * (F(x, BILLION) + 180) - F(1, 2)
    l = per * (90 - F(y, BILLION)) - F(1, 2)
    k, r = floor(c), floor(l)
    right, down = c - k, l - r
    all_four = [(k, r + 1, (1 - right) * down), (k + 1, r + 1, right * down), (k, r, (1 - right) * (1 - down)), (k + 1, r, right * (1 - down))]
    return [cell for cell in all_four if cell[2] > 0]


def stored_cells(column, row, degree):
    if not degree: return [(column, row)]
    return [(4 * column + i, 4 * row + j) for j in range(4) for i in range(4)]


def mean(numbers):
    there = [n for n in numbers if n is not None]
    return F(sum(there)) / len(there) if there else None


def quantity(lists, block, cells, degree, leave, order):
    """One quantity at the pixel, from its list in each image of the 24 hours, or None."""
    first_column, first_row, width, _ = block
    over = under = 0
    for column, row, weight in cells:
        places = [(j - first_row) * width + i - first_column for i, j in stored_cells(column, row, degree)]
        if order == 'image': number = mean([mean([l[p] for p in places]) for l in lists])
        else: number = mean([mean([l[p] for l in lists]) for p in places])
        if number is None:
            if not leave: return None
            continue
        over += weight * number; under += weight
    return over / under if under else None


def solve(q, order):
    a, b, block = q['a'], q['b'], q['block']
    ways = windows(*q['windows'])
    if len(q['scenes']) > 400 or len(q['weather']) > 5000: refuse('Size')
    if any(n is not None and not 0 <= n <= 65_535 for _, pixel in q['scenes'] for n in pixel): refuse('Scene')
    times = [t for t, _ in q['weather']]
    if any(not 0 <= t <= 10 ** 13 for t in times + [t for t, _ in q['scenes']]) or any(t >= u for t, u in zip(times, times[1:])): refuse('Time')
    if abs(q['x']) > 180 * BILLION or abs(q['y']) > 60 * BILLION: refuse('Position')
    column, row, width, height = block
    if not (1 <= width <= 400 and 1 <= height <= 400 and 0 <= column and column + width <= 1440 and 0 <= row and row + height <= 600): refuse('Block')
    if any(n is not None and abs(n) > 10 ** 18 for _, lists in q['weather'] for l in lists for n in l): refuse('Weather')
    cells = four_cells(q['x'], q['y'], q['degree'])
    for c, r, _ in cells:
        for i, j in stored_cells(c, r, q['degree']):
            if not (column <= i < column + width and row <= j < row + height): refuse('Cells')
    if not 1 <= len(q['trees']) <= 1000: refuse('Tree')
    trees = [a_tree(t) for t in q['trees']]
    if not 1 <= a <= BILLION or not 1 <= b <= BILLION: refuse('Scale')

    values = []
    for t0, pixel in q['scenes']:
        day = [lists for t, lists in q['weather'] if t0 - DAY // 2 <= t < t0 + DAY // 2]
        value = None
        if None not in pixel and day:
            quantities = [quantity([lists[i] for lists in day], block, cells, q['degree'], q['leave'], order) for i in range(17)]
            if None not in quantities:
                f = features(pixel, [n / BILLION for n in quantities])
                value = F(sum(leaf(t, pixel, f) for t in trees), len(trees))
        values.append((t0, value))
    out = ['0']
    for begin, end in ways:
        inside = [v for t, v in values if begin * DAY <= t < end * DAY]
        there = [v for v in inside if v is not None]
        if there: out += [str(floor(sum(there) / len(there) * a / b + F(1, 2))), '0']
        else: out += ['M', '2' if inside else '1']
        out += [str(len(inside)), str(len(there))]
    return ' '.join(out)


def answer(line, order='cell'):
    try: return solve(read(line), order)
    except Refused as r: return str(CODES[r.args[0]])


if __name__ == '__main__':
    with open(sys.argv[1]) as i, open(sys.argv[2], 'w') as o:
        for line in i: o.write(answer(line) + '\n')

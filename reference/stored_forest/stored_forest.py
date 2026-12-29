"""Evapotranspiration from stored trees: a plain program for section 3 of experiments/coverage/images/rule_8.md.

    answer(question)          the answer, or {'refused': name}

README.md gives the form of a question and of its answer. Every number is a whole number or an exact fraction.
"""
import re
import sys
from fractions import Fraction

HALF_DAY = 12 * 60 * 60 * 1_000
WEATHER, PLACE, LEAF, TIME = 10**18, 10**12, 10**9, 10**14
BILLION = 10**9
NAMES = ['MSAVI', 'NDMI', 'NDVI', 'NDWI', 'SAVI', 'NDBI', 'NDIIB7', 'Albedo', 'LST',
         'Rainf_tavg', 'RootMoist_inst', 'SoilMoi0_10cm_inst', 'CanopInt_inst', 'AvgSurfT_inst', 'Qair_f_inst', 'Wind_f_inst', 'Psurf_f_inst', 'SoilTMP0_10cm_inst',
         'Qsb_acc', 'Swnet_tavg', 'Lwnet_tavg', 'Qg_tavg', 'Qh_tavg', 'Qle_tavg', 'SWdown_f_tavg', 'Tair_f_inst']


# A number that is used, and one that is not. `is_plain` looks at the points of the second kind.
USED, PLAIN = r'-?[0-9]+(?:\.[0-9]+)?', r'[0-9.]+'
ROOT = re.compile(rf'1\) root ({PLAIN}) ({PLAIN}) (-?{PLAIN}) \(({PLAIN})\)( \*)?')
LINE = re.compile(rf'( *)([1-9][0-9]*)\) ([^ ]+) (<=|>) ({USED}) ({PLAIN}) ({PLAIN}) (-?{PLAIN})( \*)?')
sys.set_int_max_str_digits(0)                            # the number of a node doubles with each step down


class Refused(Exception):
    """The question is refused. The text is the name."""


def refuse_if(bad, name):
    if bad:
        raise Refused(name)


def outside(v, low, high):
    return not low <= v <= high


def is_wrong_node(node, own, count):
    if len(node) == 1:
        return outside(node[0], -LEAF, LEAF)
    feature, limit, first, second = node
    return outside(feature, 0, 25) or outside(limit, -WEATHER, WEATHER) or any(outside(to, own + 1, count - 1) for to in (first, second))


def is_wrong_tree(tree):
    if tree is None or outside(len(tree), 1, 100_000) or any(is_wrong_node(node, own, len(tree)) for own, node in enumerate(tree)):
        return True
    named = [to for node in tree if len(node) == 4 for to in node[2:]]
    return sorted(named) != list(range(1, len(tree)))    # each node but node 0 once


def is_plain(word):
    return word.count('.') <= 1 and word.strip('-') != '.'


def scaled(word, places):
    """The decimal number in units of its last allowed place, or None when it has more places."""
    whole, _, rest = word.partition('.')
    return None if len(rest) > places or not re.fullmatch(USED, word) else int(whole + rest.ljust(places, '0'))


def nodes_of(text, names):
    """The list of nodes that a text says, in the order of its lines, or None when the form is another one.

    `waiting` holds the lines that have to come, the next one last: the number of the node, its steps
    from the root, and its parent in the list. A split has the name and the limit of its first child
    until its second child is read."""
    if not text.endswith('\n'):
        return None
    lines = text[:-1].split('\n')
    waiting, nodes = [(1, 0, None)], []
    for line in lines:
        if not waiting:
            return None
        k, steps, parent = waiting.pop()
        found = (ROOT if k == 1 else LINE).fullmatch(line)
        if not found:
            return None
        if k == 1:
            *unused, value, inside, star = found.groups()
            unused.append(inside)
        else:
            blanks, number, name, sign, limit, *unused, value, star = found.groups()
            if len(blanks) != 2 * steps or number != str(k) or name not in names or sign != ('>' if k % 2 else '<='):
                return None
            if k % 2 == 0:
                nodes[parent] = [name, limit, len(nodes)]
            elif nodes[parent][:2] != [name, limit]:
                return None
            else:
                limit = scaled(limit, 9)
                if limit is None:
                    return None
                nodes[parent] = [names.index(name), limit, nodes[parent][2], len(nodes)]
        if not all(map(is_plain, [*unused, value])):
            return None
        if star:
            leaf = scaled(value, 6)
            if leaf is None:
                return None
            nodes.append([leaf])
        else:
            waiting += [(2 * k + 1, steps + 1, len(nodes)), (2 * k, steps + 1, len(nodes))]
            nodes.append(None)
    return None if waiting else nodes


def ratio(u, v):
    return Fraction(u - v, u + v) if u + v else Fraction(0)


def features_of(pixel, quantities):
    """The features 1 to 25. Feature 0 has a root and is None here."""
    b1, b2, b3, b4, b5, b6, b7, t = pixel
    return [None, ratio(b5, b6), ratio(b5, b4), ratio(b3, b5), Fraction(3 * (b5 - b4), 2 * (b5 + b4) + 1), ratio(b6, b5), ratio(b5, b7),
            Fraction(356 * b1 + 130 * b2 + 373 * b3 + 85 * b4 + 72 * b5 - 18, 1_016), Fraction(341_802 * t, 10**8) + 149, *(each / BILLION for each in quantities)]


def is_at_most(feature, limit, features, pixel):
    limit = Fraction(limit, BILLION)
    if feature:
        return features[feature] <= limit
    b4, b5 = pixel[3], pixel[4]
    s = 2 * b5 + 1 - 2 * limit
    return s <= 0 or s * s <= (2 * b5 - 1)**2 + 8 * b4


def number_of_tree(tree, features, pixel):
    at = 0
    while len(tree[at]) == 4:
        feature, limit, first, second = tree[at]
        at = first if is_at_most(feature, limit, features, pixel) else second
    return tree[at][0]


def quantity_at(images, k, place, short):
    """Quantity k at the pixel, or None. `images` are those of the 24 hours."""
    x1, x2, y1, y2, x, y = place
    top = under = 0
    for cell, weight in enumerate(((x2 - x) * (y2 - y), (x - x1) * (y2 - y), (x2 - x) * (y - y1), (x - x1) * (y - y1))):
        if weight == 0:
            continue
        numbers = [quantities[k][cell] for _, quantities in images if quantities[k][cell] is not None]
        if numbers:
            top += weight * Fraction(sum(numbers), len(numbers))
            under += weight
        elif short == 'none':
            return None
    return top / under if under else None


def forest(pixel, time, images, place, zones, forests, short, a, b, names=NAMES):
    if len(pixel) != 8 or len(place) != 6 or short not in ('none', 'leave') or any(len(quantities) != 17 or any(len(each) != 4 for each in quantities) for _, quantities in images) \
            or any(len(node) not in (1, 4) for _, trees in forests for tree in trees if type(tree) is list for node in tree) \
            or any(type(tree) is str for _, trees in forests for tree in trees) and (len(names) != 26 or len(set(names)) != 26):
        raise ValueError('no question')
    refuse_if(len(images) > 100 or len(zones) > 20 or len(forests) > 20, 'Size')
    refuse_if(any(v is not None and outside(v, 0, 65_535) for v in pixel), 'Scene')
    times = [t for t, _ in images]
    refuse_if(any(outside(t, -TIME, TIME) for t in [time, *times]) or any(t >= after for t, after in zip(times, times[1:])), 'Time')
    refuse_if(any(v is not None and outside(v, -WEATHER, WEATHER) for _, quantities in images for each in quantities for v in each), 'Weather')
    x1, x2, y1, y2, x, y = place
    refuse_if(any(outside(v, -PLACE, PLACE) for v in place) or x1 >= x2 or y1 >= y2 or outside(x, x1, x2) or outside(y, y1, y2), 'Place')
    named = [zone for zone, _ in forests]
    refuse_if(any(outside(zone, 1, 100) for zone in zones + named) or len(set(zones)) < len(zones) or len(set(named)) < len(named), 'Zone')
    forests = [(zone, [nodes_of(tree, names) if type(tree) is str else tree for tree in trees]) for zone, trees in forests]
    refuse_if(any(outside(len(trees), 1, 1_000) or any(map(is_wrong_tree, trees)) for _, trees in forests), 'Tree')
    refuse_if(outside(a, 1, 10**9) or outside(b, 1, 10**9), 'Scale')

    if not zones:
        return [None, 1, None]
    zone = zones[0]
    trees = dict(forests).get(zone)
    if trees is None:
        return [None, 2, zone]
    if None in pixel:
        return [None, 3, zone]
    of_the_day = [image for image in images if time - HALF_DAY <= image[0] < time + HALF_DAY]
    if not of_the_day:
        return [None, 4, zone]
    quantities = [quantity_at(of_the_day, k, place, short) for k in range(17)]
    if None in quantities:
        return [None, 5, zone]
    features = features_of(pixel, quantities)
    total = sum(number_of_tree(tree, features, pixel) for tree in trees)
    return [(2 * total * a + len(trees) * b) // (2 * len(trees) * b), 0, zone]


def answer(question):
    arguments = dict(question)
    if arguments.pop('question') != 'forest':
        raise ValueError('no such question')
    try:
        return {'answer': forest(**arguments)}
    except Refused as why:
        return {'refused': str(why)}

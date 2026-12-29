"""Made-up questions for from_images.py, and what they reach.

    python made_up_images.py [SEED [COUNT [KIND]]]
    python made_up_images.py SEED COUNT KIND --write
    python made_up_images.py SEED COUNT KIND --large

The kinds are `label`, `water` and `trees`. Prints how often each case occurs in COUNT (default
2,000) questions of a kind, and ends with an error when a case of the list occurs less than 20
times in 2,000. With --write it prints one line of JSON for each question, with its answer.
With --large it asks instead the few questions of `large`, which have up to 100,001 images.

`again` works out each answer a second way: with the calendar of `datetime`, by the local date
of each image, and with its own counts and steps. `questions` stops with an error when the
answer is another one, or when a refusal is not the one that was built in.
"""
import json
import random
import sys
from collections import Counter
from datetime import date, datetime, timedelta
from fractions import Fraction
from itertools import combinations, groupby
from math import floor

import from_images
import made_up as mu
from made_up import GAPS, M, TOP, put, put_in, said

EPOCH = datetime(1970, 1, 1)
MS = timedelta(milliseconds=1)
DAY = 86_400_000
LAST_TIME = 10**13
BAND = 10**9
ALL_CLOUDS = 10**8
LISTS = {'label': ('scenes', 'classes'), 'water': ('radar', 'scenes', 'classes'), 'trees': ('classes',)}
MOST = {'scenes': 10_000, 'radar': 100_000, 'classes': 100_000}
MONTHS = ('July', 'August', 'September', 'October', 'November', 'December', 'January', 'February', 'March', 'April', 'May', 'June')
RADAR_MONTHS, WET_MONTHS = MONTHS[:4], MONTHS[4:]


# ------------------------------------------------ the second way

def local(time, zone):
    return EPOCH + timedelta(milliseconds=time, minutes=zone)


def in_year(y, with_30_june=False):
    last = date(y + 1, 6, 30 if with_30_june else 29)
    return lambda moment: date(y, 7, 1) <= moment.date() <= last


def in_month(y, name):
    number = (MONTHS.index(name) + 6) % 12 + 1
    its_year = y if number > 6 else y + 1
    return lambda moment: (moment.year, moment.month) == (its_year, number) == ((moment + timedelta(1)).year, (moment + timedelta(1)).month)


def exact_index(p, q):
    if M in (p, q) or min(p, q) < 0:
        return M
    return Fraction(10**6 * (p - q), p + q) if p + q else Fraction(0)


def of_largest(pairs):
    known = [v for v in (exact_index(p, q) for p, q in pairs) if v is not None]
    return floor(max(known) + Fraction(1, 2)) if known else M


def wet_index(images):
    return of_largest([(b3, b8) for _, b3, _, b8 in images])


def green(images):
    return of_largest([(b8, b4) for _, _, b4, b8 in images])


def leaders(values):
    """The most frequent of the known values, from low to high."""
    runs = [(c, len(list(run))) for c, run in groupby(sorted(v for v in values if v is not None))]
    return [c for c, n in runs if n == max(n for _, n in runs)]


def usual(images):
    return (leaders([c for _, c in images]) or [M])[0]


def votes_of_radar(images):
    return [M if vv is None else 0 if vv > -16_000_001 else 1 for _, vv in images]


def radar_vote(images):
    votes = votes_of_radar(images)
    yes, no = votes.count(1), votes.count(0)
    return M if yes + no == 0 else int(yes > no)


def wet_vote(images):
    return 0 if not images else {M: M, 0: 1}.get(usual(images), 0)


def counts(image, cloud):
    return image[1] is not None and image[1] <= cloud - 1


def is_seen(image):
    """By the binary digits of `QA60`, of which bit 0 is the last."""
    return image[2] is not None and f'{image[2]:016b}'[-12:-10] == '00'


def through_clouds(images, cloud):
    """The scenes that count, as time and three bands."""
    return [[image[0], *(image[3:] if is_seen(image) else [M] * 3)] for image in images if counts(image, cloud)]


def windows(kind, y, cloud=0):
    """Name, list, which local moments are in it, and what is made of its images."""
    if kind == 'trees':
        return [('the year', 'classes', in_year(y, True), usual)]
    if kind == 'label':
        return [('the year', 'classes', in_year(y), usual), ('the year', 'scenes', in_year(y), lambda images: (wet_index(through_clouds(images, cloud)), green(through_clouds(images, cloud))))]
    return [*[(name, 'radar', in_month(y, name), radar_vote) for name in RADAR_MONTHS], *[(name, 'classes', in_month(y, name), wet_vote) for name in WET_MONTHS],
            ('the year', 'scenes', in_year(y), lambda images: wet_index(through_clouds(images, cloud)))]


def inside(q, which, belongs):
    return [image for image in q[which] if belongs(local(image[0], q['zone']))]


def figures_again(kind, q):
    return [value(inside(q, which, belongs)) for _, which, belongs, value in windows(kind, q['y'], q.get('cloud', 0))]


def steps_again(start, figures, steps):
    label, last, states, distances = start, 0, [], []
    for number, (among, place, test, limit, to, gap) in enumerate(steps, 1):
        v, state = figures[place - 1], 1
        if label is None or label not in among:
            state = 5 if label is None else 0
        elif v is None:
            state = {'stay': 3, 'drop': 4}[gap]
        elif (v > limit) - (v < limit) in mu.HOLDS[test]:
            state = 2
        label, last = {2: (to, number), 4: (M, number)}.get(state, (label, last))
        states.append(state)
        distances.append(v - limit if state in (1, 2) else M)
    return {'label': label, 'last': last, 'states': states, 'distances': distances}


def count_again(votes, needs, gap):
    yes, no = (sum(v is not None and v == u for v in votes) for u in (1, 0))
    missing = len(votes) - yes - no
    result, reason = mu.by_the_words(yes, no, missing, lambda c: needs[c - 1], gap)
    return {'answer': result, 'reason': reason, 'yes': yes, 'no': no, 'missing': missing,
            'need': M if reason in (1, 2) else needs[(yes + no if gap == 'skip' else len(votes)) - 1]}


def beyond(v, low, high):
    return v is not None and (v < low or v > high)


def refusal_again(kind, q):
    """The name of the first refusal that holds, or None."""
    images = [(which, image) for which in LISTS[kind] for image in q[which]]
    checks = []
    if kind == 'label':
        n = 3 + len(q['figures'])
        checks += [('Size', n > 100 or len(q['steps']) > 100), ('Label', beyond(q['start'], 0, 255)), ('Figure', any(beyond(v, -TOP, TOP) for v in q['figures'])),
                   ('Step', any(not 1 <= len(among) <= 256 or min(*among, to) < 0 or max(*among, to) > 255 or not 1 <= place <= n or beyond(limit, -TOP, TOP)
                                for among, place, _, limit, to, _ in q['steps']))]
    if kind == 'trees':
        checks += [('Year', beyond(q['y'], 2000, 2199) or any(beyond(q[name], 2000, 2200) for name in ('last', 'from_world', 'from_sat'))),
                   ('Class', any(beyond(q[name], 0, 255) for name in ('glc0', 'glc1', 'sat'))), ('Need', any(beyond(v, 1, 3) for v in q['needs']))]
    checks += [('Year', beyond(q['y'], 1970, 2199)), ('Zone', beyond(q['zone'], -720, 840)), ('Size', any(len(q[which]) > MOST[which] for which in LISTS[kind])),
               ('Time', any(beyond(image[0], 0, LAST_TIME) for _, image in images)),
               ('Value', beyond(q.get('cloud'), 0, ALL_CLOUDS) or any(beyond(image[1], -TOP, TOP) for which, image in images if which == 'radar') or any(
                   beyond(image[1], 0, ALL_CLOUDS) or beyond(image[2], 0, 65_535) or any(beyond(v, -BAND, BAND) for v in image[3:]) for which, image in images if which == 'scenes')),
               ('Class', any(beyond(image[1], 0, 255) for which, image in images if which == 'classes'))]
    return next((name for name, holds in checks if holds), None)


def again(kind, q):
    """The answer to a question, worked out apart from from_images.py and image_labels.py."""
    refused = refusal_again(kind, q)
    if refused:
        return {'refused': refused}
    found = figures_again(kind, q)
    if kind == 'label':
        its_usual, (wet, its_green) = found
        return {'usual': its_usual, 'wet index': wet, 'green': its_green, **steps_again(q['start'], [its_usual, wet, its_green, *q['figures']], q['steps'])}
    if kind == 'water':
        *votes, wet = found
        seasons = [count_again(four, [need] * 4, q['gap'])['answer'] for four, need in ((votes[:4], 3), (votes[4:8], 2), (votes[8:], 2))]
        steps = [([0], 1, 'equal', 1, 2, q['dry']), ([0, 2], 2, 'equal', 1, 3, 'stay'), ([0, 2, 3], 3, 'equal', 1, 4, 'stay'), ([2, 3, 4], 4, 'below', 150_000, 0, 'stay')]
        return {'votes': votes, 'wet index': wet, **steps_again(0, [*seasons, wet], steps), 'seasons': seasons}
    world, y = found[0], q['y']
    years = [M if c is None else int(c in range(51, 93)) for c in (q['glc0'], q['glc1'])][:max(0, q['last'] - y + 1)]
    products = [count_again(years, [1, 1], q['bands'])['answer'] if years else 'out',
                'out' if q['from_world'] > y else M if world is None else int(world == 1), 'out' if q['from_sat'] > y else M if q['sat'] is None else int(q['sat'] in (6, 13))]
    return {'world': world, **count_again([v for v in products if v != 'out'], q['needs'], q['gap']), 'products': products}


# ------------------------------------------------ made-up images

def moment(y, m, d, zone):
    """The first moment of a day of the local clock."""
    return (datetime(y, m, d) - EPOCH) // MS - zone * 60_000


def span(y, zone, name, with_30_june=False):
    """The first moment of a window and the first after it."""
    if name == 'the year':
        return moment(y, 7, 1, zone), moment(y + 1, 6, 30, zone) + DAY * with_30_june
    number = (MONTHS.index(name) + 6) % 12 + 1
    its_year = y if number > 6 else y + 1
    following = (its_year, number + 1) if number < 12 else (its_year + 1, 1)
    return moment(its_year, number, 1, zone), moment(*following, 1, zone) - DAY


def time_in(r, low, high):
    if high - low > 300 * DAY and r.random() < 0.12:     # 29 February, or 1 March
        return low + 243 * DAY + r.choice([0, DAY - 1, r.randrange(DAY)])
    return r.choice([low, high - 1, low, high - 1, r.randrange(low, high), low + r.randrange(DAY)])


def time_out(r, low, high):
    """Not in the window. In water it can be in the window of another month."""
    return max(0, r.choice([low - 1, low - 1, low - 1, high, high, high, high + r.randrange(DAY), low - r.randint(1, DAY), high + 400 * DAY]))


def class_values(r, c):
    """Classes of which c is the most frequent, the lowest at a tie. For M none is known."""
    if c is None:
        return [M] * r.choice([0, 0, 0, 1, 1, 2])
    k = r.choice([1, 1, 2, 3])
    values = [c] * k
    if r.random() < 0.4 and c < 255:
        values += [min(255, c + r.choice([1, 2, 5]))] * k
    if r.random() < 0.3 and k > 1:
        values.append(r.choice([v for v in (0, 1, 7, 255) if v not in values]))
    return values + [M] * r.choice([0, 0, 0, 1, 4])


def bands(r, v, which):
    """Bands 3, 4 and 8 with this index in millionths, and one band missing: exactly, a half
    below it, which is rounded up, or hardly less than a half above it."""
    way = r.random()
    if v == 0 and way < 0.6:
        p = q = 0
    elif way < 0.5:
        k = r.choice([1, 1, 7, 400])
        p, q = k * (10**6 + v), k * (10**6 - v)
    elif way < 0.8:
        p, q = 2 * 10**6 + 2 * v - 1, 2 * 10**6 - 2 * v + 1
    else:
        p, q = 100 * (2 * 10**6 + 2 * v + 1) - 1, 100 * (2 * 10**6 - 2 * v - 1) + 1
    return [M, q, p] if which == 'green' else [p, M, q]


def scene_values(r, wet, its_green):
    """Scenes in a window with these two figures."""
    if wet is None and its_green is None and r.random() < 0.6:
        return []
    values = [bands(r, v, which) for v, which in ((wet, 'wet'), (its_green, 'green')) if v is not None]
    for _ in range(r.choice([0, 0, 1, 2])):
        b3, b4, b8 = (r.choice([0, 1, 5, 800, 1500, 3000, BAND, r.randint(0, 5000)]) for _ in range(3))
        nothing = r.choice([M, M, -1, -BAND])
        if wet is None and its_green is None:
            b8 = nothing
        elif wet is None:
            b3 = nothing
        elif its_green is None:
            b4 = nothing
        if wet is not None and (exact_index(b3, b8) or 0) > wet - 1:              # it has to be lower
            b3 = r.choice([M, -1])
        if its_green is not None and (exact_index(b8, b4) or 0) > its_green - 1:
            b4 = r.choice([M, -1])
        values.append([b3, b4, b8])
    return values


HIGH_SCENES = ([900, 100, 900], [900, 0, 100], [0, 100, 900], [BAND, 1, 0], [5, 5, M])
HIDDEN = ('share at', 'share above', 'share missing', 'bit 10', 'bit 11', 'both bits', '`QA60` missing')


def a_cloud(r, wet, its_green):
    """The setting. With 0 no scene counts, so there can be no figure."""
    if wet is None and its_green is None and r.random() < 0.45:
        return 0
    return r.choice([10_000_000, 10_000_000, 1, ALL_CLOUDS, ALL_CLOUDS, r.randint(2, ALL_CLOUDS)])


def seen(r, cloud):
    """A share and `QA60` of a scene that counts and is clear. With a `cloud` of 0 it does not count."""
    share = r.choice([cloud - 1, cloud - 1, r.randrange(cloud), 0]) if cloud else 0
    return [share, r.choice([0, 1 << 9, 1 << 12, 1 << 9, 1 << 12, 1023, 61_440, r.randrange(65_536) & ~3072])]


def hidden(r, cloud, how):
    """A share and `QA60` of a scene that gives no index, for one of the causes alone."""
    share, qa60 = seen(r, cloud)
    if how.startswith('share'):
        above = cloud + r.choice([1, 1, 1, 10**6])
        return [{'share at': cloud, 'share above': above if above <= ALL_CLOUDS else cloud, 'share missing': M}[how], qa60]
    return [share, {'bit 10': qa60 | 1024, 'bit 11': qa60 | 2048, 'both bits': qa60 | 3072, '`QA60` missing': M}[how]]


def scenes(r, q, wet, its_green, low, high, turn):
    """The list with these two figures, and often a scene in the window with larger ones that
    is not seen."""
    cloud = q['cloud'] = a_cloud(r, wet, its_green)
    found = images(r, [[*seen(r, cloud), *v] for v in scene_values(r, wet, its_green)], low, high, [[*seen(r, cloud), *v] for v in HIGH_SCENES])
    if r.random() < (0.6 if found else 0.8 if cloud == 0 else 0.15):
        how = HIDDEN[turn % 7] if cloud else r.choice(['share at', 'share at', 'share above'])
        found.append([r.randrange(low, high), *hidden(r, cloud, how), *r.choice([[900, 0, 100], [BAND, 0, 1]])])
    if found and r.random() < 0.1:                       # not seen for two causes
        found.append([r.randrange(low, high), r.choice([M, ALL_CLOUDS]), r.choice([M, 1024, 3072]), 900, 0, 100])
    r.shuffle(found)
    return found


def images(r, values, low, high, others):
    """Values at moments of a window, and sometimes one of `others` beside it."""
    found = [[time_in(r, low, high), *v] for v in values]
    if r.random() < 0.65:
        found.append([time_out(r, low, high), *r.choice(others)])
    r.shuffle(found)
    return found


def a_year_and_zone(r, turn):
    return (r.choice([1970, 2199, 1999, 2015, 2016, 2022, 2023, 2023, 2099, r.randint(1970, 2199)]),
            (0, 330, -720, 840, r.randint(-719, 839))[turn % 5])


ENTRIES = {
    87: [([5], 4, 'least', 30_000_000, 6, 'stay'), ([5], 3, 'below', 150_000, 7, 'stay'), ([6], 3, 'below', 300_000, 7, 'stay')],
    88: [([0], 1, 'equal', 6, 1, 'drop'), ([1], 2, 'above', 250_000, 0, 'stay'), ([1], 3, 'above', 500_000, 0, 'stay')],
    89: [([0], 1, 'equal', 7, 7, 'drop')], 90: [([8], 1, 'equal', 5, 12, 'stay')], 92: [([2, 3, 4], 2, 'below', 150_000, 0, 'stay')]}
WHICH = (87, 88, 90, 92, 0, 87, 88, 89, 90, 92, 87, 0, 88, 87, 90, 92, 89, 88, 0, 87)      # 0 for made-up steps


LOW, STEEP = (M, M, 29_999_999, 29_999_999, 12_000_000), (30_000_000, 30_000_001)
OF_87 = [                         # start, slopes, `green`
    (5, LOW, 149_999), (5, LOW, 150_000), (5, LOW, 150_001), (5, LOW, M), (5, STEEP, 299_999), (5, STEEP, 300_000), (6, STEEP + LOW, 300_001), (5, STEEP, M), (M, LOW, 0)]
OF_88 = [                         # `usual`, `wet index`, `green`
    (6, 249_999, 499_999), (6, 250_000, 500_000), (6, M, 500_001), (6, 250_000, M), (6, 250_001, 500_001), (5, 0, 0), (M, M, M)]


def make_label(r, turn):
    y, zone = a_year_and_zone(r, turn // 20 + turn)
    entry = WHICH[turn % 20]
    number = turn // 20 * WHICH.count(entry) + WHICH[:turn % 20].count(entry)     # counts the questions of this entry
    its_usual = r.choice([0, 1, 4, 5, 6, 7, 255, M])
    wet, its_green, more = *r.choice([(M, M), (M, 200_000), (0, M), (-1, -1), (r.randint(-400_000, 400_000), 0)]), []
    if entry == 87:
        start, slopes, its_green = OF_87[number % len(OF_87)]
        start, more = 7 if start == 6 and number // 9 % 8 == 7 else start, [r.choice(slopes)]
        wet = M if its_green is None else wet
    elif entry == 88:
        start, (its_usual, wet, its_green) = 0, OF_88[number % len(OF_88)]
    elif entry == 89:
        start, its_usual = 0, (6, 7, 8, M)[number % 4]
    elif entry == 90:
        start, its_usual = ((8, 4), (8, 5), (8, M), (9, 5), (M, 5))[number % 5]
    elif entry == 92:
        start, wet = ((2, 149_999), (3, 150_000), (4, 150_001), (3, M), (0, 149_999), (M, 0))[number % 6]
    else:
        start = r.choice([0, 5, 6, 7, 255, M])
    low, high = span(y, zone, 'the year')
    q = {'y': y, 'zone': zone, 'start': start, 'figures': more, 'steps': ENTRIES.get(entry, []),
         'classes': images(r, [[c] for c in class_values(r, its_usual)], low, high, [[0], [5], [6], [7], [M]])}
    q['scenes'] = scenes(r, q, wet, its_green, low, high, turn)
    if its_usual is None and r.random() < 0.25:
        q['classes'] = []
    if entry:
        return q
    more = q['figures'] = [M if r.random() < 0.2 else mu.draw(r, -TOP, TOP, (-1, 0, 5)) for _ in range({0: 0, 1: 0, 2: 97, 3: 97}.get(number % 10, r.choice([0, 1, 2, 5])))]
    first, (second, third) = figures_again('label', q)
    figures = [first, second, third, *more]
    labels = r.choice([(0, 1), (5, 6, 7), (0, 255), (0, 2, 3, 4)])
    steps = []
    for step in range({1: 0, 4: 0, 5: 100, 6: 100}.get(number % 10, r.choice([10, 12, 15]))):
        place = len(figures) if number % 10 in (2, 3) and step == 0 else r.choice([1, 2, 3, r.randint(1, len(figures))])
        v = figures[place - 1]
        limit = max(-TOP, min(TOP, (v or 0) + r.choice([-1, 0, 1])))
        steps.append((r.choice([list(labels), list(labels), [r.choice(labels)], [*labels, labels[0]]]), place, r.choice(mu.TESTS), limit, r.choice(labels), r.choice(['stay'] * 4 + ['drop'])))
    q.update(start=r.choice([*labels, *labels, *labels, M]), steps=steps)
    return q


def make_water(r, turn):
    y, zone = a_year_and_zone(r, turn)
    wanted = mu.make_water(r, turn)                      # the votes for each three seasons
    q = {'y': y, 'zone': zone, 'gap': wanted['gap'], 'dry': wanted['dry'], 'radar': [], 'scenes': [], 'classes': []}
    for name, vote in zip(RADAR_MONTHS, wanted['radar']):
        yes, no = (lambda: r.choice([-16_000_001, -16_000_001, -20_000_000, -TOP])), (lambda: r.choice([-16_000_000, -16_000_000, 0, TOP]))
        values = {1: [[yes()], [yes(), yes(), no()], [yes(), M]], 0: [[no()], [yes(), no()], [yes(), no()], [no(), no(), yes()], [no(), M, M]], M: [[], [], [M], [M, M]]}[vote]
        q['radar'] += images(r, [[v] for v in r.choice(values)], *span(y, zone, name), [[yes()], [no()], [M]])
    for name, vote in zip(WET_MONTHS, wanted['wet']):
        values = class_values(r, 0) if vote else [M] * r.choice([1, 1, 2]) if vote is None else r.choice([[], [], class_values(r, r.choice([1, 2, 5, 6, 8, 255]))])
        q['classes'] += images(r, [[c] for c in values], *span(y, zone, name), [[0], [0], [1], [M]])
    wet = r.choice([M, M, 149_999, 150_000, 150_001, 149_999, 150_000, 0, -1, -900_000, 600_000])
    q['scenes'] = scenes(r, q, wet, r.choice([M, 100_000]) if wet is not None or turn % 3 == 0 else M, *span(y, zone, 'the year'), turn)
    if turn % 7 == 0:
        q[r.choice(LISTS['water'])] = []
    for which in LISTS['water']:
        r.shuffle(q[which])
    return q


def make_trees(r, turn):
    q = mu.make_trees(r, turn)
    world = q.pop('world')
    if turn % 12 == 0:                                   # 2100 is no leap year
        more = 2099 - q['y']
        q.update(y=2099, **{name: max(2000, min(2200, q[name] + more)) for name in ('last', 'from_world', 'from_sat')})
    q['zone'] = (0, 330, -720, 840, r.randint(-719, 839))[turn % 5]
    q['classes'] = images(r, [[c] for c in class_values(r, world)], *span(q['y'], q['zone'], 'the year', True), [[0], [1], [M]])
    return q


# ------------------------------------------------ what a question and its answer are

ZONES = ('0', '330', '-720', '840', 'another')
MOMENTS = ('the last moment before', 'the first moment', 'the last moment', 'the first moment after')


def zone_name(zone):
    return str(zone) if str(zone) in ZONES else 'another'


def leap(y):
    return (date(y + 1, 1, 1) - date(y, 1, 1)).days == 366


def look_at_windows(tags, kind, q):
    y, zone = q['y'], q['zone']
    tags.add(f'the zone is {zone_name(zone)}')
    tags.add('y + 1 is a leap year' if leap(y + 1) else 'y + 1 is 2100 or 2200, no leap year' if (y + 1) % 100 == 0 else 'y + 1 is no leap year')
    if leap(y):
        tags.add('y is a leap year')
    for v in (1970, 2000, 2199):
        if y == v:
            tags.add(f'y is {y}')
    for which in LISTS[kind]:
        times = [image[0] for image in q[which]]
        if not times:
            tags.add(f'`{which}` is empty')
        if times != sorted(times):
            tags.add(f'`{which}` is not in the order of time')
        if len(set(times)) < len(times):
            tags.add(f'two images of `{which}` at one moment')
    for name, which, belongs, value in windows(kind, y, q.get('cloud', 0)):
        where = f'{name}, `{which}`' if kind == 'label' else name
        low, high = span(y, zone, name, kind == 'trees')
        there = inside(q, which, belongs)
        v = value(there)
        on_last_day = []
        for image in q[which]:
            spots = [spot for spot, time in zip(MOMENTS, (low - 1, low, high - 1, high)) if image[0] == time]
            for spot in spots:
                tags.add(f'{where}: an image at {spot}, zone {zone_name(zone)}')
                other = [i for i in there if i is not image] if image in there else [*there, image]
                if value(other) != v:
                    tags.add(f'{where}: an image at {spot} decides')
            if kind != 'trees' and high <= image[0] < high + DAY:
                on_last_day.append(image)
            day = local(image[0], zone)
            if (day.month, day.day) == (2, 29) and image in there:
                tags.add(f'{where}: an image on 29 February in it')
            if name == 'February' and day.year == y + 1 and day.month == 2 and day.day >= 28:
                tags.add(f'an image on {day.day} February, ' + ('leap year' if leap(y + 1) else 'no leap year'))
            if name == 'the year' and (day.month, day.day) == (6, 30) and day.year in (y, y + 1):
                tags.add(f'{where}: an image on 30 June of y' + (' + 1' if day.year > y else ''))
                if kind == 'trees' and image in there and value([i for i in there if i is not image]) != v:
                    tags.add('30 June of y + 1 decides')
        if on_last_day:
            tags.add(f'{where}: an image on the day after it')
            if value([*there, *on_last_day]) != v:
                tags.add(f'{where}: the day after it would change it')
        if name != 'the year':
            values = votes_of_radar(there) if which == 'radar' else [c for _, c in there]
            known = [u for u in values if u is not None]
            tags.add(f'{name}, ' + ('no image' if not there else 'all missing' if not known else f'the vote is {v}'))
            if known and len(known) < len(values):
                tags.add(f'`{which}`, a month with a missing image and another')
            top = leaders(values)
            if len(top) > 1:
                tags.add(f'{name}, a tie')
                if which == 'classes':
                    tags.add('a tie of Dynamic World ' + ('with water' if 0 in top else 'without water'))
        elif which == 'classes':
            look_at_usual(tags, q, there)
        else:
            look_at_indices(tags, kind, q, there)


def look_at_usual(tags, q, there):
    known = [image for image in there if image[1] is not None]
    top = leaders([c for _, c in there])
    if not known:
        tags.add('the class: ' + ('images, none known' if there else 'images outside only' if q['classes'] else 'no image'))
        return
    tags.add('the class: ' + ('a tie' if len(top) > 1 else 'one leader'))
    if len(known) < len(there):
        tags.add('the class: a missing image beside others')
        if len(there) - len(known) > sum(c == top[0] for _, c in known):
            tags.add('the class: more missing than votes for it')
    if len(top) > 1 and max(known)[1] != top[0]:
        tags.add('the class: a tie, and the last image has another one')
    if top[0] in (0, 255):
        tags.add(f'the class is {top[0]}')


def look_at_clouds(tags, kind, q, there):
    """What decides: a figure is another one without this scene, or with it as it would be seen."""
    cloud, plain = q['cloud'], through_clouds(there, q['cloud'])

    def figures_of(its):
        return (wet_index(its), green(its)) if kind == 'label' else wet_index(its)

    base = figures_of(plain)
    for k, image in enumerate(there):
        time, share, qa60, *its_bands = image
        counting, clear = counts(image, cloud), is_seen(image)
        if counting and clear:
            if figures_of(through_clouds(there[:k] + there[k + 1:], cloud)) != base:
                if share == cloud - 1:
                    tags.add('clouds: a share one below `cloud` decides')
                if share >= 10_000_000 and cloud == ALL_CLOUDS:
                    tags.add('clouds: `cloud` is 10^8, and a scene of 10% or more decides')
                for bit in (9, 12):
                    if qa60 == 1 << bit:
                        tags.add(f'clouds: bit {bit} alone is set, and the scene decides')
        elif figures_of([*plain, [time, *its_bands]]) != base:
            tags.add('clouds: a scene that is not seen would have the largest index')
            if clear:
                tags.add('clouds: a scene that does not count would have the largest index')
                tags.add('clouds: ' + ('a missing share' if share is None else 'a share at `cloud`' if share == cloud else 'a share one above `cloud`' if share == cloud + 1
                                       else 'a share far above `cloud`') + ' decides')
                if cloud == 0 == share:
                    tags.add('clouds: `cloud` is 0, and a scene of 0% would decide')
                if cloud == ALL_CLOUDS == share:
                    tags.add('clouds: `cloud` is 10^8, and a scene of 100% would decide')
            elif counting:
                tags.add('clouds: ' + ('a missing `QA60`' if qa60 is None else {1: 'bit 10 without bit 11', 2: 'bit 11 without bit 10', 3: 'bits 10 and 11'}[qa60 >> 10 & 3]) + ' decides')
            else:
                tags.add('clouds: not seen for two causes')


OF_CLOUDS = ['clouds: ' + what for what in (
    'a share one below `cloud` decides', 'a share at `cloud` decides', 'a share one above `cloud` decides', 'a missing share decides', 'bit 10 without bit 11 decides',
    'bit 11 without bit 10 decides', 'bits 10 and 11 decides', 'a missing `QA60` decides', 'bit 9 alone is set, and the scene decides', 'bit 12 alone is set, and the scene decides',
    '`cloud` is 0, and a scene of 0% would decide', '`cloud` is 10^8, and a scene of 10% or more decides', '`cloud` is 10^8, and a scene of 100% would decide',
    'a scene that does not count would have the largest index', 'not seen for two causes')]


def look_at_indices(tags, kind, q, there):
    look_at_clouds(tags, kind, q, there)
    there = through_clouds(there, q['cloud'])
    pairs = {'wet index': [(b3, b8) for _, b3, _, b8 in there], 'green': [(b8, b4) for _, _, b4, b8 in there]}
    if kind == 'water':
        del pairs['green']
    known = {}
    for name, its in pairs.items():
        exact = [exact_index(p, q) for p, q in its]
        known[name] = [v for v in exact if v is not None]
        if not known[name]:
            tags.add(f'{name}: ' + ('scenes, none known' if there else 'no scene that counts in the window' if q['scenes'] else 'no scene'))
            continue
        best = max(known[name])
        if (0, 0) in its:
            tags.add(f'{name}: both bands are 0')
            if best == 0 and exact.count(0) == its.count((0, 0)):
                tags.add(f'{name}: both bands are 0, and that is the largest')
        if any(p is not None and q is not None and min(p, q) < 0 for p, q in its):
            tags.add(f'{name}: a band below 0 in a scene')
        if best.denominator == 2:
            tags.add(f'{name}: a half, ' + ('above 0' if best > 0 else 'below 0'))
        if len(set(known[name])) > 1:
            tags.add(f'{name}: the largest of several')
        tags.add(f'{name}: is ' + ('below 0' if of_largest(its) < 0 else 'not below 0'))
    if kind == 'label' and there and bool(known['wet index']) != bool(known['green']):
        tags.add('scenes: only one of the two indices is known')


def look(tags, kind, q, got):
    look_at_windows(tags, kind, q)
    if kind == 'label':
        figures = [got['usual'], got['wet index'], got['green'], *q['figures']]
        entry = next((number for number, steps in ENTRIES.items() if steps == q['steps']), None)
        if entry is None:
            mu.look_at_steps(tags, {'start': q['start'], 'figures': figures, 'steps': q['steps']}, got)
            for (_, place, *_), state in zip(q['steps'], got['states']):
                if state in (1, 2):
                    tags.add('made-up steps: figure ' + (f'{place} is asked' if place < 4 else 'of the caller is asked'))
            return
        for number, (step, state, distance) in enumerate(zip(q['steps'], got['states'], got['distances']), 1):
            tags.add(f'entry {entry}, step {number}: state {state}')
            if step[2] != 'equal' and distance in (-1, 0, 1):
                tags.add(f'entry {entry}, step {number}: distance {distance}')
    elif kind == 'water':
        votes = got['votes']
        mu.look_at_water(tags, {**q, 'radar': votes[:4], 'wet': votes[4:], 'index': got['wet index']}, got)
    else:
        mu.look_at_trees(tags, {**q, 'world': got['world']}, got)
        if got['products'][1] == 'out':
            tags.add('World is out, and `world` is ' + ('missing' if got['world'] is None else 'a class'))


def of_windows(kind):
    names = [(f'{name}, `{which}`' if kind == 'label' else name) for name, which, *_ in windows(kind, 2022)]
    found = [f'{name}: an image at {spot}, zone {zone}' for name in names for spot in MOMENTS for zone in ZONES]
    found += [f'{name}: an image at {spot} decides' for name in names for spot in MOMENTS]
    if kind != 'trees':
        found += [f'{name}: {what}' for name in names for what in ('an image on the day after it', 'the day after it would change it')]
    years = [name for name in names if name.startswith('the year')]
    return [*found, *[f'{name}: an image on 30 June of y{more}' for name in years for more in ('', ' + 1')], *[f'the zone is {zone}' for zone in ZONES],
            'y + 1 is a leap year', 'y + 1 is no leap year', 'y + 1 is 2100 or 2200, no leap year', 'y is a leap year', 'y is 2199',
            *[f'`{which}` is {what}' for which in LISTS[kind] for what in ('empty', 'not in the order of time')], *[f'two images of `{which}` at one moment' for which in LISTS[kind]]]


OF_CLASS = [f'the class: {what}' for what in ('no image', 'images outside only', 'images, none known', 'one leader', 'a tie', 'a missing image beside others', 'more missing than votes for it',
                                              'a tie, and the last image has another one')] + ['the class is 0', 'the class is 255']


def of_index(name):
    return [f'{name}: {what}' for what in ('no scene', 'no scene that counts in the window', 'scenes, none known', 'both bands are 0', 'both bands are 0, and that is the largest', 'a band below 0 in a scene',
                                           'a half, above 0', 'a half, below 0', 'the largest of several', 'is below 0', 'is not below 0')]


STATES = {(87, 1): (0, 1, 2, 3, 5), (87, 2): (0, 1, 2, 3, 5), (87, 3): (0, 1, 2, 3, 5), (88, 1): (1, 2, 4), (88, 2): (0, 1, 2, 3, 5), (88, 3): (0, 1, 2, 3, 5),
          (89, 1): (1, 2, 4), (90, 1): (0, 1, 2, 3, 5), (92, 1): (0, 1, 2, 3, 5)}
CASES = {
    'label': [*of_windows('label'), 'y is 1970', *OF_CLASS, *of_index('wet index'), *of_index('green'), *OF_CLOUDS, 'scenes: only one of the two indices is known',
              *[f'the year, `{which}`: an image on 29 February in it' for which in LISTS['label']],
              *[f'entry {entry}, step {number}: state {v}' for (entry, number), states in STATES.items() for v in states],
              *[f'entry {entry}, step {number}: distance {v}' for entry, number in ((87, 1), (87, 2), (87, 3), (88, 2), (88, 3), (92, 1)) for v in (-1, 0, 1)],
              *[f'made-up steps: figure {what} is asked' for what in (1, 2, 3, 'of the caller')], 'the number of figures is 100', 'the place of a figure is 100', *mu.both_ends('the number of steps', 0, 100),
              *[f'state {v}' for v in range(6)], *[f'`{test}`, the figure is {where} the limit' for test in mu.TESTS for where in ('one below', 'at', 'one above')]],
    'water': [*of_windows('water'), 'y is 1970', *of_index('wet index'), *OF_CLOUDS, *[f'{name}, {what}' for name in MONTHS for what in ('no image', 'all missing', 'the vote is 1', 'the vote is 0', 'a tie')],
              *[f'`{which}`, a month with a missing image and another' for which in ('radar', 'classes')], 'a tie of Dynamic World with water', 'a tie of Dynamic World without water',
              *[f'an image on {day}' for day in ('28 February, leap year', '28 February, no leap year', '29 February, leap year')],
              *[case for case in mu.WATER_CASES if not case.startswith(('the index is -1,', 'the index is 1,', 'the index is 150001'))]],
    'trees': [*of_windows('trees'), 'y is 2000', 'the year: an image on 29 February in it', '30 June of y + 1 decides', *OF_CLASS,
              *[case for case in mu.TREES_CASES if not case.startswith(('`bands`', 'glc', 'sat is', 'last is', 'from_'))], 'World is out, and `world` is a class', 'World is out, and `world` is missing']}


# ------------------------------------------------ questions that are refused

def image_fault(which, column, v):
    """One more image. `at` has a moment in a window for each list, or one outside every window."""
    def change(r, q, at):
        image = [at[which], *([7] if which == 'classes' else [-5] if which == 'radar' else [0, 0, 3, 4, 5])]
        image[column] = v
        place = r.randint(0, len(q[which]))
        q[which] = [*q[which][:place], image, *q[which][place:]]
    return change


def scene_fault(column, v, seen_else):
    """One more scene. Without its fault it would be seen, or it would not: by its share, or by
    `QA60` when the fault is the share."""
    def change(r, q, at):
        q['cloud'] = q['cloud'] if 0 < q['cloud'] <= ALL_CLOUDS else 10_000_000
        image = [at['scenes'], 0, 0, 3, 4, 5]
        if not seen_else:
            image[1:3] = [0, r.choice([M, 1024, 2048, 3072])] if column == 1 else [r.choice([M, q['cloud'], ALL_CLOUDS]), 0]
        image[column] = v
        q['scenes'] = [*q['scenes'], image]
        r.shuffle(q['scenes'])
    return change


def band_fault(column, v):
    def change(r, q, at):
        scene_fault(column, v, r.random() < 0.5)(r, q, at)
    return change


def scenes_too_many(r, q, at):
    q['scenes'] = [[0, r.choice([0, M]), 0, 0, 0, 0]] * 10_001


def a_place(r, q):
    mu.spoil_step(1, len(q['figures']) + 4)(r, q)


def plain(faults):
    return [(name, what, lambda r, q, at, change=change: change(r, q)) for name, what, change in faults]


def of_images(kind):
    faults = plain(mu.beyond_ends('Zone', 'zone', -720, 840))
    if kind != 'trees':
        faults = plain(mu.beyond_ends('Year', 'y', 1970, 2199)) + faults + [('Size of images', '10,001 scenes', scenes_too_many)]
    faults += [('Time', f'a time {v:,} in `{which}`', image_fault(which, 0, v)) for which in LISTS[kind] for v in (-1, LAST_TIME + 1)]
    faults += [('Value', f'VV {v:,} in `radar`', image_fault('radar', 1, v)) for v in (-TOP - 1, TOP + 1) if kind == 'water']
    if kind != 'trees':
        faults += [('Value', f'band {band} {v:,} in `scenes`', band_fault(column, v)) for column, band in ((3, 3), (4, 4), (5, 8)) for v in (-BAND - 1, BAND + 1)]
        faults += plain(mu.beyond_ends('Value', 'cloud', 0, ALL_CLOUDS))
        faults += [('Value', f'{name} {v:,}, {how}', scene_fault(column, v, not i)) for column, name, most, others in (
            (1, 'a share', ALL_CLOUDS, ('`QA60` is clear', '`QA60` is not clear')), (2, '`QA60`', 65_535, ('the scene counts', 'the scene does not count')))
            for v in (-1, most + 1) for i, how in enumerate(others)]
    return faults + [('Class of images', f'a class {v} in `classes`', image_fault('classes', 1, v)) for v in (-1, 256)]


FAULTS = {
    'label': [*plain([('Size', '98 more figures', put(figures=[1] * 98)), *[fault for fault in mu.STEPS_FAULTS if fault[1] not in ('101 figures', 'a place beyond the figures', 'a step and no figure')],
                      ('Step', 'a place beyond the figures', a_place)]), *of_images('label')],
    'water': of_images('water'),
    'trees': [*plain([fault for fault in mu.TREES_FAULTS if not fault[1].startswith(('world', 'of a product')) and fault[0] != 'Class'
                      or fault[0] == 'Class' and fault[1].startswith(('glc', 'sat'))]), *of_images('trees')]}
ORDER = {'label': ('Size', 'Label', 'Figure', 'Step', 'Year', 'Zone', 'Size of images', 'Time', 'Value', 'Class of images'),
         'water': ('Year', 'Zone', 'Size of images', 'Time', 'Value', 'Class of images'), 'trees': ('Year', 'Class', 'Need', 'Zone', 'Time', 'Class of images')}
CHOICES = {'label': {}, 'water': {'gap': GAPS, 'dry': ('drop', 'stay')}, 'trees': {'bands': GAPS, 'gap': GAPS}}
TIMES = 21                        # how often each plan occurs in 2,000 questions


def outward(name):
    return name.removesuffix(' of images')


def plans(kind):
    """What is built in: one refusal, or more of which the first is expected. The first has one
    or two others behind it, in `trees` one. A refusal gets as many plans as it has faults, and
    at least four when the question has choices."""
    order, found = ORDER[kind], []
    for i, one in enumerate(order):
        others = [two for two in order[i + 1:] if outward(one) != outward(two)]
        wide = 1 if kind == 'trees' else 2
        found += [(one, *others[k:k + wide]) for k in range(0, len(others), wide)]
    for name in order:
        faults = sum(fault[0] == name for fault in FAULTS[kind])
        least = max(0 if name == 'Step' else faults, 4 if CHOICES[kind] else 2)
        found += [(name,)] * max(0, least - sum(plan[0] == name for plan in found))
    return found


def in_no_window(r, y, zone):
    return moment(y + 1, 8, 9, zone) + r.randrange(30 * DAY)


def make_refused(r, kind, plan, number):
    """`number` counts the questions with this first refusal. Lists, moments, faults and
    choices go round with it."""
    q = MAKE[kind](r, r.randrange(10**6))
    of_first = [fault for fault in FAULTS[kind] if fault[0] == plan[0]]
    fault, turn = of_first[number % len(of_first)], number // len(of_first)
    for i, (name, words) in enumerate(CHOICES[kind].items()):
        q[name] = words[number // (4 if i else 1) % len(words)]
    empty, outside = turn % 2 == 0, turn // 2 % 2 == 0
    y, zone, at = q['y'], q['zone'], {}
    for which in LISTS[kind]:
        name = {'radar': r.choice(RADAR_MONTHS), 'classes': r.choice(WET_MONTHS) if kind == 'water' else 'the year', 'scenes': 'the year'}[which]
        at[which] = in_no_window(r, y, zone) if outside else time_in(r, *span(y, zone, name))
        if empty:
            q[which] = []
        elif not q[which]:
            image_fault(which, 1, M)(r, q, {which: in_no_window(r, y, zone)})
    fault[2](r, q, at)
    for name in plan[1:]:
        r.choice([f for f in FAULTS[kind] if f[0] == name])[2](r, q, at)
    tags = {f'refused, {plan[0]}: all other lists are ' + ('empty' if empty else 'not empty')}
    if plan[0] != 'Step':
        tags.add(f'refused, {plan[0]}: {fault[1]}')
    tags |= {f'refused, {plan[0]} before {name}' for name in plan[1:]}
    if plan[0] in ('Value', 'Class of images'):
        tags.add(f'refused, {plan[0]}: in an image ' + ('outside every window' if outside else 'in a window'))
    return q, tags | {f'refused, {plan[0]}: `{name}` is {q[name]}' for name in CHOICES[kind]}


def refused_cases(kind):
    names = ORDER[kind]
    found = [f'refused, {name}: {what}' for name, what, _ in FAULTS[kind] if name != 'Step']
    found += [f'refused, {plan[0]} before {name}' for plan in plans(kind) for name in plan[1:]]
    found += [f'refused, {name}: all other lists are {what}' for name in names for what in ('empty', 'not empty')]
    found += [f'refused, {name}: in an image {where}' for name in names if name in ('Value', 'Class of images') for where in ('outside every window', 'in a window')]
    return found + [f'refused, {name}: `{choice}` is {word}' for name in names for choice, words in CHOICES[kind].items() for word in words]


# ------------------------------------------------ all of them

MAKE = {'label': make_label, 'water': make_water, 'trees': make_trees}


def checked(kind, q, answer, expected=None):
    """The answer, when the second way agrees and a built-in refusal is the expected one."""
    got, second = (answer or from_images.answer)(q), again(kind, q)
    if got != second:
        sys.exit(f'{kind}: the second way gives {str(second)[:400]}, and the answer is {str(got)[:400]}, for {str(q)[:2000]}')
    if got.get('refused') != expected:
        sys.exit(f'{kind}: {expected} was built in, and the answer is {str(got)[:400]}, for {str(q)[:2000]}')
    return got


def questions(kind, seed, count, answer=None):
    """Each question with its answer and the names of its cases. The answers are those of the
    function `answer`, or else of from_images.py."""
    its_plans, numbers = plans(kind), Counter()
    share = TIMES * len(its_plans) / 2000
    turn = 0                                             # counts the questions without a fault
    for i in range(count):
        r = random.Random(f'{seed} {kind} from images {i}')
        k = int(i * share)
        if int((i + 1) * share) > k:
            plan = its_plans[k % len(its_plans)]
            q, tags = make_refused(r, kind, plan, numbers[plan[0]])
            numbers[plan[0]] += 1
        else:
            plan, q, tags = None, MAKE[kind](r, turn), set()
            turn += 1
        q = {'question': kind + ' from images', **q}
        got = checked(kind, q, answer, plan and outward(plan[0]))
        if not plan:
            look(tags, kind, q, got)
        yield q, got, tags


def large(kind, seed, answer=None):
    """A few questions with lists at the end of their range and one image above it, and *Size*
    in each order with another refusal. Gives the same three things as `questions`."""
    r = random.Random(f'{seed} {kind} large')
    numbers = {'scenes': lambda: [r.choice([0, 9_999_999, 10_000_000, M]), r.choice([0, 512, 1024, 4096, M]), r.choice([0, 3, 900]), r.choice([0, 4, 800]), r.choice([0, 5, 700, M])], 'radar': lambda: [r.choice([-16_000_001, -16_000_000, M])],
               'classes': lambda: [r.choice([0, 1, 6, 7, M])]}
    for which in LISTS[kind]:
        base = make_trees(r, 1) if kind == 'trees' else MAKE[kind](r, 4)
        low, high = span(base['y'], base['zone'], 'the year')
        full = [[r.randrange(low - 9 * DAY, high + 9 * DAY), *numbers[which]()] for _ in range(MOST[which])]
        q = {'question': kind + ' from images', **base, which: full}
        yield q, checked(kind, q, answer), {f'`{which}` has {len(full):,} images'}
        q = {**q, which: [*full, full[0]]}
        yield q, checked(kind, q, answer, 'Size'), {f'refused, Size of images: `{which}` has {len(full) + 1:,}'}
    before = [name for name in ORDER[kind] if name != 'Size of images']
    zone_at = before.index('Zone')
    for place, name in enumerate(before):
        fault = next(f for f in FAULTS[kind] if f[0] == name and '98 more' not in f[1])
        q = {'question': kind + ' from images', **base, 'classes': [[0, 0]] * 100_001}
        fault[2](r, q, {which: 0 for which in LISTS[kind]})
        first = place <= zone_at
        yield q, checked(kind, q, answer, outward(name) if first else 'Size'), {f'refused, {name} before Size of images' if first else f'refused, Size of images before {name}'}


def cases(kind):
    return [*CASES[kind], *refused_cases(kind)]


def main():
    arguments = [a for a in sys.argv[1:] if not a.startswith('--')]
    seed = arguments[0] if arguments else '1'
    count = int(arguments[1]) if len(arguments) > 1 else 2000
    is_large, few = '--large' in sys.argv, []
    for kind in arguments[2:] or MAKE:
        seen = Counter()
        for q, got, tags in large(kind, seed) if is_large else questions(kind, seed, count):
            if '--write' in sys.argv:
                print(json.dumps([q, got]))
            seen.update(tags)
        if '--write' in sys.argv:
            continue
        print(f'\n{kind}, ' + ('large lists' if is_large else f'{count:,} questions'))
        names = [] if is_large else cases(kind)
        for name in names + sorted(set(seen) - set(names)):
            low = name in names and seen[name] * 2000 < 20 * count
            print(f'{seen[name]:6}  {name}' + ('  TOO FEW' if low else ''))
            if low:
                few.append(name)
    if few:
        sys.exit(f'{len(few)} cases occur too seldom')


if __name__ == '__main__':
    main()

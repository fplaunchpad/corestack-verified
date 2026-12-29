"""From the images of a pixel to its label: a plain program for section 8b of
experiments/coverage/images/rule_4.md.

Which image lies in which window, the largest index, the most frequent class and the votes of
the months are written here from the words of rule_1.md and of sections 6 to 8. What is done
with these figures and votes is in image_labels.py. An image is a list: its time, and then its
numbers. `None` is the mark for missing. README.md describes the questions and answers.
"""
import image_labels as il
from image_labels import Refused, one_of, outside, refuse_if

DAY = 86_400_000                  # milliseconds
MINUTE = 60_000
LAST_TIME = 10**13
BAND = 10**9
ALL_CLOUDS = 10**8               # 100%, in millionths of a percent
MOST = {'scenes': 10_000, 'radar': 100_000, 'classes': 100_000}
NUMBERS = {'scenes': 5, 'radar': 1, 'classes': 1}
NO_WATER = -16_000_000            # VV in millionths of a dB: water is below


# ------------------------------------------------ days and windows

def is_leap(y):
    return y % 400 == 0 or y % 4 == 0 and y % 100 != 0


def month_length(y, m):
    if m == 2:
        return 29 if is_leap(y) else 28
    return 30 if m in (4, 6, 9, 11) else 31


NEW_YEAR = {1970: 0}              # the day on which a year begins
for _y in range(1970, 2201):
    NEW_YEAR[_y + 1] = NEW_YEAR[_y] + (366 if is_leap(_y) else 365)


def day_of(y, m, d):
    return NEW_YEAR[y] + sum(month_length(y, k) for k in range(1, m)) + d - 1


def in_window(images, first, end, zone):
    """The numbers of the images from the first moment of the day `first` to that of `end`,
    which does not belong to it."""
    low, high = (day * DAY - zone * MINUTE for day in (first, end))
    return [numbers for time, *numbers in images if low <= time < high]


def year(y):
    """1 July to 30 June, without that day."""
    return day_of(y, 7, 1), day_of(y + 1, 6, 30)


def whole_year(y):
    """1 July to 30 June, with that day."""
    return day_of(y, 7, 1), day_of(y + 1, 7, 1)


def month(y, m):
    """The first day of a month to its last, without that day."""
    return day_of(y, m, 1), day_of(y, m, month_length(y, m))


# ------------------------------------------------ clouds

def is_clear(qa60):
    """Neither bit 10, clouds, nor bit 11, cirrus, is set."""
    return qa60 is not None and qa60 // 1024 % 4 == 0


def bands_of(scenes, cloud):
    """The bands 3, 4 and 8 of the scenes that count, missing where the pixel is not clear."""
    return [bands if is_clear(qa60) else [None] * 3 for share, qa60, *bands in scenes if share is not None and share < cloud]


# ------------------------------------------------ figures

def index(p, q):
    """The difference of two bands over their sum, in millionths. A half goes up."""
    if p is None or q is None or p < 0 or q < 0:
        return None
    if p + q == 0:
        return 0
    return (2 * 10**6 * (p - q) + p + q) // (2 * (p + q))


def largest(values):
    return max((v for v in values if v is not None), default=None)


def wet_index(scenes):
    return largest(index(band3, band8) for band3, _, band8 in scenes)


def green(scenes):
    return largest(index(band8, band4) for _, band4, band8 in scenes)


def most_frequent(classes):
    """The lowest of those that occur most often. Missing ones do not count."""
    known = [c for c in classes if c is not None]
    return min(set(known), key=lambda c: (-known.count(c), c), default=None)


def usual(images):
    return most_frequent([c for c, in images])


def radar_vote(images):
    return most_frequent([None if vv is None else int(vv < NO_WATER) for vv, in images])


def wet_vote(images):
    if not images:
        return 0
    c = usual(images)
    return None if c is None else int(c == 0)


# ------------------------------------------------ the refusals of all three questions

def check_images(y, zone, cloud=0, **lists):
    for name, images in lists.items():
        if any(len(image) != 1 + NUMBERS[name] for image in images):
            raise ValueError(f'an image of `{name}` has a time and {NUMBERS[name]} numbers')
    refuse_if(outside(y, 1970, 2199), 'Year')
    refuse_if(outside(zone, -720, 840), 'Zone')
    refuse_if(any(len(images) > MOST[name] for name, images in lists.items()), 'Size')
    refuse_if(any(outside(time, 0, LAST_TIME) for images in lists.values() for time, *_ in images), 'Time')
    refuse_if(outside(cloud, 0, ALL_CLOUDS), 'Value')
    ranges = {'radar': [(-il.FIGURE, il.FIGURE)], 'scenes': [(0, ALL_CLOUDS), (0, 65_535), *[(-BAND, BAND)] * 3]}
    for name, of_list in ranges.items():
        refuse_if(any(v is not None and outside(v, *of_v) for _, *numbers in lists.get(name, ()) for v, of_v in zip(numbers, of_list)), 'Value')
    refuse_if(any(il.label_outside(c) for _, c in lists['classes']), 'Class')


# ------------------------------------------------ the three questions

def label_from_images(y, zone, cloud, start, figures, steps, scenes, classes):
    """`figures` are those from the fourth on."""
    il.label_by_steps(start, [None, None, None, *figures], steps)          # for its refusals
    check_images(y, zone, cloud, scenes=scenes, classes=classes)
    seen = bands_of(in_window(scenes, *year(y), zone), cloud)
    first = {'usual': usual(in_window(classes, *year(y), zone)), 'wet index': wet_index(seen), 'green': green(seen)}
    return {**first, **il.label_by_steps(start, [*first.values(), *figures], steps)}


def water_from_images(y, zone, cloud, gap, dry, radar, scenes, classes):
    one_of(gap, il.GAPS)
    one_of(dry, ('drop', 'stay'))
    check_images(y, zone, cloud, radar=radar, scenes=scenes, classes=classes)
    votes = [radar_vote(in_window(radar, *month(y, m), zone)) for m in (7, 8, 9, 10)]
    votes += [wet_vote(in_window(classes, *month(its_year, m), zone))
              for its_year, m in ((y, 11), (y, 12), *((y + 1, m) for m in range(1, 7)))]
    wet = wet_index(bands_of(in_window(scenes, *year(y), zone), cloud))
    return {'votes': votes, 'wet index': wet, **il.water(votes[:4], votes[4:], wet, gap, dry)}


def trees_from_images(y, zone, classes, **others):
    """`others` are the arguments of section 8 but `world`."""
    il.trees(y=y, world=None, **others)                                    # for its refusals
    check_images(y, zone, classes=classes)
    world = usual(in_window(classes, *whole_year(y), zone))
    return {'world': world, **il.trees(y=y, world=world, **others)}


QUESTIONS = {'label from images': label_from_images, 'water from images': water_from_images, 'trees from images': trees_from_images}


def answer(question):
    """`question` has the name of the question under 'question', and the arguments of its
    function under their names. The answer is a dictionary, {'refused': name} for a refusal."""
    arguments = dict(question)
    try:
        return QUESTIONS[arguments.pop('question')](**arguments)
    except Refused as why:
        return {'refused': str(why)}

"""Misreadings put into model.py alone. The fixed examples hold model.py too, so one that they do not see would also pass when it is made everywhere alike."""
import sys, pathlib, types
D = pathlib.Path(__file__).resolve().parent / 'C/native/image_labels'; src = (D / 'model.py').read_text(); sys.path.insert(0, str(D))
import examples as e
fixed = [x for x in e.everything(0)]; fixed = [(g, n, [None if v == 'M' else int(v) for v in q.split()], w) for g, n, q, w in fixed]; print(len(fixed), 'fixed')
Mu = {
 'feb 29 is no day of the month window: last day left out only when 31': ("end - datetime.timedelta(2)", "end - datetime.timedelta(2 if m != 2 or end.day != 1 or y % 400 else 1)"),
 'year window from 1 July 1 ms late': ("def usual(l):", "def usual(l):\n    l = [x for x in l if x[0] != 0]"),
 'ties of the radar with 4 images are water': ("[(t, vote(v, (-BIG, -16_000_001))) for t, v in between(radar, zone, *month(y, k))]", "[(t, vote(v, (-BIG, -16_000_001 + (k == 1)))) for t, v in between(radar, zone, *month(y, k))]"),
 'wet: class 0 has to have more than half': ("int(c == 0)\ndef take_images", "int(c == 0 and 2 * sum(v == 0 for _, v in l) >= sum(v is not None for _, v in l))\ndef take_images"),
 'wet: M counts as another class': ("return 0 if not l else None if c is None else int(c == 0)", "return 0 if not l else None if c is None else int(c == 0 and sum(v == 0 for _, v in l) >= sum(v is None for _, v in l))"),
 'usual: M wins when it is the most frequent': ("return min(c, key=lambda k: (-c[k], k)) if c else None", "return None if not c or sum(v is None for _, v in l) > max(c.values()) else min(c, key=lambda k: (-c[k], k))"),
 'radar: M is no water': ("[(t, vote(v, (-BIG, -16_000_001)))", "[(t, vote(v, (-BIG, -16_000_001)) if v is not None or k != 2 else None)"),
 'zaid need 2 of the known half': ("((0, 3), (4, 2), (8, 2))", "((0, 3), (4, 2), (8, 2 + (gap == SURE and dry == 1 and index is None)))"),
 'sat 13 only from 2018': ("vote(classes[2], (6, 6), (13, 13))", "vote(classes[2], (6, 6), (13, 13) if y != 2018 else (6, 6))"),
 'glc needs both with sure': ("count(glc, [1, 1], bands)", "count(glc, [1, 2] if bands == NO and y == 2021 else [1, 1], bands)"),
 'glc of last year with skip': ("count(glc, [1, 1], bands)", "count(glc, [1, 1], bands if len(glc) == 2 else NO)"),
 'needs: the last ones, not the first': ("needs[:len(said)]", "needs[-len(said):] if said else []"),
 'needs by product and not by number (from_sat before from_world)': ("needs[:len(said)]", "(needs[:len(said)] if votes[1] != OUT else [needs[0], needs[2]][:len(said)])"),
 'last also for state 3': ("last = i if state in (2, 4) else last", "last = i if state in (2, 4) else last"),
 'distance of a class is M in question 7': ("*run(start, made + given, steps)]", "*run(start, made + given, [(a, p, t, l, to, d) for a, p, t, l, to, d in steps])]"),
 'step with M label acts when among has all': ("if label is None: state = 5", "if label is None and len(among) < 256: state = 5"),
 'drop when figure missing and label is to': ("state = 4 if drop else 3; label = None if drop else label", "state = 4 if drop and label != to else 3; label = None if drop and state == 4 else label"),
 'centre: the next at a tie is the lowest class': ("other = [x for x in use if x[2] != c]", "other = sorted((x for x in use if x[2] != c), key=lambda x: (x[0], x[2]))"),
 'centre: the nearest at a tie is the lowest class': ("d, q, c = use[0]", "use.sort(key=lambda x: (x[0], x[2])); d, q, c = use[0]"),
 'centre: M in centre on a used date is skipped with least below n': ("all(l[i] is not None for i in dates)", "(least < n - 1 and k > 2 or all(l[i] is not None for i in dates)) and all(l[i] is not None or least < n - 1 for i in dates)"),
 'centre: least compared with the centre': ("if k < least: return", "if k <= least and k < least: return"),
 'vote: only first 2 ranges for negative v': ("ask_vote(w):", "ask_vote(w):"),
 'index: both bands have to be above 0': ("x[plus] >= 0 and x[minus] >= 0]", "x[plus] >= 0 and x[minus] >= 0 and (x[plus] or x[minus] or len(l) == 1)]"),
 'index: rounding to 0': ("return max(found, default=None)", "return max(found, default=None) if len(found) != 3 else sorted(found)[-1]"),
 'index: latest at a tie of time': ("return max(found, default=None)", "return max(found, default=None) if len(l) < 2 or l[0][0] != l[1][0] else found[-1] if found else None"),
 'given figures: 4 is the first scene count': ("made + given, steps", "made + given[::1], steps"),
 'zone in whole hours': ("(x[0] + zone * 60_000) // DAY", "(x[0] + zone // 30 * 30 * 60_000) // DAY"),
 'zone below 0 rounds': ("(x[0] + zone * 60_000) // DAY", "int((x[0] + zone * 60_000) / DAY)"),
 'year 1970: images before July': ("def year(y, last_day): return", "def year(y, last_day): return (datetime.date(y, 7, 1), datetime.date(y, 12, 31)) if y == 2199 else"),
 'month windows of 2199': ("def month(y, i): y, m =", "def month(y, i):\n    i = min(i, 5) if y == 2199 else i; y, m ="),
 'image at time 10^13 is outside': ("refuse(TIME, any(beyond(x[0], 0, 10 ** 13)", "refuse(TIME, any(beyond(x[0], 0, 10 ** 13 - 1)"),
 'red band range in question 8': ("[v for x in scenes for v in x[1:]]", "[v for x in scenes for v in (x[1:] if not radar else (x[1], x[3]))]"),
 'size of the radar with scenes': ("len(radar) > 100_000 or", "len(radar) > 10_000 or"),
 'zone 840 with y 2199': ("not -720 <= zone <= 840", "not -720 <= zone <= 840 - (y == 2199)"),
 'trees: zone range not looked at without images': ("refuse_images(y, zone, [], [], world)", "refuse_images(y, zone if world else 0, [], [], world)"),
 'water: gap all needs only the months that decide': ("if gap == ALL and gone:", "if gap == ALL and gone and not (len(votes) == 4 and yes >= k and k == 2):"),
 'water: index for label 4 is not looked at with dry stay': ("([2, 3, 4], 4, 0, 150_000, 0, 0)", "([2, 3, 4] if dry else [2, 3], 4, 0, 150_000, 0, 0)"),
 'water: index limit with gap no': ("4, 0, 150_000, 0, 0)", "4, 0, 150_000 + (gap == NO), 0, 0)"),
 'water: index limit with gap all': ("4, 0, 150_000, 0, 0)", "4, 0, 150_000 + (gap == ALL), 0, 0)"),
 'water: index limit when kharif is M': ("4, 0, 150_000, 0, 0)", "4, 0, 150_000 + (seasons[0] is None), 0, 0)"),
 'water: index limit for rabi only': ("([2, 3, 4], 4, 0, 150_000, 0, 0)", "([2, 4], 4, 0, 150_000, 0, 0), ([3], 4, 1, 150_000, 0, 0)"),
 'trees: world M with skip is out': ("v != OUT else OUT for", "v != OUT else OUT for"),
 'trees: sat M is a no (as unmask 0)': ("vote(classes[2], (6, 6), (13, 13))", "vote(classes[2] or 0, (6, 6), (13, 13))"),
 'trees: world M is a no when there is no image': ("return [c, *trees(y, classes, years, needs, *gaps, c)]", "return [c, *trees(y, classes, years, needs, *gaps, c if world else 0)]"),
 'trees: class check of world only in the year': ("refuse_images(y, zone, [], [], world)\n    c =", "refuse_images(y, zone, [], [], [x for x in world if y >= years[1] or x[1] is None or x[1] < 256])\n    c ="),
 'trees: glc1 vote from 52': ("vote(classes[i], (51, 92)) for i in (0, 1)", "vote(classes[i], (51 + (i == 1 and bands == SURE), 92)) for i in (0, 1)"),
 'trees: 90 is no forest': ("(51, 92)) for i", "(51, 89), (91, 92)) for i"),
 'steps: 0 in among means any': ("elif label not in among: state = 0", "elif label not in among and among != [255]: state = 0"),
 'steps: least on M start': ("lambda x, y: x >= y,", "lambda x, y: x >= y and x != -y or x == y,"),
}
for name, (a, b) in Mu.items():
    if a == b or a not in src: print('SKIP' if a == b else 'NOT FOUND', name); continue
    m = types.ModuleType('m'); 
    try: exec(src.replace(a, b), m.__dict__)
    except Exception as x: print('BROKEN', name, x); continue
    seen = []
    for g, n, q, w in fixed:
        try: r = m.answer(q)
        except Exception as x: r = 'crash'
        if r != w: seen.append(f'{g}/{n}')
    print('seen by' if seen else '*** NOT SEEN', len(seen), '|', name, '|', '; '.join(seen[:2])[:110], flush=True)

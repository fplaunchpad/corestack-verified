"""Misreadings put into model.py alone. The fixed examples hold model.py too, so one that they do not see would also pass when it is made everywhere alike."""
import sys, pathlib, types
D = pathlib.Path(__file__).resolve().parent / 'C/native/image_labels'; src = (D / 'model.py').read_text(); sys.path.insert(0, str(D))
import examples as e
fixed = [x for x in e.everything(0)]; fixed = [(g, n, [None if v == 'M' else int(v) for v in q.split()], w) for g, n, q, w in fixed]; print(len(fixed), 'fixed')
Mu = {
 'usual: M wins at a tie with a class': ("return min(c, key=lambda k: (-c[k], k)) if c else None", "return None if not c or sum(v is None for _, v in l) == max(c.values()) and len(c) > 1 else min(c, key=lambda k: (-c[k], k))"),
 'wet: M counts as a class, water has to beat it': ("int(c == 0)\ndef take_images", "int(c == 0 and sum(v == 0 for _, v in l) > sum(v is None for _, v in l))\ndef take_images"),
 'needs by product': ("needs[:len(said)], gap)]", "needs if not said else [needs[i] for i, v in enumerate(votes) if v != OUT][:len(said)], gap)]"),
 'needs: the need of the last product in': ("needs[:len(said)], gap)]", "[needs[max(i for i, v in enumerate(votes) if v != OUT)]] * len(said) if said else [], gap)]"),
 'trees gap skip: c from products known, need of all in': ("votes, needs[:len(said)]", "votes, needs[:len(said)]"),
 'world shown as M when out': ("return [c, *trees(", "return [c if y >= years[1] else None, *trees("),
 'world tie of two classes with trees is trees': ("c = usual(between(world, zone, *year(y, True)))", "c = usual(between(world, zone, *year(y, True))); n = Counter(v for _, v in between(world, zone, *year(y, True)) if v is not None); c = 1 if n and n[1] == max(n.values()) else c"),
 'the next has to be farther than the nearest': ("other = [x for x in use if x[2] != c]", "other = [x for x in use if x[2] != c and x[0] > d]"),
 'k counts the dates of the centre': ("*((other[0][2]", "*((other[0][2]"),
 'drop also when not asked': ("elif label not in among: state = 0\n        elif v is None: state = 4", "elif label not in among and not (v is None and drop): state = 0\n        elif v is None: state = 4"),
 'last is the step that gave the label': ("last = i if state in (2, 4) else last", "last = (i if state == 4 or last == 0 or label != told_[-1] else last) if state in (2, 4) else last; told_.append(label)"),
 'the wet index of question 8 over scenes with band 4 only': ("index = largest(between(scenes, zone, *year(y, False)), 1, 3)", "index = largest([x for x in between(scenes, zone, *year(y, False)) if x[2] is not None], 1, 3)"),
 'kharif drop only without any image': ("*run(0, [*seasons, index], [([0], 1, 4, 1, 2, dry)", "*run(0, [*seasons, index], [([0], 1, 4, 1, 2, dry and int(all(v is None for v in votes[:4])))"),
 'rabi missing drops too': ("([0, 2], 2, 4, 1, 3, 0)", "([0, 2], 2, 4, 1, 3, dry)"),
 'zaid missing drops too': ("([0, 2, 3], 3, 4, 1, 4, 0)", "([0, 2, 3], 3, 4, 1, 4, dry)"),
 'index missing drops too': ("([2, 3, 4], 4, 0, 150_000, 0, 0)", "([2, 3, 4], 4, 0, 150_000, 0, dry)"),
 'radar: a tie is water': ("def ask_water_images", "def ask_water_images"),
 'green of the year has 30 June': ("largest(seen, 3, 2)", "largest(between(scenes, zone, *year(y, True)), 3, 2)"),
 'wet of the year has 30 June in question 7': ("largest(seen, 1, 3)", "largest(between(scenes, zone, *year(y, True)), 1, 3)"),
 'glc gap sure: M with a no': ("return [None, 4, yes, no, gone, k]", "return [None, 4, yes, no, gone, k] if n != 1 else [0, 0, yes, no, gone, k]"),
 'leave does not count for the next': ("other = [x for x in use if x[2] != c]", "other = [x for x in use if x[2] != c]"),
 'distance uses the centre as 0 where the series has a gap': ("for i in dates), q, c)", "for i in dates) + sum((l[i] or 0) ** 2 for i in range(n) if i not in dates), q, c)"),
 'feb of a leap year loses two days': ("end - datetime.timedelta(2)", "end - datetime.timedelta(2 + (m == 2 and y % 4 == 0))"),
 'feb 2100 has 29 days': ("end = datetime.date(y + m // 12, m % 12 + 1, 1)", "end = datetime.date(y + m // 12, m % 12 + 1, 1 + (m == 2 and y == 2100))"),
 'the year of 2099 ends 28 June': ("30 if last_day else 29", "30 if last_day else 29 - (y == 2099)"),
 'zone counted twice before 1 January': ("months", "months"),
}
for name, (a, b) in Mu.items():
    if a == b or a not in src: print('SKIP' if a == b else 'NOT FOUND', name); continue
    m = types.ModuleType('m'); 
    try: exec(src.replace(a, b).replace('last = 0; told = []','last = 0; told = []; told_ = [label]'), m.__dict__)
    except Exception as x: print('BROKEN', name, x); continue
    seen = []
    for g, n, q, w in fixed:
        try: r = m.answer(q)
        except Exception as x: r = 'crash'
        if r != w: seen.append(f'{g}/{n}')
    print('seen by' if seen else '*** NOT SEEN', len(seen), '|', name, '|', '; '.join(seen[:2])[:110], flush=True)

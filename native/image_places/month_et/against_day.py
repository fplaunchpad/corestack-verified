"""against_day.py SEED COUNT: the same scene asked as `evapotranspiration of a day` (../day), and alone in a window as `evapotranspiration of a month`.

Both programs have to give the same figure. A scene without a value has the reason 3, 4 or 5 in the day and 2 in the month. A question with a fault has to be refused with the same name.
Both programs are proved, each against its own statements, so this holds the two rules against each other: the place, the cells, the mean over the images, the features and the trees.
The questions are those of reference/image_places_month, cut to one scene. The day has one outline and one zone around it here, and the parts of a whole degree count alike (`alike`).
With `code` in the day the figures may differ, and how often they do is counted.
Needs build.sh of both folders first. It does not run in build.sh."""
import collections, importlib.util, pathlib, random, subprocess, sys, tempfile
root = pathlib.Path(__file__).resolve().parents[3]; folder = root / 'reference/image_places_month'; sys.path.insert(0, str(folder)); sys.dont_write_bytecode = True
import made_up as m
DAY, ALIKE, CODE = 86_400_000, 0, 1; NAMES = {11: 13, 12: 14, 13: 15, 14: 16, 15: 17, 16: 18, 17: 19, 20: 20, 21: 21}  # the number of a refusal of the day, and of the same one of the month
def ring(a, b): return [4, a, a, b, a, b, b, a, b]
def day(q, parts):
    """The line of the day. The outline is a square of a degree in a zone of three."""
    (t, pixel), = q['scenes']; D = 10 ** 15; l = [t, *pixel, 0, q['x'], q['y'], 10 ** 9, *q['block'], int(q['degree']), parts, int(q['leave']), q['a'], q['b'], len(q['weather'])]
    for at, lists in q['weather']: l += [at, *(v for one in lists for v in one)]
    l += [1, 1, *ring(0, D), 1, 8, 1, 1, *ring(-D, 2 * D), 1, 8, len(q['trees'])]
    for tree in q['trees']:
        if isinstance(tree, bytes): l += [-1, len(tree), *tree]
        else:
            l.append(len(tree))
            for n in tree: l += [0, *n] if len(n) == 1 else [1, *n]
    return ' '.join('M' if v is None else str(v) for v in l)
def one_scene(r):
    """A question with one scene, in a window of its day, and a fault in one of five."""
    while True:
        q = m.a_question(r, lambda case: None)
        if q['scenes']: break
    q['scenes'] = q['scenes'][:1]; t = q['scenes'][0][0]; q['windows'] = 0, [t // DAY, t // DAY + 1]
    if r.random() < .2:
        for f in r.sample((lambda r, q: q['scenes'][0][1].__setitem__(r.randrange(8), r.choice((-1, 65_536))), m.fault_position, m.fault_weather, m.fault_cells, m.fault_tree, m.fault_scale), r.choice((1, 2))): f(r, q)
    return q
def asked(program, lines):
    with tempfile.TemporaryDirectory(prefix='places-') as d:
        i, o = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; i.write_text(''.join(l + '\n' for l in lines)); subprocess.run([str(root / f'native/build/{program}/{program}'), i, o], check=True, stdout=subprocess.DEVNULL); return [l.split() for l in o.read_text().splitlines()]
def same(d, e):
    if len(d) == 1: return len(e) == 1 and NAMES.get(int(d[0])) == int(e[0])
    return len(e) == 5 and e[1] == d[1] and e[3] == '1' and (e[2], e[4]) == (('0', '1') if d[2] == '0' else ('2', '0'))
def main(seed, count):
    r = random.Random(seed); qs = [one_scene(r) for _ in range(count)]; lines = [m.words(q) for q in qs]; month = asked('image_places_month_et', lines); n = collections.Counter(); wrong = 0
    for q, l, d, c, e in zip(qs, lines, asked('image_places_day', [day(q, ALIKE) for q in qs]), asked('image_places_day', [day(q, CODE) for q in qs]), month, strict=True):
        n['refused' if len(d) == 1 else 'a figure' if d[2] == '0' else f'no figure, reason {d[2]} of the day'] += 1; n['with `code` another answer'] += c[:2] != d[:2]
        if not same(d, e):
            wrong += 1
            if wrong < 4: print('DIFFERENT', l[:600], '\n  day', d, '\n  month', e)
    for k, v in sorted(n.items()): print(f'{v:7} {k}')
    print(f'{wrong} of {count} differ'); return wrong or min(n['refused'], n['a figure']) < count // 20
if __name__ == '__main__': sys.exit(bool(main(int(sys.argv[1]), int(sys.argv[2]))))

"""against_reference.py SEED COUNT: COUNT made-up questions, answered by the proved program and by reference/image_scores, which another author wrote from the words of the
rule alone. The questions of its kind `gamma` come from there as lines of JSON. Each is asked two times: as a score, and as an area with `short` and `fine` by chance. That
program has no area of section 5 of rule_10.md, so it is asked for the score of each cell alone, and the reasons, K and the mean are worked out here from these, as whole
numbers and fractions. That is this author's mean. The other program has a mean too, that of section 2b of rule_7.md in its kind `cells`, whose scores come from the standard
deviation. So the scores that the proved program gave to the cells are handed to it: past totals of 5,000,000 with `fine` more and `fine` less have the mean 5,000,000 and the
standard deviation `fine`, and a window of 5,000,000 + t then has the score t. Its mean, reason and K have to be those of the proved program, where no cell has reason 5.
Reason 5 is right only where [may_be_undecided] of the other program says that the rule allows it. How many scores each of the two left open is printed, and how many of the
proved one have a shape up to 10,000: these are the questions whose scale was made so that an edge meets H. Needs build.sh first, which runs it with one seed and a small COUNT. RAIN is another program, and REFERENCE another
folder, for a planted mistake."""
import collections, json, os, pathlib, random, subprocess, sys, tempfile
from fractions import Fraction as F
from math import floor
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent; sys.dont_write_bytecode = True
PROGRAM = os.environ.get('RAIN', str(root / 'native/build/rain_scores/rain_scores')); REFERENCE = pathlib.Path(os.environ.get('REFERENCE', str(root / 'reference/image_scores')))
NAMES = dict(Size=11, Window=12, Day=13, Rain=14, Weight=17, Least=18, Scale=19)
def option(w, *l): return l.index(w)
def line(q, short=None, fine=None):
    n = len(q['weights']); assert q['question'] == 'rain' and q['method'] == 'gamma' and all(len(v) == n for _, v in q['days'])
    front = [4, q['least'], option(q['spread'], 'n', 'n-1'), option(q['flat'], 'none', 'zero')] if fine is None else [5, q['least'], short, fine]
    return ' '.join('M' if v is None else str(v) for v in [*front, q['a'], q['b'], *q['now'], len(q['past']), *(x for w in q['past'] for x in w), n, *q['weights'], len(q['days']), *(x for d, v in q['days'] for x in [d, *v])])
def handed(q, cells, short, fine):
    """The question of the kind `cells` whose cells have these scores, or none."""
    m = 5_000_000; row = lambda v: [v] * len(cells)
    return dict(question='cells', weights=q['weights'], days=[[0, row(m - fine)], [1, row(m + fine)], [2, [None if why else m + t for t, why in cells]]], now=[2, 3], past=[[0, 1], [1, 2]], least=2, spread='n', flat='none', short=('leave', 'none')[short], fine=fine, a=q['a'], b=q['b'])
def main():
    seed, count = sys.argv[1:3]; done = collections.Counter(); wrong = 0; r = random.Random(int(seed)); sys.path[:0] = [str(REFERENCE), str(here)]; import image_scores as second; import model
    def right(q, a, score, why):
        """The proved score and reason of one question against those of the other program."""
        done['scores of the second program with reason 5'] += a['reason'] == 5
        if why == 5:
            table = dict(q['days']); past = [model.total(w, q['weights'], table) for w in q['past']]; done['scores of the proved program with reason 5'] += 1; done['of these with a shape up to 10,000, so at an edge'] += model.shape([p for p in past if p]) <= 10_000; return score is None and second.may_be_undecided(q)
        return a['reason'] == 5 or (score, why) == (a['score'], a['reason'])
    with tempfile.TemporaryDirectory(prefix='rain-') as d:
        IN, OUT = (pathlib.Path(d) / x for x in ('in', 'out')); p = subprocess.run([sys.executable, '-B', *([] if sys.pycache_prefix is None else ['-X', f'pycache_prefix={sys.pycache_prefix}']), 'made_up.py', seed, count, 'gamma', '--write'], cwd=REFERENCE, capture_output=True, text=True, check=True, timeout=1800); every = [json.loads(x) for x in p.stdout.splitlines()]
        more = [(r.randint(0, 1), r.choice((100, 100, 1000, 1, 7, r.randint(1, 1000), r.choice((0, 1001))))) for _ in every]; IN.write_text(''.join(line(q) + '\n' + line(q, *m) + '\n' for (q, _), m in zip(every, more)))
        p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True, timeout=1800); assert p.returncode == 0, (p.returncode, p.stderr[-300:]); out = [[None if w == 'M' else int(w) for w in l.split()] for l in OUT.read_text().split('\n')[:-1]]
    assert len(every) == int(count) and len(out) == 2 * len(every)
    for (q, a), (short, fine), one, area in zip(every, more, out[::2], out[1::2]):
        if 'refused' in a: ok = one == area == [NAMES[a['refused']]]; done['refused'] += 1
        else:
            ok = len(one) == 5 and one[0] == 0 and right(q, a, *one[1:3]) and one[3:] == [a['there'], a['wet']]; done[f'scores with reason {one[2] if len(one) > 2 else "?"}'] += 1; n = len(q['weights'])
            if not 1 <= fine <= 1000: ok &= area == [19]
            elif len(area) != 4 + 2 * n: ok = False
            else:
                cells = list(zip(area[4::2], area[5::2]))
                for i, (t, why) in enumerate(cells): u = {**q, 'weights': [1], 'days': [[d, [v[i]]] for d, v in q['days']], 'a': fine, 'b': 1}; ok &= right(u, second.answer(u), t, why); done['cells'] += 1
                known = [(w, t) for w, (t, why) in zip(q['weights'], cells) if why == 0]; k = sum(w for w, _ in known); whys = [why for _, why in cells]
                why = 3 if 5 in whys else 1 if k == 0 else 2 if short and any(whys) else 0; done[f'areas with reason {why}'] += 1
                ok &= area[:4] == [0, None if why else floor(F(sum(w * t for w, t in known) * q['a'], fine * k * q['b']) + F(1, 2)), why, k]
                if why != 3: u = second.answer(handed(q, cells, short, fine)); done['means by the second program'] += 1; ok &= [u.get('mean'), u.get('reason'), u.get('weight')] == area[1:4]
        if not ok:
            wrong += 1
            if wrong < 4: print('asked ', str(q)[:300], short, fine, '\n  second', a, '\n  proved', one, area[:12])
    for x in ('scores of the second program with reason 5', 'scores of the proved program with reason 5', 'of these with a shape up to 10,000, so at an edge'): done[x] += 0
    for k, v in sorted(done.items()): print(f'{v:8}  {k}')
    print(wrong, 'of', len(every), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()

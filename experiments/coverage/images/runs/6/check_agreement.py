"""Entry 198: the project's create_plot on made-up cells, with a stand-in for the drawing that keeps the texts, against the rule."""
import sys, types, random, math, warnings
sys.dont_write_bytecode = True
import numpy as np
from scipy import stats
import rule as r, project6
from rule import F, M
texts = []
class Draw:
    def __getattr__(self, k): return (lambda *a, **b: texts.append(a[2])) if k == 'text' else (lambda *a, **b: None)
W = project6.functions('computing/forest_additionality/ModelEval.py', ['create_plot'], {'np': np, 'stats': stats, 'plt': Draw(), 'sns': Draw()})
def project_of(x, y, area):
    texts.clear(); W['create_plot'](None, area, {'ActualDef': np.array(x), 'PredDef': np.array(y)}, 't', 'f', 'Default', 'Default'); return list(texts)
def words(a, n):
    """the texts of the plot from the rule's figures"""
    v = lambda k, d: 'nan' if a[k][0] is M else f'{a[k][0] / 10**d:.{d}f}'.replace('-0.0000', '0.0000') if a[k][0] else f'{0:.{d}f}'
    return [f"Theil-Sen : Y = {v('median slope', 4)} * X + {v('median intercept', 2)}", f"OLS : Y = {v('slope', 4)} * X + {v('intercept', 2)}", f'Samples = {n}', f"R^2 = {v('square', 4)}", f"MedAE = {v('error', 2)} ({v('percent', 2)}%)"]
rng = random.Random(198); bad = []; zero = lambda t: t.replace('-0.0000', '0.0000').replace('-0.00', '0.00')
for k in range(400):
    n = rng.choice([3, 5, 12, 60, 200]); x = [round(rng.choice([0, rng.uniform(0, 5e4), rng.expovariate(1e-3)]) * 100) for _ in range(n)]; y = [max(0, round(v * rng.uniform(.4, 1.5) + rng.gauss(0, 5e4))) for v in x]
    if len(set(x)) < 2: continue
    p = [zero(t) for t in project_of([v / 100 for v in x], [v / 100 for v in y], 100000)]; w = [zero(t) for t in words(r.agreement(list(zip(x, y)), 10**7, 2, (10**4, 1), (1, 1)), n)]
    bad += [(n, a, b) for a, b in zip(p, w) if a != b]
print('400 made-up plots, texts that differ:', len(bad)); [print('  ', b) for b in bad[:8]]
# without the step to 32 bits
import re
def numbers(t): return [float(v) for v in re.findall(r'-?\d+\.\d+', t)]
print('largest distance in a last digit that is shown:', max([abs(a - b) * 10**(len(re.findall(r'\.(\d+)', s)[0]) if i == 0 else 2) for _, s, t in bad for i, (a, b) in enumerate(zip(numbers(s), numbers(t)))], default=0))
for name, x, y in (('all actual areas equal', [5., 5., 5.], [1., 2., 4.]), ('no loss at all', [0., 0., 0.], [1., 2., 4.]), ('all predicted equal', [1., 2., 4.], [3., 3., 3.]), ('one cell', [5.], [6.]), ('no cell', [], []), ('two cells', [1., 2.], [2., 4.])):
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        try: print(name, project_of(x, y, 100000))
        except Exception as e: print(name, type(e).__name__, e)
    print('    rule', r.agreement([(int(a), int(b)) for a, b in zip(x, y)], 10**5, 2) if x else 'Size')
import time
v = [(rng.randint(0, 10**12), rng.randint(0, 10**12)) for _ in range(1000)]; t = time.time(); r.agreement(v, 10**14); print('1000 cells in fractions of Python, seconds', round(time.time() - t, 1))

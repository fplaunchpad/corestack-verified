"""Chintamani, 114 watersheds and 9 seasons, against reference/inputs/drought.py and the published layer."""
from data import *
r, cells, D = chintamani(); a = answers([(r, cells)], 'real'); get = lambda k: np.array([[s[k] for s in w] for w in a]).T
saved = lambda n: np.fromfile(root / f'native/build/inputs/{n}.bin', '<i4').reshape(9, 114)
day, week, mark = get('day'), get('week'), get('mark'); assert day.shape == (9, 114)
bad = [int((x != y).sum()) for x, y in ((day, np.array(D.onset_day)), (week, np.array(D.onset_week)), (day, saved('onset_day')), (week, saved('onset_week')), (day, saved('published_onset')))]
print(f'{day.size} seasons. Different: day {bad[0]}, week {bad[1]}, saved day {bad[2]}, saved week {bad[3]}, published day {bad[4]}')
print('marks', {k: int((mark == k).sum()) for k in (RAIN, BOTH, FALLBACK)}, 'pixels without rain', int(get('dry').sum()), 'days', len(np.unique(day)))
for y, k, d, w in zip(range(2017, 2026), get('kerala'), day, week): print(y, 'Kerala', k[0], 'days', d.min(), 'to', d.max(), 'weeks', *np.unique(w))
sys.exit(any(bad))

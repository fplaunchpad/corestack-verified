"""Entry 90 as a question to the finished program native/land_cover_years, part A: the shrub correction of each finished class with each class of Dynamic World, against rule.py. No Earth Engine."""
import pathlib, subprocess
import rule as r
RUN = pathlib.Path(__file__).resolve().parents[5] / 'native/build/land_cover_years/run'
part = lambda c: (1, 0, 0, 0, -1) if c == 1 else (0, c, 0, 0, -1) if c in (2, 3, 4) else (0, 0, 7, 0, -1) if c == 7 else (0, 0, 0, 6, -1) if c == 6 else (0, 0, 0, 5, c) if c in (8, 9, 10, 11) else (0, 0, 0, 0, -1)
case = [(c, d) for c in (0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11) for d in [None, *range(9)]]
out = subprocess.run([RUN, 'lines'], input=''.join(' '.join(map(str, (1, *part(c), -1 if d is None else d))) + '\n' for c, d in case), text=True, capture_output=True).stdout.split()
print(len(case), 'cases, different', sum(int(o) != r.label(c, *r.shrub(d))[0] for o, (c, d) in zip(out, case)), 'answers', len(out))

import json, datetime, numpy as np, sys, io, contextlib
with contextlib.redirect_stdout(io.StringIO()): 
    src = open('flat.py').read().split('r = np.random')[0]; exec(src)
s = json.load(open('../copy/experiments/coverage/images/runs/6/found.json')); n = diff = nan = 0; big = 0; tiny = 0
for k, x in s.items():
    if not k.startswith('chirps'): continue
    rain = {int(t)//86400000: v for t, v in x['answer']}; vals = np.array([v for v in rain.values() if v is not None]); tiny += ((vals > 0) & (vals < .0005)).sum()
    day = lambda y, d: (datetime.date(y, 7, d) - datetime.date(1970, 1, 1)).days
    for start, long in ((3, 28), (3, 7), (10, 7), (17, 7), (24, 7)):
        for season in range(2001, 2025):
            def tot(y, f):
                t = np.float32(0)
                for i in range(long): t += np.float32(f(rain[day(y, start) + i]))
                return t
            a, b = [[tot(y, f) for y in (*range(1981, season), season)] for f in (lambda v: v, lambda v: 0)]
            c = [sum(round(rain[day(y, start) + i] * 1000) for i in range(long)) / 1000 for y in (*range(1981, season), season)]
            u, v = [np.round(100 * g['spi'](np.array([z[-1]]), *[q for q in g['gamma_fit'](np.array(z[:-1])[:, None])])) for z in (a, c)]
            n += 1; diff += u[0] != v[0] and not (np.isnan(u[0]) and np.isnan(v[0])); big = max(big, abs(np.nan_to_num(u[0] - v[0])))
print(n, 'windows; hundredths that differ between the floats of the code and whole thousandths of each day:', diff, 'largest', big, 'days of less than half a thousandth', tiny)

"""How many questions of real rain are left open: real.py PROGRAM. The rain is that of CHIRPS at one cell of each of six places in India, the 30 days to 30 July of 1981 to 2024, as it is stored in
experiments/coverage/images/runs/6/found.json. Asked are the windows of 3 to 30 July and of each of the four weeks, for the seasons 2001 to 2024 against all years before, with `least` 3 and the scales
100 and 1,000: at each place, and as an area of all six with the weights 1 to 6. The answers are compared with those of model.py. Six cells are no estimate for India."""
import datetime, json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
def check(run):
    stored = json.loads((pathlib.Path(__file__).resolve().parents[2] / 'experiments/coverage/images/runs/6/found.json').read_text()); rain = [{int(t) // 86_400_000: v if v is None else round(v * 1000) for t, v in x['answer']} for k, x in stored.items() if k.startswith('chirps')]
    assert len(rain) == 6 and all(len(x) == 30 * 44 for x in rain); day = lambda y, d: (datetime.date(y, 7, d) - datetime.date(1970, 1, 1)).days; scores, areas, shapes = [], [], []
    for start, long in ((3, 28), (3, 7), (10, 7), (17, 7), (24, 7)):
        for season in range(2001, 2025):
            w = [(day(y, start), day(y, start) + long) for y in (season, *range(1981, season))]; days = sorted(d for a, b in w for d in range(a, b))
            for a in (100, 1000):
                for x in rain:
                    scores.append(e.rain(w, [1], [[d, x[d]] for d in days], a=a)); past = [model.total(v, [1], {d: [x[d]] for d in days}) for v in w[1:]]; wet = [p for p in past if p]
                    if len(set(wet)) > 1: shapes.append(model.shape(wet))
                areas.append(e.area_of(w, range(1, 7), [[d, *(x[d] for x in rain)] for d in days], fine=a, a=a))
    got = [[None if v == 'M' else int(v) for v in l.split()] for l in e.answers(run, [e.text(q) for q in scores + areas])]; bad = sum(g != model.rain_scores(q) for g, q in zip(got, scores + areas)); ones, more = got[:len(scores)], got[len(scores):]
    print(f'real rain: {len(ones)} scores, {sum(g[2] == 5 for g in ones)} left open, {sum(g[2] == 0 for g in ones)} with a number; {len(more)} areas, {sum(g[2] == 3 for g in more)} left open, {sum(g[2] == 0 for g in more)} with a number; shapes from {min(shapes):.2f} to {max(shapes):.1f}, {sum(s < 1 for s in shapes)} below 1; {bad} not as in model.py'); return bad
if __name__ == '__main__': sys.exit(check(sys.argv[1]) > 0)

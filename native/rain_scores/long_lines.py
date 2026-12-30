"""The longest lines that the rule allows, how large a stack they need, and how long the program takes: long_lines.py PROGRAM
The answers are those of model.py. Each run has a stack of the size that is named, in thousands of words of 8 bytes."""
import os, pathlib, random, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0; r = random.Random(5); G, T = 10 ** 9, 10 ** 7
def run(name, questions, stack=1024, wanted=None):
    global bad, done
    done += 1; text = ''.join(e.text(q) + '\n' for q in questions); want = ''.join(e.text(w) + '\n' for w in (wanted or map(model.rain_scores, questions)))
    with tempfile.TemporaryDirectory(prefix='rain-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(text); start = time.time()
        p = subprocess.run([RUN, i, o], capture_output=True, timeout=900, env=os.environ | {'OCAMLRUNPARAM': f'l={stack}k'}); took = time.time() - start; got = o.read_text() if o.exists() else ''
    good = (p.returncode, p.stdout, got) == (0, b'done\n', want); bad += not good; cells = sum(model.parts(q[6:])[1].__len__() if q[0] == 5 else 1 for q in questions)
    print(f'{"" if good else "WRONG "}{name}: {len(text):,} bytes, {took:.2f} s, {took / cells * 1000:.1f} ms a score, with a stack of {stack}k words' + ('' if good else f' {p.returncode} {got[:100]!r} and not {want[:100]!r}'), flush=True)
def days(n, c, top): return [[d, *(r.randint(0, top) for _ in range(c))] for d in range(n)]
if __name__ == '__main__':
    windows = [(83_639, 84_005)] + [(i * 418, i * 418 + 366) for i in range(200)]
    run('84,005 days, 200 windows of 366 days', [e.rain(windows, [G], days(84_005, 1, T), least=200, a=G, b=10 ** 6)]); run('84,006 days', [e.rain(windows, [G], days(84_006, 1, T))], wanted=[[11]])
    w = [(1000, 1366)] + [(i * 100, i * 100 + 100) for i in range(9)]; run('1,000 cells and 1,366 days as one score', [e.rain(w, [r.randint(1, G) for _ in range(1000)], days(1366, 1000, T), a=1000)])
    w = [(200, 201)] + [(i, i + 1) for i in range(200)]; run('an area of 1,000 cells and 200 years', [e.area_of(w, [r.randint(1, G) for _ in range(1000)], days(201, 1000, 300_000), a=1000, fine=1000)])
    # The smallest shape that the ranges allow, 0.0491: 146 past totals of 1, and three of 999 cells with the largest weight and 366 days with the largest rain. Asked for a little, a middle and the largest total.
    days_ = [[d, *[T] * 1000] for d in range(366)] + [[366, *[0] * 999, 1]] + [[367, *[0] * 999, T]]
    run('the smallest shape', [e.rain([w, *[(366, 367)] * 146, *[(0, 366)] * 3], [G] * 999 + [1], days_, a=1000) for w in ((366, 367), (367, 368), (0, 366))])
    # Questions of the size of real ones: 22 windows of a season at one cell with 44 past years, and one with a small shape and one with a large one.
    past = lambda f: [f() for _ in range(44)]; run('22 windows, 44 past years', [e.one(r.randint(0, 300_000), past(lambda: r.randint(20_000, 300_000))) for _ in range(22)])
    run('10 shapes far below 1', [e.one(r.randint(0, 300_000), past(lambda: int(10 ** r.uniform(0, 7)))) for _ in range(10)]); run('10 shapes from 2,000 to 10,000', [e.one(10 ** 6 + r.randint(-9000, 9000), past(lambda: 10 ** 6 + r.randint(-20_000, 20_000))) for _ in range(10)])
    print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

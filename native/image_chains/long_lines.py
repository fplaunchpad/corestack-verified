"""The largest questions that the rule allows, and one more of each: long_lines.py FOLDER. The answers are those of model.py, or worked out from the words where
numbers stand behind the question."""
import os, pathlib, random, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
bad = done = 0; r = random.Random(5); G, M, DAY = e.G, None, e.DAY; FOLDER = ''
def one(program, name, q, *want, stack=1024):
    global bad, done
    done += 1; want = want or getattr(model, program)(q)
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_bytes(e.struct.pack(f'<{len(q)}q', *q) if program == 'dates' else (e.text(q) + '\n').encode()); start = time.time()
        p = subprocess.run([str(pathlib.Path(FOLDER).resolve() / f'image_chains_{program}'), i, o], capture_output=True, timeout=900, env=os.environ | {'OCAMLRUNPARAM': f'l={stack}k'}); took = time.time() - start; got = ' '.join('M' if x == '-' else x for x in o.read_text().split()) if o.exists() else ''
    good = (p.returncode, p.stdout) == (0, b'done\n') and e.fits(want, got); bad += not good
    print(f'{"" if good else "WRONG "}{program}, {name}: {len(q):,} numbers, {took:.1f} s' + ('' if good else f' {p.returncode} {p.stderr[:80]!r} {got[:200]} and not {str(want)[:200]}'), flush=True)
def values():
    s = [e.sensor([3, 8], [e.REFLECT, e.back(*e.O_NEAR)], [e.REFLECT, e.back(*e.O_RED)], (-3, 3, 1)), e.PLAIN]
    def shots(n, days=1): return [e.shot(r.randint(1, 60_000), r.randint(1, 60_000), r.randrange(days * DAY), *((1, (r.choice((0, 4, 1)), 0)) if r.random() < .5 else (2, ()))) for _ in range(n)]
    for what in (1, 2, 3, 4): one('values', f'10,000 images, question {what}', e.ask(what, *shots(10_000), sensors=s))
    for what in (2, 3, 4): one('values', f'1,000 windows, question {what}', e.ask(what, *shots(3000, 1000), w=e.steps(0, 1000, 1, 2, 2), sensors=s))
    for what in (1, 2, 3, 4): one('values', f'300 images with e = 149, question {what}', e.ask(what, *((((r.randint(1, 10 ** 16)), 149), (r.randint(1, 10 ** 16), 149)) for _ in range(300)), sensors=[e.sensor((), [e.forth(G - 1, 10 ** 12, G - 7)] * 3, [e.back(G - 3, -10 ** 12, G - 9)] * 3)]))
    level = [(3, 1)] * 10_000; one('values', '10,000 level images', e.ask(3, *level), 0, 500_000, 0, 10_000, 10_000); one('values', '10,001 images', e.ask(3, *level, (3, 1)), e.SIZE)
    one('values', '1,001 windows', e.ask(3, w=e.steps(0, 1000, 1, 1)), e.SIZE)
def cells():
    n = 1000; l = [(8 * i, 8, [r.choice((M, r.randint(-99, 9999), r.randint(0, 9999))) for _ in range(4)]) for i in range(n)]
    for days in (0, 1): one('cells', f'1,000 images in 263 months, days {days}', e.cell(*l, w=[1, 1970, 1, 263, 0, 0], days=days)); one('cells', f'1,000 images in one window, days {days}', e.cell(*l, w=e.one(0, 8000), days=days, a=G, b=7))
    one('cells', '1,000 windows', e.cell(*l, w=e.steps(0, 7992, 8, 366), days=1, least=366))
    one('cells', '1,001 images', e.cell(*l, (8000, 8, (1, 1, 1, 1))), e.SIZE)
def dates():
    n = 1000; weights = [r.randint(1, 10 ** 12) for _ in range(n)]; years = list(range(1970, 2200)); r.shuffle(years)
    maps = [(y, [r.choice((M, 1, 2, 3)) for _ in range(n)]) for y in years]; shots = [(r.randint(0, 83_600), [r.choice((M, r.randint(-99, 99))) for _ in range(n)]) for _ in range(1000)]
    one('dates', '230 years, 1,000 images, 1,000 pixels', e.dated(weights, maps, shots, lists=((1,), (2, 3), None), A=0, length=365))
    one('dates', '231 maps', e.dated((1,), [(y, (8,)) for y in [*range(1970, 2200), 1970]], []), 20)
    one('dates', '1,001 maps', e.dated((1,), [(1970, (8,))] * 1001, []), 11); one('dates', '1,001 images', e.dated((1,), e.TWO and [(2017, (8,))], [(e.A0, (1,))] * 1001), 11)
    one('dates', '1,000 images on the last day', e.dated((1,), [(2199, (8,))], [(84_005, (1,))] * 1000, A=84_005))
if __name__ == '__main__':
    FOLDER = sys.argv[1]
    for f in (values, cells, dates): f()
    print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

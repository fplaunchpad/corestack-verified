"""The largest questions that the rule allows, and one more of some: long_lines.py FOLDER. The answers are those of model.py."""
import os, pathlib, random, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
bad = done = 0; r = random.Random(5); FOLDER = ''
def one(name, q, stack=1024, program='month', answer=model.month):
    global bad, done
    done += 1; want = e.text(answer(q))
    with tempfile.TemporaryDirectory(prefix='chains-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(e.text(q) + '\n'); start = time.time()
        p = subprocess.run([str(pathlib.Path(FOLDER).resolve() / f'image_chains_2_{program}'), i, o], capture_output=True, timeout=900, env=os.environ | {'OCAMLRUNPARAM': f'l={stack}k'}); took = time.time() - start; got = o.read_text().strip() if o.exists() else ''
    good = (p.returncode, p.stdout) == (0, b'done\n') and got == want; bad += not good
    print(f'{"" if good else "WRONG "}{name}: {len(q):,} numbers, {took:.1f} s' + ('' if good else f' {p.returncode} {p.stderr[:80]!r} {got[:200]} and not {want[:200]}'), flush=True)
def scene(k): return (r.randrange(k * e.DAY), [r.randint(0, 65_535) for _ in range(8)])
def image(t, n): return (t, [[[r.choice((None, r.randint(-99, 99), r.randint(-e.E18, e.E18))) for _ in range(n)] for _ in range(4)] for _ in range(17)])
def grown(n):
    """A tree of 2 n + 1 nodes: each split has a leaf on one side."""
    return [k for i in range(n) for k in ((r.randint(0, 25), r.randint(-e.G, e.G), 2 * i + 1, 2 * i + 2), r.randint(-e.G, e.G))] + [7]
crop = e.load('crop_examples', pathlib.Path(__file__).resolve().parent / 'crop/examples.py')
def year(n, images, modis, centres, e_, *, hard=0, leave=1):
    """[n] dates. The images have whole numbers up to 10,000, or with [hard] numbers of 16 digits with an e up to [e_] and three lines for each band. The centres have [e_]."""
    f = lambda: (r.randrange(1, crop.T16), r.randrange(e_ + 1)) if hard else (r.randrange(1, 10_001), 0); line = lambda: (1, r.randrange(10 ** 8, 10 ** 9), r.randrange(10 ** 11, 10 ** 12), r.randrange(10 ** 8, 10 ** 9)); l = [line() for _ in range(3 * hard)]
    return crop.ask(B=n * 16 - 1, sensors=[crop.sensor(p=l, q=l)], images=[(r.randrange(n * 16) * crop.DAY, 1, (), f(), f()) for _ in range(images)], seen=[(r.randrange(n * 16) * crop.DAY, r.randrange(-2000, 10_000), r.choice((0, 0, 1))) for _ in range(modis)], mark=0, least=1,
        centres=[(i % 200, [f() if hard else (r.randrange(-2 ** 24, 2 ** 24), e_) for _ in range(n)]) for i in range(centres)], leave=range(200, 200 + leave))
def crops():
    one_ = lambda name, *l, **k: one(f'crop, {name}', year(*l, **k), program='crop', answer=crop.model.crop)
    one_('a year of 23 dates and 37 centres', 23, 46, 46, 37, 40); one_('a year, numbers of 16 digits with e up to 149', 23, 46, 46, 37, 149, hard=1)
    one_('400 dates, 900 images of each kind, 1,000 centres', 400, 900, 900, 1000, 40, leave=56); one_('400 dates, 10,000 images of each kind', 400, 10_000, 10_000, 9, 40)
if __name__ == '__main__':
    FOLDER = sys.argv[1]; some = [grown(20) for _ in range(9)]
    one('400 scenes, 5,000 weather images', e.ask([scene(625) for _ in range(400)], [image(3 * e.HOUR * i, 1) for i in range(5000)], some, w=[1, 1970, 1, 21, 0, 0], right=1, up=2))
    one('400 scenes of one day, 5,000 weather images of it', e.ask([scene(1) for _ in range(400)], [image(40_000_000 + i, 1) for i in range(5000)], some, right=1, up=2))
    one('14 months, 400 scenes, 3,408 weather images of side 4', e.ask([scene(426) for _ in range(400)], [image(3 * e.HOUR * i, 16) for i in range(3408)], some, w=[1, 1970, 1, 14, 0, 0], right=1, up=2, a=e.G, b=7))
    one('1,000 trees', e.ask([scene(1) for _ in range(9)], [image(4 * 10 ** 7, 1)], [grown(30) for _ in range(1000)]))
    one('a tree of 99,999 nodes', e.ask([scene(1)], [image(4 * 10 ** 7, 1)], [grown(49_999)])); one('a tree of 100,001 nodes', e.ask([scene(1)], [image(4 * 10 ** 7, 1)], [grown(50_000)]))
    one('1,000 windows', e.ask([scene(1000) for _ in range(400)], [image(e.DAY * i, 1) for i in range(1000)], some, w=e.steps(0, 1000, 1, 366)))
    crops()
    print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

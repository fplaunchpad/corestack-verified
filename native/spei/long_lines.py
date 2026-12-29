"""The longest series that the rule allows, how large a stack it needs, and how long the program takes: long_lines.py PROGRAM
The answers are those of model.py. Each run has a stack of the size that is named, in thousands of words of 8 bytes."""
import os, pathlib, random, subprocess, sys, tempfile, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import examples as e
import model
RUN = str(pathlib.Path(sys.argv[1]).resolve()); bad = done = 0; r = random.Random(5); G = 10 ** 9
def run(name, questions, stack=256, wanted=None):
    global bad, done
    done += 1; text = ''.join(e.text(q) + '\n' for q in questions); want = None if wanted is None else ''.join(e.text(w) + '\n' for w in wanted)
    with tempfile.TemporaryDirectory(prefix='spei-') as t:
        i, o = pathlib.Path(t) / 'in', pathlib.Path(t) / 'out'; i.write_text(text); start = time.time()
        p = subprocess.run([RUN, i, o], capture_output=True, timeout=900, env=os.environ | {'OCAMLRUNPARAM': f'l={stack}k'}); took = time.time() - start; got = o.read_text() if o.exists() else ''
    good = (p.returncode, p.stdout) == (0, b'done\n') and (got == want if want is not None else got.count('\n') == len(questions)); bad += not good
    print(f'{"" if good else "WRONG "}{name}: {len(text):,} bytes, {took:.2f} s, {took / len(questions) * 1000:.0f} ms a question, with a stack of {stack}k words', flush=True)
def one(name, q, **more): run(name, [q], wanted=[model.values(q)], **more)
def series(y, top): return [r.randint(-top, top) for _ in range(12 * y + 6)]
if __name__ == '__main__':
    one('200 years', e.ask(series(200, G), until=2201, least=20)); one('200 years, few values', e.ask(series(200, 1), until=2201, least=200))
    one('200 years, far 8,000', e.ask(series(200, G), until=2201, a=1000, far=8000)); one('one of 200 years missing', e.ask([None] * 12 + series(199, G), until=2201))
    for n in (2407, 100_000, 3_000_000): run(f'{n:,} months', [e.ask([5] * n)], wanted=[[11]])
    # Questions of the size of real ones: 21 years in the scale of hundredths, which has the table, and in two others, which have not.
    for name, a, b, far, n in (('a = 100', 100, 1, 800, 20), ('a = 100, far 300', 100, 1, 300, 20), ('a = 10', 10, 1, 80, 20), ('a = 1,000', 1000, 1, 8000, 2)):
        run(f'{n} pixels of 21 years, {name}', [e.ask(series(21, 300_000), 2004, 2004, 2024, 20, a, b, far) for _ in range(n)])
    print(f'long lines: {done - bad} of {done} as they should be'); sys.exit(bad > 0)

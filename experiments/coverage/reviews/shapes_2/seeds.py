"""seeds.py PROGRAM...: the 10,000 made-up questions that runner_test.py asks (seeds 100 to 103), and the 36,000 of the README for the reference are not among them."""
import sys, pathlib, random, subprocess, tempfile
O = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(O / 'base/native/shapes')); from model import answer, made, say
q = []
for s in range(100, 104): r = random.Random(s); q += [say(made(r)) for _ in range(2500)]
w = [answer(l) for l in q]
for p in sys.argv[1:]:
    with tempfile.TemporaryDirectory() as t:
        i, o = pathlib.Path(t) / 'i', pathlib.Path(t) / 'o'; i.write_text(''.join(l + '\n' for l in q)); subprocess.run([p, i, o], capture_output=True); g = o.read_text().split('\n')
    bad = [(a, b, c) for a, b, c in zip(q, w, g) if b != c]; print(p, len(bad), 'of', len(q), 'differ', bad[:1] and [x[:200] for x in bad[0]])

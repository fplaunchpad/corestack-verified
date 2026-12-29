"""witness.py: for changes that a test or a proof can miss, a question with the right answer (the unchanged program, and model.py) and the wrong one."""
import sys, pathlib, subprocess, tempfile, json
O = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(O / 'fix')); import examples as X; from model import answer
def ask(p, q):
    with tempfile.TemporaryDirectory() as t:
        i, o = pathlib.Path(t) / 'i', pathlib.Path(t) / 'o'; i.write_text(q + "\n")
        try: subprocess.run([p, i, o], capture_output=True, timeout=5); return o.read_text().strip()
        except subprocess.TimeoutExpired: return "DOES NOT END"
E = X.E; N, K, M, T, E15 = None, X.K, X.M, X.T, X.E15
extra = [('a02 point', X.say(X.repair('odd', K, K, X.one(T, 0, 0, 2, 2), [(T, 0), (T, 2 * T)]))), ('c01', X.say(X.repair('odd', 1, 1, [X.up(1, [(0, 0), (3, 0), (0, 3)])], []))),
 ('four shapes', X.say(X.merge('touch', 'each', [[]], [[], [], []]))), ('c04', next(q for n, q, _ in E if n == '4.1, centre')), ('c10', '3 0 0 1 2 5'), ('a07', X.say(X.merge('touch', 'each', [], [[], [], []]))),
 ('a09', X.say(X.records('zero', 'first', 0, ['a'], ['a', 'a'], [], [])))]
R = {}
for b in sorted((O / 'bins').iterdir()):
    if b.name[0] not in sys.argv[1]: continue
    hit = next(((n, q, ask(O / 'bins/base', q), ask(b, q)) for n, q in [(n, q) for n, q, _ in E[-15:] + E[:-15]] + extra if (ask(b, q) != answer(q))), None) if True else None
    R[b.name] = hit; print(b.name, hit and (hit[0], hit[1][:260], '| right', hit[2][:120], '| wrong', hit[3][:120]), flush=True)
json.dump(R, open(O / f'witness_{sys.argv[1]}.json', 'w'))

"""witness.py NUMBER ...: for each changed program, one input with its answer beside the right one (by own.py), how many answers by hand find it, and which of the new laws refuses it."""
import sys, pathlib, subprocess, tempfile
here = pathlib.Path(__file__).resolve().parent; native = here.parent; sys.path[:0] = [str(here), str(native / 'image_places/day')]
import examples as X, own; from changes import L
G = 10 ** 9; T0 = X.T0; far = X.FAR
def image(t, lists): return X.image(t, lists)
asks = {1: X.ask(block=(0, 0, 1, 1)), 2: X.ask(block=(0, 0, 1, 1)), 3: [1, 2, 3], 4: X.ask(forests=[(z, [[z]]) for z in range(20, 31)] + [(8, [[1000]])]), 5: X.ask(forests=[(8, [[0]] * 100 + [[101_000]])]),
  6: X.ask(forests=[(7, [[1000]]), (8, [[2000]])]), 7: X.ask(weather=[image(T0, {1: [5 * G], 2: [7 * G]})], forests=[(8, [[(10, 6 * G, 1, 2), 100, 200]])]), 8: X.ask(weather=[]), 9: X.ask(zones=[(z, far) for z in range(9, 59)] + [X.EIGHT]),
  10: X.ask(X.INDIA, (1031, 305, 2, 2), [image(T0, {k: [None, 1, 1, 1] for k in range(17)})], leave=1), 11: X.ask(bands=(20000, 1, 1, 1, 1, 1, 1, 1), forests=[(8, [[(7, 5000 * G, 1, 2), 100, 200]])]), 12: X.ask(forests=[(8, [[5]])], b=2),
  13: X.ask(X.WHOLE, X.SIXTEEN, degree=1), 15: X.ask(zones=[(3, [[[(0, 595 * 10 ** 14)]]]), X.EIGHT]), 16: X.ask(zones=[(z, far) for z in range(9, 100)] + [X.EIGHT]), 17: X.ask(X.WHOLE, X.SIXTEEN, [image(T0, {0: [G, G, 0, 0, G, None] + [0] * 10})] and [X.image(T0, {0: [9 * G, 9 * G, 0, 0, 9 * G, None, 0, 0] + [0] * 8}, 16)], degree=1, code=1, forests=[(8, [[(9, 1_800_000_000, 1, 2), 100, 200]])]),
  46: X.ask(weather=[image(T0, {9: [10 ** 18 + 1]})], zones=[])}
def run(program, questions):
    with tempfile.TemporaryDirectory() as d:
        a, b = d + '/a', d + '/b'; open(a, 'w').write(''.join(X.text(q) + '\n' for q in questions)); subprocess.run([str(program), a, b], check=True, stdout=subprocess.DEVNULL); return open(b).read().split('\n')[:-1]
hand = X.by_hand(); right = native / 'build/image_places_day/image_places_day'
for n in map(int, sys.argv[1:] if __name__ == '__main__' else []):
    c = next(c for c in L if c['n'] == n); d = native / f'build/rev2/c{n}'; q = asks.get(n)
    if q: q = list(q); print(n, c['what'], '\n   question', X.text(q)[:260], '\n   right', run(right, [q])[0], ' changed', run(d / 'program', [q])[0])
    got = run(d / 'program', [h[3] for h in hand]); found = [h[2] for h, g in zip(hand, got) if X.text(h[4]) != g]; print('   answers by hand that find it:', len(found), found[:2])
    (d / 'reply_laws.ml').write_text((here / 'reply_laws.ml').read_text()); r = subprocess.run([str(native / 'areas/voxc'), *'-O3 -w +228-222-226 -warn-error +228 -c reply_laws.ml'.split()], cwd=d, capture_output=True, text=True)
    s = (r.stdout + r.stderr).split('\n'); print('   new laws:', 'ACCEPTED' if r.returncode == 0 else ' / '.join(x.strip()[:200] for x in s if x.startswith('File') or 'Error' in x or 'let (' in x or 'let rec (' in x), flush=True)

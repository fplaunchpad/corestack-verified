"""The open scores of the author's 6,000 made-up questions, looked at with oracle.py."""
import json, subprocess, sys, collections; from oracle import *
c = collections.Counter(); far = 0; ex = []
for seed in (6, 7, 8):
    p = subprocess.run([sys.executable, '-B', 'made_up.py', str(seed), '2000', 'gamma', '--write'], cwd='../copy/reference/image_scores', capture_output=True, text=True, check=True); qs = []
    for l in p.stdout.splitlines():
        q, a = json.loads(l); q = dict(kind=4, least=q['least'], spread=int(q['spread'] != 'n'), flat=int(q['flat'] != 'none'), a=q['a'], b=q['b'], now=q['now'], past=q['past'], cells=q['weights'], days=q['days']); qs.append(q)
    qs += [dict(q, kind=5, short=0, fine=100) for q in qs]
    open('t/i', 'w').write(''.join(line(q) + '\n' for q in qs)); subprocess.run(['../prog', 't/i', 't/o'], check=True, stdout=subprocess.DEVNULL)
    for q, l in zip(qs, open('t/o')):
        g = [None if w == 'M' else int(w) for w in l.split()]; bad, notes = check(q, g); c['questions'] += 1; c['wrong'] += bool(bad)
        if bad: print(bad, line(q)[:300])
        for y, al, near in notes:
            c['scores'] += 1
            if y == 5:
                k = 'open, shape above 10,000' if al is not None and al > 10000 else 'open, at an edge'; c[k + f' (kind {q["kind"]})'] += 1
                if al is None or al <= 10000: far = max(far, near); ex.append((q['a'], q['b'], len(q['past'])))
print(dict(c), 'farthest from an edge', far); print(ex[:12])

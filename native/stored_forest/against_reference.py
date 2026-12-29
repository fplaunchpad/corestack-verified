"""against_reference.py SEED COUNT [KIND]: COUNT made-up questions, with the trees as lists of nodes (KIND list, the default) or most of them as texts (text), answered by the proved program and by reference/stored_forest, which another author wrote from the words of
the rule alone. Needs build.sh first. FOREST is another program, and REFERENCE another folder, for a planted mistake."""
import collections, json, os, pathlib, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; root = here.parent.parent
PROGRAM = os.environ.get('FOREST', str(root / 'native/build/stored_forest/stored_forest')); REFERENCE = pathlib.Path(os.environ.get('REFERENCE', str(root / 'reference/stored_forest')))
REASONS = {x: i + 11 for i, x in enumerate(('Size', 'Scene', 'Time', 'Weather', 'Place', 'Zone', 'Tree', 'Scale'))}

def line(q):
    x1, x2, y1, y2, x, y = q['place']; l = [('none', 'leave').index(q['short']), q['a'], q['b'], q['time'], x1, x2, y1, y2, len(q['zones']), *q['zones'], len(q['images'])]
    for t, quantities in q['images']: assert len(quantities) == 17 and all(len(c) == 4 for c in quantities); l += [t, *(v for c in quantities for v in c)]
    l.append(len(q['forests']))
    for zone, trees in q['forests']:
        l += [zone, len(trees)]
        for tree in trees:
            if isinstance(tree, str): l += [-1, len(tree), *tree.encode('ascii')]; continue
            l.append(len(tree))
            for node in tree: assert len(node) in (1, 4); l += [0 if len(node) == 1 else 1, *node]
    assert q['question'] == 'forest' and len(q['pixel']) == 8; return [*l, 1, x, y, *q['pixel']]

def main():
    seed, count, kind = (*sys.argv[1:], 'list')[:3]; done, wrong = collections.Counter(), 0
    with tempfile.TemporaryDirectory(prefix='forest-') as d:
        asked, IN, OUT = (pathlib.Path(d) / x for x in ('asked', 'in', 'out'))
        with open(asked, 'w') as f: subprocess.run([sys.executable, 'made_up.py', seed, count, kind, '--write'], cwd=REFERENCE, stdout=f, check=True)
        with open(asked) as f, open(IN, 'w') as g:
            for x in f: g.write(' '.join('M' if v is None else str(v) for v in line(json.loads(x)[0])) + '\n')
        p = subprocess.run([PROGRAM, IN, OUT], capture_output=True, text=True); assert p.returncode == 0, (p.returncode, p.stderr[-300:]); n = 0
        with open(asked) as f, open(OUT) as g:
            for x, got in zip(f, g, strict=True):
                q, a = json.loads(x); want = [REASONS[a['refused']]] if 'refused' in a else [0, *a['answer']]; got = [None if w == 'M' else int(w) for w in got.split()]; n += 1
                done[f'refused: {a["refused"]}' if 'refused' in a else f'reason {a["answer"][1]}'] += 1
                if want != got:
                    wrong += 1
                    if wrong < 4: print('  asked ', str(q)[:700], '\n  second', want, '\n  proved', got)
        assert n == int(count), n
    for k, n in sorted(done.items()): print(f'{n:7}  {k}')
    print(wrong, 'of', sum(done.values()), 'differ'); sys.exit(bool(wrong))
if __name__ == '__main__': main()

#!/usr/bin/env python3
"""Compares the built program with reference/trees, which another author wrote from the rule alone. A test, not a proof.

    against_reference.py [SEED] [COUNT]      needs build.sh first

COUNT cases of reference/trees/made_up.py, spread over its functions. Each is written as a file for `trees`, and every pixel of the
result is compared. Three years to 25 m is a chain: the map that entry 206 makes is the input of 216. Trees of a single year are
entry 206 with one map three times. Of a refusal only that both refuse is compared, as the rule lets any reason be named.
Left out and counted: what a file of whole numbers cannot say (rows of unequal length, maps of unequal size, fractions, numbers
beyond 32 bits in a map), and the sides of pixels from latitudes, which the program does not make. The number of each kind is
printed, so that an empty comparison is seen."""
import array, collections, pathlib, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True; root = pathlib.Path(__file__).resolve().parents[2]; sys.path.insert(0, str(root / 'reference/trees')); import made_up
RUN = root / 'native/build/trees_proof/trees'; seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1; count = int(sys.argv[2]) if len(sys.argv) > 2 else 6000
WORDS = {'tree': 0, 'class': 1, 'none': 0, 'open': 1, 'smallest': 0, 'middle': 1, 'density': 0, 'height': 1, 'drop': 0, 'name': 1}
UNSAID = ('rows of different lengths', 'maps of different sizes', 'not a whole number', 'number of widths', 'number of heights', 'number of areas')
done, wrong = collections.Counter(), 0
class CannotSay(Exception): pass
def word(w, table=WORDS): return table.get(w, 2) if isinstance(w, str) else w
def text(entry, maps, arguments, rows=None):
    H, D = len(maps[0]), len(maps[0][0]) if maps[0] else 0
    arguments = [*arguments, *[0] * (5 - len(arguments))]
    if any(type(v) is not int or abs(v) >= 2 ** 63 for v in arguments): raise CannotSay
    b = struct.pack('<8q', entry, H, D, *arguments)
    try:
        for r in zip(*rows) if rows else (): b += struct.pack('<3q', *r)
        for m in maps:
            for line in m: b += struct.pack(f'<{len(line)}i', *line)
    except struct.error: raise CannotSay from None
    return b
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t)
    def run(*file):
        """The map that comes out, as rows, or None when the input is refused."""
        (t / 'in').write_bytes(text(*file)); (t / 'out').unlink(missing_ok=True)
        r = subprocess.run([RUN, t / 'in', t / 'out'], capture_output=True, text=True); page = r.stdout.split()
        if r.returncode == 2 and page[:1] == ['refused']: assert not (t / 'out').exists(); return None
        assert r.returncode == 0 and page[0] == 'made', (r, file[0]); H, D = map(int, page[1:])
        a = array.array('i', (t / 'out').read_bytes()); assert len(a) == H * D
        return [list(a[i * D:(i + 1) * D]) for i in range(H)]
    def program(name, a):
        """[(what, result)] for a case of the second program."""
        if name == 'trees_of_classes': return [run(206, [a[0]] * 3, [0])]
        if name == 'trees_of_years': return [run(206, a[:3], [word(a[3])])]
        if name == 'trees_on_25m': return [run(216, a[:1], [word(a[1])])]
        if name == 'trees_of_years_on_25m':
            vote = word(a[3]); years = run(206, a[:3], [vote, int(vote == 1)])
            return [years if years is None else run(216, [years], [vote, int(vote == 0)])]
        if name == 'trees_of_glc': return [run(182, a, [])]
        if name == 'patches':
            trees, w, h, area, join, least, width, gaps, outside = a; first = [join, word(gaps), word(outside), least]
            return [run(217, [trees], first, (w, h, area)), run(207, [trees], [*first, width], (w, h, area))]
        if name == 'change_of_patches': return [run(218, a, [])]
        if name == 'context': c, w, h, circle, gaps, outside = a; return [run(209, [c], [0, word(gaps), word(outside), 0, circle], (w, h, [1] * len(w)))]
        if name == 'context_of_years': return [run(210, a[:3], [word(a[3])])]
        if name == 'canopy': c, trees, kind, blank, gaps = a; return [run(212, [c, trees], [word(kind), word(gaps), word(blank)])]
        if name == 'overall_change': loss, gain, health, blank, clash, gaps = a; return [run(213, [loss, gain, health], [word(clash, {'order': 0, 'open': 1}), word(gaps), word(blank)])]
        raise AssertionError(name)
    for i in range(count):
        name, a = made_up.case(seed * 1_000_000 + i); x = made_up.answer(name, a); no = made_up.refused(x)
        if name == 'sides_of_rows': done['left out: sides of pixels'] += 1; continue
        if no and x[1] in UNSAID: done['left out: a file cannot say it'] += 1; continue
        want = [None] * (1 + (name == 'patches')) if no else list(x.values()) if isinstance(x, dict) else [x]
        if no and name == 'patches' and x[1] == 'width out of range': want = want[1:]   # sizes do not need the width of the ring
        try: got = program(name, a)[-len(want):]
        except CannotSay: done['left out: a file cannot say it'] += 1; continue
        done[name + (', refused' if no else '')] += 1
        if got != want:
            wrong += 1
            if wrong <= 5: print('DIFFERS', name, str(a)[:700], '\n  program  ', str(got)[:400], '\n  reference', str(x)[:400])
print(f'seed {seed}: {wrong} differ of {sum(n for k, n in done.items() if not k.startswith("left"))}; {dict(sorted(done.items()))}'); sys.exit(wrong > 0)

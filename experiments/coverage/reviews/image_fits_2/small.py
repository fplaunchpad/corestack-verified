"""Smallest inputs for the changes that no answer worked out by hand refuses. small.py PROGRAM FOLDER_OF_PROGRAMS : the right answer is that of PROGRAM and of mine.py."""
import subprocess, sys, tempfile, os, pathlib
sys.dont_write_bytecode = True; sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import mine
D = mine.DAY; M = None
def ser(own, mod, a=10**6, b=1, B=16, least=2, before=8, after=8): return [1, 0, B, 16, 16, 0, before, after, 0, 3, least, 0, a, b, len(own), len(mod)] + sum(own, []) + sum(mod, [])
Q = {
 'E1': ser([[0, 1, 1]], [[16 * D, -1, 0]]), 'E2': ser([[0, 1, 1]], [[16 * D, 0, 0]]),
 'E3': [2, 3, 12, 0, 0, 1, 1, 1, 20, 0, 0, 0, 0, -1, -2, -3, -3, -3, -3, -4, -4, -5, -5, -5, -5, -6, -7, -8, -9],
 'E5': [3, 1, 2, 1, 1, 1, 1, 4, 0, 0, 0, 0, 0, 1, 2, 1], 'E6': [3, 1, 2, 10000, 1, 1, 1, 3, 0, 0, 1, 0, 2, 1],
 'E7': ser([[0, 1, 1], [16 * D, 0, 1]], [[0, 2, 0], [16 * D, 1, 0], [32 * D, 0, 0]], a=1, B=32), 'E8': ser([[0, 1, 1], [0, M, M]], [], B=0),
 'E9': ser([[0, 1, 1], [16 * D, 0, 1]], [[0, 0, 0], [16 * D, 4, 0], [32 * D, 1, 0], [32 * D, 1, 0], [32 * D, 3, 0]], B=32),
 'E10': ser([[0, 1, 1], [16 * D, 0, 1]], [[0, 10**7, 0], [16 * D, 0, 0]]), 'E11': ser([[0, 1, 1], [16 * D, 0, 1]], [[0, 2, 0], [16 * D, 0, 0], [32 * D, 0, 0], [32 * D, 1, 0]], B=32),
 'E12': ser([[0, 3, 1], [16 * D, 0, 1]], [[0, 2, 0], [16 * D, 0, 0], [32 * D, 3, 0]], a=1, B=32),
 'C5': ser([[0, 1, 1], [16 * D, 0, 1]], [[0, 2, 0], [16 * D, 0, 0], [32 * D, 1, 2], [32 * D, 1, 0], [32 * D, 1, 1]], B=32)}
Q['C5'][8] = 1
t = lambda l: ' '.join('M' if v is M else str(v) for v in l)
def ask(p, q):
    with tempfile.TemporaryDirectory() as d:
        a, b = os.path.join(d, 'i'), os.path.join(d, 'o'); open(a, 'w').write(t(q) + '\n'); subprocess.run([p, a, b], check=True, capture_output=True); return open(b).read().strip()
if __name__ == '__main__':
    for n, q in Q.items():
        w = ask(sys.argv[1], q); assert w == t(mine.reply(q)); p = os.path.join(sys.argv[2], f'prog_{n}'); g = ask(p, q) if os.path.exists(p) else '-'
        print(n, '|', t(q), '| right', w, '| wrong', g, '' if g != w else '  SAME')

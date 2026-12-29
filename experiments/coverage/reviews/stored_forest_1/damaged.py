"""Tables that were damaged and are still taken: damaged.py RUNNER"""
import sys, pathlib, subprocess, tempfile, importlib.util
s = importlib.util.spec_from_file_location('own', pathlib.Path(__file__).with_name('own.py')); own = importlib.util.module_from_spec(s); s.loader.exec_module(own)
G = 10**9; A = [(2, G//2, 1, 2), (30_000_000,), (50_000_000,)]; B = [(8, 285_720_800_000, 1, 2), (20_000_000,), (40_000_000,)]; cells = [[0]*4]*16 + [[x*G for x in (290, 300, 310, 320)]]
P = [2, 2, 1000, 1000, 2000, 1000, 3000, 2000, 1000, 40000]
D = [(2, G//2, 1, 2), (2, 6*G//10, 3, 4), (50_000_000,), (30_000_000,), (99_000_000,)]   # node 4 asks for feature 2 above 0.6 below a way with at most 0.5
def q(f, **m): return dict(leave=0, a=1, b=10**4, time=0, place=[0, 4, 0, 4], zones=[7], images=[(0, cells)], forests=[(7, f)], pixels=[P]) | m
sw = lambda t: [(*t[0][:2], t[0][3], t[0][2]), *t[1:]]
L = [('whole', q([A, B])), ('one tree lost', q([A])), ('a tree twice', q([A, B, B])), ('two names exchanged', q([sw(A), B])), ('two leaves exchanged', q([[A[0], A[2], A[1]], B])), ('a split lost with all behind it, a leaf in its place', q([[(50_000_000,)], B])),
     ('leaves in billionths', q([[A[0], (3*10**10,), (5*10**10,)], B])), ('a leaf below 0', q([[A[0], (-30_000_000,), A[2]], B])), ('limit in units, not billionths', q([[(2, 1, 1, 2), *A[1:]], B])), ('feature 5 for 2', q([[(5, *A[0][1:]), *A[1:]], B])), ('a leaf that no pixel reaches', q([D, B])),
     ('all stored numbers 0, the fill of Landsat', q([A, B], pixels=[[2, 2] + [0]*8])), ('weather -9999, a fill', q([[(25, 280*G, 1, 2), (20_000_000,), (40_000_000,)]], images=[(0, [[-9999*G]*4]*17)]))]
with tempfile.TemporaryDirectory() as d:
    a, b = pathlib.Path(d)/'i', pathlib.Path(d)/'o'; a.write_text(''.join(' '.join(map(str, own.words(x))) + '\n' for _, x in L)); subprocess.run([sys.argv[1], a, b], check=True, capture_output=True)
    for (n, x), g in zip(L, b.read_text().split('\n')): print(f'{n:55} {g:16}', 'as mine' if g == ' '.join('M' if v is None else str(v) for v in own.answer(x)) else 'MINE DIFFERS')

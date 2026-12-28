"""python3 -I inputs.py: for each accepted change an input with the right (unchanged program) and the wrong result."""
import pathlib, subprocess, tempfile
H = pathlib.Path(__file__).resolve().parent; GOOD = H / 'native/build/zones_proof/build/zones'
def run(prog, text, files=None, names=None, old=None, limit=15):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); (t / 'in').write_bytes(text.encode()); n = []
        for i, f in enumerate(files or []): n.append(t / (names[i] if names else f'f{i}')); n[-1].write_bytes(bytes(f))
        if old is not None: (t / 'numbers').write_bytes(old)
        try: r = subprocess.run([prog, t / 'in', *([t / 'numbers', *n] if files is not None else [])], capture_output=True, timeout=limit)
        except subprocess.TimeoutExpired: return f'no end in {limit} s'
        k = (t / 'numbers').read_bytes() if (t / 'numbers').exists() else None
        return (r.stdout.decode()[:170], r.returncode, None if k is None else k[:12])
def head(r, c, areas, years='all', gap='ignore', join=8, least=1, how='none', x0='78', dx='0.0001'): return '\n'.join(map(str, ['bodies', r, c, x0, '13.5', dx, '0.0001', years, gap, join, least, how, *areas, '']))
q = ['4', '78', '13', '78.002', '13', '78.002', '13.001', '78', '13.001']
def outline(stored='-', ring=q, how='none', pre='stored'): return '\n'.join(['outlines', '1', 'body', pre, how, stored, '1', '1', *ring, ''])
def ring(n):
    p = [(f'78.{i:06}', '13') for i in range(n)] + [(f'78.{n:06}', '13.001')]; return [str(len(p)), *(v for c in p for v in c)]
def window(*l): return '\n'.join(map(str, ['window', *l, '']))
C = {
 'A1': (head(1, 1, [1]), [[1]] + [[6]] * 9 + [[2]]), 'A2': (outline(ring=ring(6000)),), 'A3': (head(1, 1, [1], least=0), [[1], [2]], None, b'old!'),
 'A4': (head(1, 2, [1], 'but_last'), [[1, 1], [2, 6], [6, 2]], ['inside', 'map_9', 'map_10']), 'A5': None, 'A6': (head(1, 2, [1], 'but_last'), [[1, 1], [2, 6], [6, 2]]),
 'A7': (head(1001, 1000, [1] * 1001), [[1] * 1001000, [6] * 1001000]), 'A8': (head(601, 500, [1] * 601), [[1] * 300500, [6] * 300500]), 'A9': (outline(ring=ring(9000)),),
 'B1': (window(2024, 2, 29, 'none', 2025, 6, 30, 'none', 'accept'),), 'B2': (head(1, 2, [1]), [[1, 128], [130, 2]]),
 'B3': (outline(ring=['3', '78', '13.001', '78.001', '13.001', '78', '13']),), 'B4': (outline('=0.5 '),), 'B5': (outline('=\t0.5'),),
 'B6': (head(1, 1, ['1200000.9'], least='2.5'), [[1], [2]]), 'B7': ('\n'.join(['circle', '78000000000', '13000000000', '100000000', 'none', '1', '78', '13', '79', '13', '']),),
 'B8': (window(2017, 7, 'none', 'none', 2018, 6, 30, 'none', 'whole'),), 'B9': (head(1, 1, [1], x0='78e-401'), [[1], [2]]), 'B10': (window(2017, 7, 1, 'none', 2018, 6, 30, 'none', 'whole'),), 'B11': (outline(how='secnd'),)}
for k, a in C.items():
    if a: print(k, '\n  right', run(GOOD, *a), '\n  wrong', run(H / 'work' / k / 'b/zones', *a))

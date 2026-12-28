"""inputs.py: runs the changed programs and the unchanged one on the inputs of changes.csv and of the attacks."""
import struct, subprocess, pathlib, sys, tempfile
O = pathlib.Path(__file__).parent; M = -10**18
def run(prog, numbers):
    with tempfile.TemporaryDirectory() as d:
        a, b = pathlib.Path(d)/'a', pathlib.Path(d)/'b'; a.write_bytes(struct.pack(f'<{len(numbers)}q', *numbers)); r = subprocess.run([prog, a, b], capture_output=True)
        o = b.read_bytes() if b.exists() else b''
        if r.returncode: return f'exit {r.returncode} {r.stderr[:80]}'
        if numbers[0] == 7 and o[:2] == b'0\n': return [struct.unpack('<BBI', o[2+6*i:8+6*i]) for i in range((len(o)-2)//6)]
        return o.decode().split('\n')[:-1]
def aspect(h, w, east, south, heights): return [7, h, w, h, h, h, w] + [east]*h + [south]*h + heights
good = O/'base/native/build/sites/sites'
def where(n):
    for p in (O/'full'/n/'native/build/sites/sites', O/'try'/n/'work/sites', *(O/'try'/n).rglob('sites'), *(O/'attacks'/n).rglob('sites')):
        if p.is_file(): return p
V = [50_000_000 if k == 5+0+94 else 1_000_000 for k in range(5+0, 5+997)]
CASES = {
 'Lean_reads_no_statement': ('3 by 3 pixels of 30 m, 1012.34 m in the west, 1000 m in the east, middle pixel', aspect(3, 3, 30_000, 30_000, [101_234, 100_617, 100_000]*3), 4),
 'an_at_in_pixel_spec': ('question 4, 998 values', [4, 997, 0, 0, 0, 0] + [50_000_000 if k == 100 else 1_000_000 for k in range(6, 1003)], None),
 'b7': ('3 by 3 pixels of 30 m near the sea, middle at -99.99 m', aspect(3, 3, 30_000, 30_000, [-9_000, -9_999, -10_500]*3), 4),
 'b21': ('question 1, values -9999 and 1, median', [1, 1, 50_000_000, 2, -9_999_000_000, 1_000_000, 1, 1], None),
 'code1': ('317 by 317 pixels on one slope to the east, pixel 100,001', aspect(317, 317, 30_000, 30_000, [100_000 - 10*c for r in range(317) for c in range(317)]), 100_000),
 'code4': ('question 1, one value -0.000001', None, None)}
if __name__ == '__main__':
    for n in sys.argv[1:] or CASES:
        said, numbers, pixel = CASES[n]
        if numbers is None: continue
        for what, p in ((n, where(n)), ('unchanged', good)):
            r = run(p, numbers); print(n, '|', said, '|', what, '|', r[pixel] if pixel is not None and isinstance(r, list) else str(r)[:300])

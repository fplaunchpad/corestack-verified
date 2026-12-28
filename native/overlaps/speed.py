"""Times the built program on made-up shapes and compares it with Shapely. usage: speed.py [ACROSS DOWN]

The layer is a net of polygons with crooked borders that neighbours share, and the 114 watersheds are cells of a coarser net
that lies askew over it. Shapely works in degrees and in 64-bit numbers, so the program is run with `degrees`. A test."""
import random, subprocess, sys, tempfile, time
from pathlib import Path
from shapely.geometry import Polygon
U = 1_000_000; Q = 100 * U
program = Path(__file__).resolve().parent.parent/'build/overlaps_proof/run'

def net(across, down, west, south, width, height, bends, seed, lean=0.0):
    """Cells of a net as rings of whole numbers of 1/Q degree."""
    rnd = random.Random(seed); dx, dy = width/across, height/down
    knot = {(i, j): (west + i*dx + lean*j*dy + rnd.uniform(-.2, .2)*dx, south + j*dy - lean*i*dx + rnd.uniform(-.2, .2)*dy) for i in range(across+1) for j in range(down+1)}
    whole = lambda p: (round(p[0]*Q), round(p[1]*Q)); sides = {}
    def side(a, b):
        if (b, a) in sides: return sides[b, a][::-1]
        if (a, b) not in sides:
            (x, y), (z, w) = knot[a], knot[b]
            sides[a, b] = [whole((x, y))] + [whole((x+(z-x)*t/bends + rnd.uniform(-.008, .008)*dx, y+(w-y)*t/bends + rnd.uniform(-.008, .008)*dy)) for t in range(1, bends)] + [whole((z, w))]
        return sides[a, b]
    out = []
    for i in range(across):
        for j in range(down):
            c = [(i, j), (i+1, j), (i+1, j+1), (i, j+1)]
            out.append([p for k in range(4) for p in side(c[k], c[(k+1) % 4])[:-1]])
    return out

def main():
    across, down = map(int, sys.argv[1:3]) if len(sys.argv) > 2 else (40, 25)
    layer = net(across, down, 78.0, 13.2, .5, .5, 30, 1); sheds = net(19, 6, 78.05, 13.3, .38, .33, 40, 2, .12)
    ring = lambda r: 'ring ' + ' '.join(f'{x} {y}' for x, y in r)
    text = lambda s: f'shares {s} {U}\n' + '\n'.join(f'polygon {k} part {ring(r)}' for k, r in enumerate(layer, 1)) + '\n' + '\n'.join(f'shape part {ring(r)}' for r in sheds)
    print(f'{len(sheds)} shapes of {len(sheds[0])} corners, {len(layer)} polygons of {len(layer[0])}')
    with tempfile.TemporaryDirectory() as t:
        for s in ('steps', 'degrees'):
            f = Path(t)/s; f.write_text(text(s)); start = time.time()
            r = subprocess.run([program, f], capture_output=True, text=True); assert r.returncode == 0, r.stderr
            print(f'{s}: {time.time()-start:.1f} s, {f.stat().st_size/1e6:.1f} MB of text')
    got = {}
    for l in r.stdout.splitlines():
        w = l.split()
        if w[1] == 'key': got[int(w[0]), int(w[2])] = int(w[4])
    poly = lambda r: Polygon([(x/Q, y/Q) for x, y in r]); P = [poly(r) for r in layer]; worst = missing = 0
    for i, w in enumerate(map(poly, sheds), 1):
        for k, p in enumerate(P, 1):
            a = w.intersection(p).area/w.area*1e6 if w.intersects(p) else 0
            if (i, k) in got: worst = max(worst, abs(got[i, k] - a))
            elif a > 1e-3: missing += 1
    print(f'{len(got)} pairs meet; largest difference {worst:.3f} millionths; {missing} that Shapely finds are missing')
    assert worst < .51 and not missing

if __name__ == '__main__': main()

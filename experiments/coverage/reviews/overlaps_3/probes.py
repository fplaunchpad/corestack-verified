"""An input for each accepted change: what the unchanged program and the changed one give. usage: probes.py"""
import pathlib, subprocess, sys
h = pathlib.Path(__file__).resolve().parent
sq = lambda a, b, y0=0, y1=1000000: f'part ring {a} {y0} {b} {y0} {b} {y1} {a} {y1} '
W = 'shape ' + sq(0, 1000000); tall = lambda k: f'part ring 0 45000000 1000000 45000000 1000000 46000000 0 46000000 '
two = 'shape ' + sq(0, 1000000, 4500000000, 4600000000)
P = {
 'C1': b'shares\x85steps 1000000 ' + W.encode(),
 'C2': ('shares steps 1000000 ' + W + ' '*2_000_000 + W).encode(),
 'C4': 'shares degrees 1000000 polygon 1 ' + sq(0, 1) + 'shape ' + sq(0, 2000000),
 'D4': 'yield 0 1 steps 1000000 polygon 10000 ' + sq(0, 1000000, 4500000000, 4550000000) + two,
 'D5': 'rocks 14 by-polygon steps 1000000 polygon 0 ' + sq(0, 700000) + 'polygon 14 ' + sq(700000, 900000) + W,
 'D6': 'stage 0 1 steps 1000000 polygon 3 ' + sq(0, 300000) + 'polygon 0 ' + sq(300000, 1000000) + W,
 'D8': 'mean 0 1 steps 1000000 ' + two + 'map 0 4600000000 1000000 50000000 2 1 1 row 0 row 1',
 'D10': 'shares degrees 1000000 shape ' + sq(0, 1000000, 7000000000, 7001000000),
 'D11': 'shares steps 1000000 polygon 0 ' + sq(0, 1000000, 9000000000, 9000000001) + W,
 'D12': 'shares steps 1125899906842624 shape part ring 0 0 1125899906842624 0 1125899906842624 1125899906842624 0 1125899906842624',
 'D14': 'shares steps 1000000 ' + ''.join(f'polygon {k} ' + sq(0, 1000000) for k in (1, 2, 3)) + W,
 'D15': 'shares steps 1000000 polygon 1 part ring 0 0 1 0 1 1 0 1 shape part ring 0 0 1 0 1 1 0 1 shape part ring 0 0 5 0 5 5 0 5',
 'D17': 'intensity 0 1 gap-known steps 1000000 ' + W + 'map 0 1000000 500000 1000000 1 2 1 row 8 6',
 'D18': 'rocks 14 by-rock steps 1000000 polygon 2 ' + sq(0, 700000) + W,
 'D19': 'intensity 0 1 gap-known steps 1000000 ' + W + 'map 0 1000000 500000 1000000 1 2 1 row 8 6 map 400000 1000000 500000 1000000 1 2 1 row 8 6',
}
for k, t in P.items():
    f = h / 'probe.txt'; f.write_bytes(t if isinstance(t, bytes) else t.encode())
    r = [subprocess.run([d / 'native/build/overlaps_proof/run', f], capture_output=True, text=True).stdout.strip().replace('\n', ' / ') if (d / 'native/build/overlaps_proof/run').exists() else 'not built' for d in (h / 'copy', h / 'work' / k)]
    print(k, 'right:', r[0], '\n   wrong:', r[1], '' if r[0] != r[1] else '   SAME')

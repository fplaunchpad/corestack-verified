"""The bounds of the program for all 22,572 windows of Chintamani, against those in use. usage: real.py [weekly] [clear]
Needs the output of native/indices/real.py with the same name, and Python with scipy. Asks no server."""
import sys, time, subprocess, numpy as np
from windows import windows, OUT
LOW, HIGH = 66807201, 66807202                           # N(-1.5) in billionths lies between, lean/Spi.lean of native/indices

def run(mode, lines, program=OUT / 'run'):
    return subprocess.run([str(program), mode], input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True).stdout.splitlines()
def line(past, x): return ' '.join(map(str, [x, len(past), *past]))
def verdict(past, x, low, high):
    """As in native/indices, in exact numbers: missing, low, not low, open."""
    wet = [v for v in past if v > 0]; n = len(past); w = len(wet); dry = n - w
    if w < 3 or min(wet) == max(wet): return -10**6
    if 10**9 * dry + w * (high if x > 0 else 0) < LOW * n: return -1501
    return -1500 if 10**9 * dry + w * (low if x > 0 else 0) >= HIGH * n else -2 * 10**6

if __name__ == '__main__':
    for name in [a for a in sys.argv[1:] if a in ('weekly', 'clear')] or ['real']:
        W, use = windows(name); t = time.time(); got = np.array([list(map(int, l.split())) for l in run('bounds', [line(*w) for w in W])]); t = time.time() - t
        assert len(got) == len(W) == 22572
        low, high = got.T; g = use['G'] * 1e9; told = high - low < 10**9
        ours = np.array([verdict(p, x, a, b) for (p, x), a, b in zip(W, low, high)])
        assert told.all() or all(W[i][1] == 0 for i in np.flatnonzero(~told)), 'a window with rain has no bounds'
        assert (ours == use['spi']).all(), 'another verdict than the one in use'
        assert not (ours == -2 * 10**6).any(), 'not decided'
        assert (low[told] - 1e-3 <= g[told]).all() and (g[told] <= high[told] + 1e-3).all(), 'the bounds do not hold the number of scipy'
        assert (use['low'][told] <= low[told]).all() and (high[told] <= use['high'][told]).all(), 'wider than the bounds in use'
        near = min(abs(sum(v <= 0 for v in p) + sum(v > 0 for v in p) * k / 1e9 - .0668072 * len(p)) / len(p) for (p, x), k in zip(W, low))
        print(f'{name}: {len(W)} windows in {t:.1f} s. {told.sum()} have bounds, the widest {(high - low)[told].max()} billionths. Low {(ours == -1501).sum()}, '
              f'not low {(ours == -1500).sum()}, missing {(ours == -10**6).sum()}, open 0. Nearest to the limit: {near:.2e}')

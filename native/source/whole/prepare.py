"""Writes the parts of the soil and slope maps that reference/inputs/land.py keeps in native/build/inputs/raw
as two tables with their place on their grids, and the bins of slope. Asks no server. Not proved.
Usage: prepare.py OUT. Writes OUT/sources.json, OUT/soil.bin and OUT/slope.bin."""
import json, math, pathlib, sys
import numpy as np
root = pathlib.Path(__file__).resolve().parents[3]; raw = root/'native/build/inputs/raw'
# West, north, width and height of a pixel in degrees. The soil map has binary numbers. SRTM begins half an
# arc second west of 180 degrees west and north of 60 degrees north, and its pixels are one arc second wide.
SOIL = [-180.002170844, 90.002208316, 0.002245788210303053, 0.002245788210300429]
SLOPE = ['-1296001/7200', '432001/7200', '1/3600', '1/3600']
BINS, FALL = 50, 13.86
def table(name, frame, out):
    parts = {tuple(map(int, p.stem.split('-')[1:])): np.array(next(iter(json.loads(p.read_text()).values())),
        np.int32) for p in raw.glob(name+'-*-*.json')}
    r0, c0 = (min(k[i] for k in parts) for i in (0, 1)); r1, c1 = (max(k[i]+a.shape[i] for k, a in parts.items()) for i in (0, 1))
    all_ = np.full((r1-r0, c1-c0), -9, np.int32)
    for (r, c), a in parts.items(): all_[r-r0:r-r0+a.shape[0], c-c0:c-c0+a.shape[1]] = a
    assert (all_ != -9).all(), 'the parts leave a hole'
    (out/f'{name}.bin').write_bytes(np.where(all_ < 0, -1, all_).astype('<i4').tobytes())
    return dict(frame=frame, row=r0, col=c0, across=c1-c0, down=r1-r0, file=f'{name}.bin')
def bins():
    """Bin k begins at the first hundredth of a degree with 1 - exp(-13.86 tan slope) of k / 50 or more, and
    has the gradient at which it is (k + 1/2) / 50, in millionths."""
    place = [(1-math.exp(-FALL*math.tan(math.radians(d/100))))*BINS for d in range(9000)]
    assert min(abs(p-round(p)) for p in place[1:2500]) > 1e-9, 'a slope too near to the line between two bins'
    return dict(starts=[next(d for d in range(9000) if place[d] >= k) for k in range(BINS)],
                middles=[round(-math.log(1-(k+.5)/BINS)/FALL*1e6) for k in range(BINS)])
if __name__ == '__main__':
    out = pathlib.Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    (out/'sources.json').write_text(json.dumps(dict(soil=table('soil', SOIL, out), slope=table('slope', SLOPE, out), **bins())))

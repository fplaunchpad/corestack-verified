"""The windows of the drought indices: for each of the 22,572 of Chintamani, the rain of the past years and of the window.

They come from build/indices/<name>.bin, the file that the program of native/indices reads, and the dates from
native/indices/second.py. The numbers in use, their bounds and the index come along, for the comparison."""
import importlib.util, pathlib, numpy as np
native = pathlib.Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('indices_second', native / 'indices/second.py')      # that folder has a real.py too
second = importlib.util.module_from_spec(spec); spec.loader.exec_module(second)
OUT = native / 'build/gamma'

def windows(name='real'):
    """Lists of (past, x), and arrays with a value for each: G in use, its bounds, the index and `free`: decided without G."""
    d = np.fromfile(native / f'build/indices/{name}.bin', '<i4'); at = 0
    def int_():
        nonlocal at; at += 1; return int(d[at - 1])
    def ints():
        nonlocal at; n = int_(); at += n; return d[at - n:at]
    images = lambda: [ints() for _ in range(int_())]
    assert int_() == 1; int_(); int_()
    for _ in range(3): images()
    int_(); int_()
    for _ in range(2): images()
    first = int_(); int_(); rain = np.array(images(), np.int64); out, low, high = [], [], []
    while at < len(d):
        assert int_() == 2; int_(); year = int_(); ints(); cells = ints(); low.append(ints()); high.append(ints()); at += 3 + 4
        total = lambda y, w: int(rain[366 * (y - first) + second.day(y, w) - 1:366 * (y - first) + second.day(y, w + 4) - 1][:, cells].sum())
        for w in range(19, 41): out.append(([total(y, w) for y in range(first, year)], total(year, w)))
    r = np.load(native / f'build/indices/{name}.npz')
    return out, dict(G=r['G'].ravel(), free=r['free'].ravel(), spi=r['spi'].ravel(), low=np.concatenate(low), high=np.concatenate(high))

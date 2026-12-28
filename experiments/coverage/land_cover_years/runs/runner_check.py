"""The project's reader, writer and yearly driver on small rasters, against rule.history. Files go to a temporary folder."""
import pathlib, tempfile, numpy as np, rasterio, project as P, rule as R
from rasterio.transform import from_origin
T = P.runner(); rng = np.random.default_rng(2)
def write(d, year, bands, dtype, nodata):
    b = np.array(bands, dtype)[:, None, :]
    with rasterio.open(pathlib.Path(d) / f'x_{year}_{year+1}.tif', 'w', driver='GTiff', dtype=dtype, nodata=nodata, count=2, width=b.shape[2], height=1,
                       crs='EPSG:4326', transform=from_origin(77, 13, 1e-4, 1e-4)) as f: f.write(b)
def read(d, year):
    with rasterio.open(pathlib.Path(d) / f'x_{year}_{year+1}.tif') as f: return f.read(1)[0]
def go(y, c, dtype='uint8', nodata=0, more=True):
    with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
        for i in range(len(y)): write(a, 2017 + i, (y[i], c[i]), dtype, nodata)
        T.run_six_year(a, b, workers=1); 
        if more: T.run_incremental(a, b, all_years=True, workers=1)
        return np.stack([read(b, 2017 + i) for i in range(len(y))]), T.year_states(b)
y = rng.choice(R.CLASSES, (9, 60000)); y[:, ::2] = np.where(rng.random((9, 30000)) < .5, y[0, ::2], y[1, ::2]); c = rng.choice((0, 8, 9, 10, 11), y.shape)
out, st = go(y, c); w = [R.history(a, b)[0] for a, b in zip(y.T.tolist(), c.T.tolist())]
print('nine years of', y.shape[1], 'pixels: different', int((out.T != np.array(w)).any(1).sum()), 'states', st)
f = y[:6].astype(float); f[f == 0] = np.nan
o, _ = go(f, c[:6], 'float32', float('nan'), False); w6 = np.array([R.six(a, b) for a, b in zip(y[:6].T.tolist(), c[:6].T.tolist())]).T
gone = (y[:6] == 0).all(0); print('float maps: different', int((np.nan_to_num(o) != w6).any(0).sum()), '; no data in every year', int(gone.sum()), 'written as NaN', int(np.isnan(o[:, gone]).all()), '; no data in some year written as 0 and not NaN', int(((o == 0) & (y[:6] == 0)).sum()))
odd = np.array([[5, 14, 255, 264, 8.4, 8.5, 9.5, 3.26]] * 6)
o, _ = go(odd, np.full(odd.shape, 9), 'float32', float('nan'), False); print('float labels', odd[0].tolist(), '->', o[0].tolist())
odd = np.array([[5, 14, 255, 0]] * 6); o, _ = go(odd, np.full(odd.shape, 9), 'uint8', 255, False); print('whole labels, no data 255', odd[0].tolist(), '->', o[0].tolist())

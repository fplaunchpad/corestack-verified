"""Makes one row for each surveyed field: native/build/rabi_pilot/fields.npz and pixels.npz.

A pixel is named by its zone and the whole numbers x // 10 and y // 10 of its centre, so that all sources are read at one place.
Run with a Python that has rasterio."""
import glob, pathlib, numpy as np, rasterio
D = pathlib.Path(__file__).resolve().parents[2] / 'native/build/rabi_pilot'
rows = {}
for f in sorted(glob.glob(str(D / 'labels/*.tif'))):
    if 'field_ids' in f: continue
    with rasterio.open(f) as s: crop, T, zone = s.read(1), s.transform, s.crs.to_epsg() - 32600
    with rasterio.open(f.replace('.tif', '_field_ids.tif')) as s:
        ids = s.read(1); assert s.transform == T and s.crs.to_epsg() - 32600 == zone
    assert T.a == 10 and T.e == -10 and ((ids > 0) == (crop > 0)).all()
    for r, c in zip(*np.nonzero(ids)):
        rows[zone, int((T.c + 10 * c + 5) // 10), int((T.f - 10 * r - 5) // 10)] = (int(ids[r, c]), int(crop[r, c]))
k = np.array(list(rows)); v = np.array(list(rows.values())); o = np.lexsort((k[:, 2], k[:, 1], v[:, 0])); k, v = k[o], v[o]
field, first, count = np.unique(v[:, 0], return_index=True, return_counts=True)
assert all(len(set(v[i:i + n, 1])) == 1 and len(set(k[i:i + n, 0])) == 1 for i, n in zip(first, count))
np.savez(D / 'pixels.npz', field=v[:, 0], zone=k[:, 0], x=k[:, 1], y=k[:, 2])
np.savez(D / 'fields.npz', field=field, crop=v[first, 1], zone=k[first, 0], pixels=count, x=np.add.reduceat(k[:, 1], first) / count, y=np.add.reduceat(k[:, 2], first) / count)
print(len(field), 'fields,', len(v), 'pixels; crops', dict(zip(*[a.tolist() for a in np.unique(v[first, 1], return_counts=True)])))

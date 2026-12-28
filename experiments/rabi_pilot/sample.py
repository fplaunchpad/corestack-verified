"""Chooses the fields of the pilot: the 128 x 128 pixel squares with most surveyed fields in each region. The crop is not looked at.
Writes sample.npz: field, region, and the pixels of each field that lie in the same 32 x 32 square as its centre, which is one chunk of v1.1."""
import pathlib, numpy as np
D = pathlib.Path(__file__).resolve().parents[2] / 'native/build/rabi_pilot'
f, p = np.load(D / 'fields.npz'), np.load(D / 'pixels.npz')
NAME = ['Odisha', 'Bihar', 'Rajasthan', 'Uttar Pradesh']; SQUARES = {'Odisha': 14, 'Bihar': 14, 'Rajasthan': 6, 'Uttar Pradesh': 36}
# the four regions are far apart, so the northing and the zone tell them apart (y is in units of 10 m)
region = np.where(f['zone'] == 45, 1, np.where(f['zone'] == 43, 2, np.where(f['y'] < 250000, 0, 3)))
def square(z, x, y, n=128): return z.astype(int) * 10**12 + (np.floor(x).astype(int) - 16384) // n * 10**6 + (933887 - np.floor(y).astype(int)) // n
s = square(f['zone'], f['x'], f['y']); keep = np.zeros(len(s), bool)
for k, name in enumerate(NAME):
    u, n = np.unique(s[region == k], return_counts=True); best = u[np.lexsort((u, -n))][:SQUARES[name]]; keep |= np.isin(s, best)
    print(f'{name}: {(region == k).sum()} fields, {f["crop"][region == k].tolist().count(4)} fallow; in the pilot {np.isin(s, best).sum()} fields, {(f["crop"][np.isin(s, best)] == 4).sum()} fallow')
at = dict(zip(f['field'].tolist(), square(f['zone'], f['x'], f['y'], 32).tolist())); chosen = set(f['field'][keep].tolist())
m = np.array([i in chosen and at[i] == q for i, q in zip(p['field'].tolist(), square(p['zone'], p['x'], p['y'], 32).tolist())])
# one chunk of v1.1 is 32 x 32 pixels: the chunks with most fields are read, so that a run stays near 20 MB
CHUNKS = {'Odisha': 15, 'Bihar': 20, 'Rajasthan': 15, 'Uttar Pradesh': 35}
small = square(p['zone'], p['x'], p['y'], 32)[m]; one, i = np.unique(p['field'][m], return_index=True); where = dict(zip(f['field'].tolist(), region.tolist())); r = np.array([where[k] for k in one.tolist()]); read = np.zeros(len(small), bool)
for k, name in enumerate(NAME):
    u, n = np.unique(small[i][r == k], return_counts=True); read |= np.isin(small, u[np.lexsort((u, -n))][:CHUNKS[name]])
print(len(np.unique(p['field'][m][read])), 'fields in the chunks that are read from v1.1')
np.savez(D / 'sample.npz', p_read=read, field=f['field'][keep], crop=f['crop'][keep], region=region[keep], square=s[keep], names=NAME, **{'p_' + k: p[k][m] for k in p.files})
np.savez(D / 'regions.npz', field=f['field'], region=region)
print(keep.sum(), 'fields,', m.sum(), 'pixels in', len(np.unique(s[keep])), 'squares')

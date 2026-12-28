"""Reads the embeddings of the pilot's pixels. usage: fetch_tessera.py VERSION ARRAY YEAR [LIMIT_MB]   e.g. v2-2B-L embeddings_d16 2022
Writes tessera_VERSION_ARRAY_YEAR.npz with the numbers of each pixel (int8 times its scale, NaN where there are none)."""
import pathlib, sys, time, numpy as np, store
from concurrent.futures import ThreadPoolExecutor
D = pathlib.Path(__file__).resolve().parents[2] / 'native/build/rabi_pilot'
version, name, year = sys.argv[1], sys.argv[2], int(sys.argv[3]); limit = float(sys.argv[4]) if len(sys.argv) > 4 else 40
s = np.load(D / 'sample.npz'); z, x, y = s['p_zone'], s['p_x'], s['p_y']; wanted = s['p_read'] if version.startswith('v1') else np.ones(len(z), bool); start = time.time(); out = None; scale = np.full(len(z), np.nan, 'f4')
for zone in np.unique(z):
    m = np.flatnonzero((z == zone) & wanted); e, q = store.Store(version, zone, name), store.Store(version, zone, 'scales')
    T = store.json.loads(store.get(f'{version}/utm{zone:02}/zarr.json'))['attributes']['spatial:transform']; assert T[0] == 10 and T[4] == -10
    col, row = x[m] - int(T[2] // 10), int(T[5] // 10) - 1 - y[m]; assert T[2] % 10 == 0 == T[5] % 10
    t = store.Store(version, zone, 'time').chunk(0).tolist().index(year)
    if out is None: out = np.full((len(z), e.shape[1]), np.nan, 'f4')
    for a, target in ((q, 'scale'), (e, 'values')):
        h, w = a.inner[-2:]; places = {}
        for i, r, c in zip(m, row, col): places.setdefault((r // h, c // w), []).append((i, r % h, c % w))
        def work(item):
            (r, c), l = item; i, rr, cc = np.array(l).T
            if store.fetched[0] > limit * 1e6: raise SystemExit(f'more than {limit} MB')
            b = a.chunk(t, *([0] if a is e else []), r, c)
            if b is None: return
            if a is q: scale[i] = b[0, rr, cc]
            else: out[i] = b[0, :, rr, cc]
        with ThreadPoolExecutor(6) as pool: list(pool.map(work, places.items()))
        print(f'zone {zone} {target}: {len(places)} chunks, {store.fetched[0] / 1e6:.1f} MB so far', flush=True)
good = np.isfinite(scale) & (scale > 0); out[~good] = np.nan; out *= np.where(good, scale, np.nan)[:, None]
np.savez(D / f'tessera_{version}_{name}_{year}.npz', values=out)
print(f'{version} {name} {year}: {good[wanted].mean():.1%} of {wanted.sum()} pixels have numbers, {store.fetched[0] / 1e6:.1f} MB, {time.time() - start:.0f} s')

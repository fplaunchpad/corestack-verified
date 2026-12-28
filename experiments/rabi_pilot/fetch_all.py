"""Reads TESSERA v1.1 around every surveyed field. usage: fetch_all.py YEAR... [LIMIT_MB=1300]
Keeps every 32 x 32 pixel piece that has a pixel of a field, as stored: tessera_all/YEAR_ZONE_NUMBER.npz has col, row (the place of the piece),
embeddings (int8, 128 x 32 x 32) and scales (float32; the numbers are embeddings times scales). found is False for a piece that the store does not have.
100 pieces a file, written under another name first. A second run reads only the files that are not there."""
import hashlib, pathlib, sys, time, numpy as np, store
from concurrent.futures import ThreadPoolExecutor
D = pathlib.Path(__file__).resolve().parents[2] / 'native/build/rabi_pilot'; OUT = D / 'tessera_all'; OUT.mkdir(exist_ok=True)
years = [int(a) for a in sys.argv[1:] if 'LIMIT' not in a]; limit = next((float(a.split('=')[1]) for a in sys.argv if 'LIMIT' in a), 1300)
VERSION = 'v1.1-dclimate'; p = np.load(D / 'pixels.npz'); zone = p['zone'].astype(int); start = time.time()
col, row = (np.floor(p['x']).astype(int) - 16384) // 32, (933887 - np.floor(p['y']).astype(int)) // 32
for z in np.unique(zone):
    T = store.json.loads(store.get(f'{VERSION}/utm{z:02}/zarr.json'))['attributes']['spatial:transform']; assert (T[0], T[2], T[4], T[5]) == (10, 163840, -10, 9338880), T
    e, q = (store.Store(VERSION, z, n) for n in ('embeddings', 'scales')); index = store.Store(VERSION, z, 'time').chunk(0).tolist()
    # pieces of one shard stand together, so that few indexes are read again after an interruption
    pieces = sorted(set(zip(col[zone == z].tolist(), row[zone == z].tolist())), key=lambda a: (a[1] // 128, a[0] // 128, a[1], a[0]))
    for year in years:
        t = index.index(year)
        for k in range(0, len(pieces), 100):
            name = OUT / f'{year}_{z}_{k // 100:03}.npz'; part = pieces[k:k + 100]
            if name.exists(): continue
            def work(a):
                if store.fetched[0] > limit * 1e6: raise SystemExit(f'more than {limit} MB')
                c, r = a; b, s = e.chunk(t, 0, r, c), q.chunk(t, r, c)
                return None if b is None or s is None else (b[0], s[0])
            with ThreadPoolExecutor(8) as pool: got = list(pool.map(work, part))
            none = (np.zeros((128, 32, 32), 'i1'), np.full((32, 32), np.nan, 'f4'))
            new = name.with_suffix('.part')
            with open(new, 'wb') as f: np.savez(f, col=[c for c, _ in part], row=[r for _, r in part], found=[g is not None for g in got],
                embeddings=np.stack([(g or none)[0] for g in got]), scales=np.stack([(g or none)[1] for g in got]))
            new.rename(name)
        print(f'zone {z} {year}: {len(pieces)} pieces, {store.fetched[0] / 1e6:.0f} MB, {time.time() - start:.0f} s', flush=True)
with open(OUT / 'SHA256', 'w') as f:
    for n in sorted(OUT.glob('*.npz')): f.write(f'{hashlib.sha256(n.read_bytes()).hexdigest()}  {n.name}\n')

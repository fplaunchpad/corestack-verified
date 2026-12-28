"""Reads single chunks of the public TESSERA stores (Zarr 3 with shards) by range requests. Needs Python 3.14 for zstd, and numpy.

Only what the stores use is here: blosc with zstd and shuffles, plain zstd, and an index at the end of a shard. No checksum is tested."""
import json, struct, threading, numpy as np, requests
from compression import zstd
BASE = 'https://data.source.coop/tessera/tessera/zarr/'
session = requests.Session(); lock = threading.Lock(); fetched = [0]

def get(path, first=None, size=None):
    h = {} if size is None else {'Range': f'bytes={first}-{first + size - 1}' if first is not None else f'bytes=-{size}'}
    for attempt in range(4):
        r = session.get(BASE + path, headers=h, timeout=60)
        if r.status_code in (404, 403): return None
        if r.status_code in (200, 206): break
    r.raise_for_status()
    if size is not None and (r.status_code != 206 or len(r.content) != size): raise ValueError(f'{path}: {r.status_code}, {len(r.content)} bytes for {size}')
    with lock: fetched[0] += len(r.content)
    return r.content

def unblosc(b):
    flags, size, total, block = b[2], b[3], *struct.unpack('<II', b[4:12]); out = bytearray()
    if flags & 2: return b[16:16 + total]
    n = -(-total // block); starts = struct.unpack(f'<{n}I', b[16:16 + 4 * n])
    assert flags >> 5 == 4, 'only zstd'
    for i, s in enumerate(starts):
        want = min(block, total - i * block); part = b''
        split = 1 if flags & 16 or want != block else size
        for _ in range(split):
            k, = struct.unpack('<i', b[s:s + 4]); piece = b[s + 4:s + 4 + k]; s += 4 + k
            part += piece if k == want // split else zstd.decompress(piece)
        assert len(part) == want
        a = np.frombuffer(part, np.uint8)
        if flags & 1 and size > 1:
            whole = want // size * size; a = np.concatenate([a[:whole].reshape(size, -1).T.ravel(), a[whole:]])
        elif flags & 4:
            whole = want // size // 8 * 8 * size; bits = np.unpackbits(a[:whole], bitorder='little').reshape(size * 8, -1)
            a = np.concatenate([np.packbits(bits.T.reshape(-1, size * 8), axis=1, bitorder='little').ravel(), a[whole:]])
        out += a.tobytes()
    return bytes(out)

class Store:
    """One array of one zone, such as Store('v1.1', 44, 'embeddings')."""
    def __init__(self, version, zone, name):
        self.path = f'{version}/utm{zone:02}/{name}'; m = json.loads(get(self.path + '/zarr.json')); self.meta = m
        self.shape = m['shape']; self.outer = m['chunk_grid']['configuration']['chunk_shape']; self.kind = np.dtype(m['data_type']).newbyteorder('<')
        c = m['codecs'][0]; self.shards = c['name'] == 'sharding_indexed'; self.inner = c['configuration']['chunk_shape'] if self.shards else self.outer
        self.blosc = 'blosc' in [x['name'] for x in (c['configuration']['codecs'] if self.shards else m['codecs'])]; self.index = {}
    def decode(self, b): return np.frombuffer(unblosc(b) if self.blosc else zstd.decompress(b), self.kind).reshape(self.inner)
    def chunk(self, *at):
        """The inner chunk with this number in every dimension, or None when it is not in the store."""
        per = [o // i for o, i in zip(self.outer, self.inner)]; shard = tuple(a // p for a, p in zip(at, per)); key = self.path + '/c/' + '/'.join(map(str, shard))
        if not self.shards: b = get(key); return None if b is None else self.decode(b)
        with lock: known = shard in self.index
        if not known:
            n = int(np.prod(per)); b = get(key, None, 16 * n + 4); self.index[shard] = None if b is None else np.frombuffer(b[:-4], '<u8').reshape(*per, 2)
        i = self.index[shard]
        if i is None: return None
        first, size = map(int, i[tuple(a % p for a, p in zip(at, per))])
        return None if first == 2**64 - 1 else self.decode(get(key, first, size))

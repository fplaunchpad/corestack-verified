"""Downloads the label chips of AgriFieldNet India (CC-BY-4.0, doi 10.34911/rdnt.wu92p1), 2.8 MB, to native/build/rabi_pilot/labels."""
import pathlib, re, requests
from concurrent.futures import ThreadPoolExecutor
D = pathlib.Path(__file__).resolve().parents[2] / 'native/build/rabi_pilot/labels'; D.mkdir(parents=True, exist_ok=True)
URL = 'https://data.source.coop/radiantearth/'; s = requests.Session()
def listing(prefix):
    token = None
    while True:
        t = s.get(URL, params={'list-type': 2, 'prefix': prefix, **({'continuation-token': token} if token else {})}, timeout=60).text
        yield from re.findall(r'<Key>([^<]*\.tif)</Key>', t)
        m = re.search(r'<NextContinuationToken>([^<]*)', t)
        if not m: return
        token = m[1]
def get(k):
    p = D / k.rsplit('_train_', 1)[1]
    if not p.exists():
        r = s.get(URL + k, timeout=60); r.raise_for_status(); p.write_bytes(r.content)
with ThreadPoolExecutor(8) as pool: list(pool.map(get, listing('agrifieldnet-competition/train_labels/')))
print(len(list(D.glob('*.tif'))), 'files,', sum(p.stat().st_size for p in D.glob('*.tif')), 'bytes')

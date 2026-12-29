import os
import json, pathlib, sys; O=pathlib.Path(__file__).resolve().parents[1]; sys.path.insert(0,str(O/'base/native/places'))
from ask import packed, numbers, ask, DEG
from decimal import Decimal
R_=os.environ['REPO']+'/native/build/pipelines/'
def u(v): return int(Decimal(repr(v))*DEG)
def outline(g):
    parts=[g['coordinates']] if g['type']=='Polygon' else g['coordinates']
    return [[[(u(c[0]),u(c[1])) for c in (r[:-1] if r[0]==r[-1] else r)] for r in p] for p in parts]
WW=json.load(open(R_+'B/mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json'))['features']; VV=json.load(open(R_+'C/panchayat_boundaries.chik_ballapur_chintamani.json'))['features']; NN=json.load(open(R_+'C/nrega_assets.chik_ballapur_chintamani.json'))['features']
W=[outline(f['geometry']) for f in WW]; V=[outline(f['geometry']) for f in VV]

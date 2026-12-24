"""Do published drought layers have drought weeks for every dry spell?

Usage: python published.py [LAYER ...]
A dry spell of N weeks triggers drought in each of them, so the longest run of drought weeks must be
at least N, unless the season ends first. Layers with short column names come from the Earth Engine
pipeline, the others from the local one. An empty label list means no class (no cropland)."""
import collections, concurrent.futures as cf, json, re, sys, urllib.parse, urllib.request
LAYERS = ['banas_kantha_tharad_drought', 'atecf_mh_jalgaon_199_drought', 'atecf_rj_jaisalmer_335_drought',
    'tatamotors_mh_sangli_381_drought', 'raj_samand_bhim_drought', 'ajmer_bhinay_drought', 'koraput_koraput_drought', 'yavatmal_arni_drought']

def fetch(name):
    q = urllib.parse.urlencode(dict(service='WFS', version='1.0.0', request='GetFeature', typeName='drought:'+name, outputFormat='application/json'))
    with urllib.request.urlopen('https://geoserver.core-stack.org:8443/geoserver/drought/ows?'+q, timeout=90) as r:
        return name, [f['properties'] for f in json.load(r)['features']]

def longest(labels):
    best = run = 0
    for x in labels: run = run+1 if x > 0 else 0; best = max(best, run)
    return best

def main():
    total = collections.defaultdict(collections.Counter)
    with cf.ThreadPoolExecutor(4) as pool:
        for name, rows in pool.map(fetch, sys.argv[1:] or LAYERS):
            n, kind = collections.Counter(), 'local'
            for p in rows:
                for k, v in p.items():
                    m = re.fullmatch(r'(drlb|drought_labels)_(\d{4})', k)
                    if not m: continue
                    if m[1] == 'drlb': kind = 'Earth Engine'
                    spell = p.get(('drysp_' if m[1] == 'drlb' else 'dryspell_length_')+m[2])
                    if v in (None, 'None') or spell in (None, 'None'): continue
                    labels = [int(x) for x in json.loads(v)]
                    if int(float(spell)) < 4: continue
                    if not labels: n['no class'] += 1; continue
                    n['dry spells'] += 1
                    if longest(labels) < int(float(spell)): n['cut off by season end' if labels[-1] else 'UNEXPLAINED'] += 1
            total[kind] += n; print(f'{name}: {kind}, {dict(n)}')
    for kind, n in total.items(): print(f'{kind}: {n["dry spells"]} seasons with a dry spell, {n["cut off by season end"]} cut off by the season end, {n["UNEXPLAINED"]} unexplained')

if __name__ == '__main__': main()

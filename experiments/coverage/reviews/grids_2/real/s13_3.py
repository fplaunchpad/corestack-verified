"""Item 3: water bodies joined to the watersheds, inner, by the key mws_uid_list."""
from common13 import *
W = layer('A/swb.surface_waterbodies_chik_ballapur_chintamani.json')
for name, f in (('ndvi', 'B/ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_crop.json'), ('drought', 'B/drought.chik_ballapur_chintamani_drought.json')):
    K = layer(f); keys = [k['properties']['uid'] for k in K]
    first = (['total_area'], [(w['properties'].get('mws_uid_list'), [str(w['properties']['total_area'])]) for w in W])
    t = (['met'], [(k, ['1']) for k in keys])
    a = ask(M.tables('inner', 'refuse', 'last', first, [t]))[0]; b = ask(M.tables('left', 'refuse', 'last', first, [t]))[0]
    print(name, 'lines', len(W), 'watersheds', len(keys), 'refused' if a[0] else 'joined')
    lost = [w['properties'] for w in W if w['properties'].get('mws_uid_list') not in keys]; kept = [w['properties'] for w in W if w['properties'].get('mws_uid_list') in keys]
    ar = lambda l: [float(x['total_area']) for x in l]; big = sorted((float(w['properties']['total_area']), w['properties'].get('mws_uid_list') in keys) for w in W)[::-1]
    print(' lost', len(lost), 'kept', len(kept), 'mean ha', sum(ar(lost)) / max(1, len(lost)), sum(ar(kept)) / len(kept), 'part of area', sum(ar(lost)) / sum(ar(lost) + ar(kept)), 'of the 20 largest', sum(not k for _, k in big[:20]))
    from collections import Counter
    print(' why', Counter(('several' if '_' in str(x['mws_uid_list']) and str(x['mws_uid_list']).count('_') > 1 else 'one' if x['mws_uid_list'] else 'none') for x in lost), [x['mws_uid_list'] for x in lost][:4])
    parts = [x for x in lost if x['mws_uid_list'] and not all(p in keys for p in str(x['mws_uid_list']).replace(', ', ',').split(',') if p.count('_') == 1)]; print(' with a watershed that the layer does not have', len(parts))
print('one key on several water bodies (first table):', len(W) - len({w['properties'].get('mws_uid_list') for w in W}), 'dup wb_id', len(W) - len({w['properties']['wb_id'] for w in W}))

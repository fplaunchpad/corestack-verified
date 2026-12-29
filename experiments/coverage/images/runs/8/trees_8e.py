"""The form of the stored trees of every zone that can be read, for section 3 of rule 8. Read only.
usage: CORESTACK_KEY=... trees_8e.py. Prints figures about the trees, and no tree."""
import ee, os, re
ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY']))
LINE = re.compile(r' *(\d+)\) (?:root \d+ \S+ \S+ \([\d.]+\)|(\S+) (<=|>) (-?\d+(?:\.\d+)?) \d+ \S+ (-?\d+(?:\.\d+)?)( \*)?)')
print('zone trees nodes names | digits of a limit, of a leaf | leaves | below 0 | lines in another order, of another form, children with another question')
for zone in range(1, 21):
    try: texts = ee.FeatureCollection(f'projects/corestack-datasets-beta/assets/models_downscaling_et/rf_aez{zone}_final').aggregate_array('tree').getInfo()
    except ee.EEException as e: print(zone, 'not read:', re.sub(r"'[^']*'", 'the table', str(e))[:70]); continue
    leaves, names, sizes, limits, places, order, form, other = [], set(), [], 0, 0, 0, 0, 0
    for text in texts:
        nodes, seen = {}, []
        for line in re.sub('#.*', '', text).split('\n'):
            if not line.strip(): continue
            m = re.fullmatch(LINE, line.rstrip())
            if not m: form += 1; continue
            k = int(m[1]); seen.append(k); nodes[k] = m
            if m[2]: names.add(m[2]); limits = max(limits, len(m[4].partition('.')[2]))
            if m[6]: leaves.append(float(m[5])); places = max(places, len(m[5].partition('.')[2]))
        way, left = [], [1]
        while left:
            k = left.pop(); way.append(k)
            if k in nodes and not nodes[k][6]:
                left += [2 * k + 1, 2 * k]; a, b = nodes.get(2 * k), nodes.get(2 * k + 1)
                other += not a or not b or (a[2], a[3], a[4], b[3]) != (b[2], '<=', b[4], '>')
        order += way != seen; sizes.append(len(seen))
    print(zone, len(texts), f'{min(sizes)}-{max(sizes)}', len(names), '|', limits, places, '|', min(leaves), max(leaves), '|', sum(v < 0 for v in leaves), '|', order, form, other)

"""The stored trees of the zones 2 to 19 in three programs: the proved one of native/stored_forest, the second one of reference/stored_forest, and Earth Engine.
usage: CORESTACK_KEY=... stored_8f.py KEPT [PIXELS]. KEPT is a file outside the repository for the texts of the trees. native/stored_forest/build.sh has to be run first.
The pixels are made up: numbers of Landsat by chance, and weather near the limits that the trees of the zone ask for. Earth Engine gets the 26 features as numbers of 64 bits.
So this tests the reading of the trees, the way through them and their mean, and neither the images nor the features, which facts_8d.py has."""
import json, os, pathlib, random, re, subprocess, sys, tempfile
import ee
root = pathlib.Path(__file__).resolve().parents[5]
for p in ('reference/stored_forest', 'native/stored_forest'): sys.path.insert(0, str(root / p))
import made_up, stored_forest, against_reference as passed
kept, count = pathlib.Path(sys.argv[1]), int((*sys.argv[2:], 24)[0]); r = random.Random(8)
ee.Initialize(ee.ServiceAccountCredentials(None, os.environ['CORESTACK_KEY']))
table = lambda zone: ee.FeatureCollection(f'projects/corestack-datasets-beta/assets/models_downscaling_et/rf_aez{zone}_final').aggregate_array('tree')
if not kept.exists(): kept.write_text(json.dumps({zone: table(zone).getInfo() for zone in range(2, 20)}))
NAMES = '''MSAVI NDMI NDVI NDWI SAVI NDBI NDIIB7 Albedo LST Rainf_tavg RootMoist_inst SoilMoi0_10cm_inst CanopInt_inst AvgSurfT_inst Qair_f_inst Wind_f_inst Psurf_f_inst
SoilTMP0_10cm_inst Qsb_acc Swnet_tavg Lwnet_tavg Qg_tavg Qh_tavg Qle_tavg SWdown_f_tavg Tair_f_inst'''.split()
total = apart = far = 0; values = set()
for zone, trees in json.loads(kept.read_text()).items():
    limits = {name: [float(v) for v in re.findall(rf'\) {name} <= (\S+)', '\n'.join(trees))] for name in NAMES}; asked, features = [], []
    for _ in range(count):
        pixel = [r.randint(7300, 30000) for _ in range(7)] + [r.randint(38000, 50000)]
        weather = [round((r.choice(limits[n]) + r.choice((0, .01, -.01)) * r.choice(limits[n])) * 10**9) for n in NAMES[9:]]
        q = {'question': 'forest', 'pixel': pixel, 'time': 0, 'images': [[0, [[v] * 4 for v in weather]]], 'place': [0, 2, 0, 2, 1, 1], 'zones': [int(zone)], 'forests': [[int(zone), trees]], 'short': 'leave', 'a': 1, 'b': 1}
        asked.append(q); features.append([float(v / 10**9) for v in made_up.with_digits(made_up.features_of)(pixel, [made_up.Fraction(v) for v in weather])])
    with tempfile.TemporaryDirectory() as d:
        a, b = pathlib.Path(d) / 'in', pathlib.Path(d) / 'out'; a.write_text(''.join(' '.join('M' if v is None else str(v) for v in passed.line(q)) + '\n' for q in asked))
        subprocess.run([passed.PROGRAM, a, b], check=True, capture_output=True); proved = [[int(w) for w in line.split()] for line in b.read_text().splitlines()]
    second = [stored_forest.answer(q)['answer'] for q in asked]
    points = ee.FeatureCollection([ee.Feature(None, dict(zip(NAMES, f), n=i)) for i, f in enumerate(features)])
    earth = points.classify(ee.Classifier.decisionTreeEnsemble(table(int(zone)).map(lambda s: ee.String(s).replace('#.*', '', 'g').trim())), 'et').sort('n').aggregate_array('et').getInfo()
    assert len(proved) == len(second) == len(earth) == count
    for p, s, e in zip(proved, second, earth): total += 1; apart += p != [0, *s]; far += abs(p[1] - e * 10**6) > .51; values.add(p[1])
    print(zone, 'smallest and largest, in mm per day:', *(round(f(p[1] for p in proved) / 10**7, 3) for f in (min, max)), flush=True)
print(f'{total} pixels, {len(values)} different answers. The two programs differ in {apart}, and Earth Engine in {far} by more than the rounding')

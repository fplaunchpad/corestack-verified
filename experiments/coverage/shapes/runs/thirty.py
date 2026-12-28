"""A cell of the crop grid with exactly 30% in the tehsil. usage: thirty.py SCRATCH"""
import contextlib, io, json, os, sys
from shapely import geometry
from pull import pull
g = pull('computing/crop_grid/crop_grid.py', {'gen_grids'}, json=json, geometry=geometry)['gen_grids']; p = os.path.join(sys.argv[1], 'g')
for x, y in ((78, 13), (80, 20), (76.5, 28.6)):
    for w in (1.3, 1.301):
        a, b = x + w * .004, y + .004
        with contextlib.redirect_stdout(io.StringIO()): g(p, [[[x, y], [a, y], [a, b], [x, b], [x, y]]])
        print((x, y), w, 'cells wide:', len(json.load(open(p + '_grids_without_LULC_1.geojson'))['features']), 'cells')

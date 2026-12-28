"""Entry 255 as a table of experiments/coverage/class_areas/rule.md, by its second program (reference/class_areas) and by CoRE Stack's
own function, on a made-up map. The areas of a pixel are those of the function, in cm2, so only the classes are compared."""
import random, sys, tempfile
import geopandas as gpd, numpy as np, rasterio
from rasterio.transform import from_origin
from shapely.geometry import box
from load import ROOT, module
sys.path.insert(0, str(ROOT / "reference/class_areas"))
from areas import M, class_areas

TABLE = [([(1, ("all", [(0, [(v, v)])]))], None) for v in range(4)]
h = module("computing.local_compute_helper")
rng = random.Random(1)
rows, cols = 12, 20
codes = [[rng.choice([0, 1, 2, 3, 7, 255]) for _ in range(cols)] for _ in range(rows)]
ids = [[1 if c < 8 else 2 for c in range(cols)] for _ in range(rows)]
w = gpd.GeoDataFrame({"uid": [1, 2]}, geometry=[box(77, 12.88, 77.08, 13), box(77.08, 12.88, 77.2, 13)], crs=4326)
with tempfile.TemporaryDirectory() as d:
    t = from_origin(77, 13, .01, .01)
    with rasterio.open(d + "/r.tif", "w", driver="GTiff", height=rows, width=cols, count=1, dtype="uint8", crs="EPSG:4326", transform=t, nodata=255) as f:
        f.write(np.array([codes], dtype="uint8"))
    got = h.compute_categorical_raster_areas_for_watersheds(w, d + "/r.tif", [{"value": v, "label": str(v)} for v in range(4)])
    area = [round(float(v) * 1e4) for v in h.compute_pixel_area_grid(transform=t, height=rows, width=cols, crs=rasterio.crs.CRS.from_epsg(4326))[:, 0]]
rule = class_areas(2, rows, cols, area, ids, [[[M if c == 255 else c for c in r] for r in codes]], [M], TABLE)
for k, (whole, figures) in enumerate(rule):
    print("watershed", k + 1, "ha by the table", [round(f[0] / 1e8, 3) for f in figures], "open", round(figures[0][1] / 1e8, 3), "by the code", [round(float(got[str(v)].iloc[k]), 3) for v in range(4)])

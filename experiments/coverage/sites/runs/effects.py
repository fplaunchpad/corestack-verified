"""What some choices change, on Chintamani: border pixels of the attribute map, and the plain mean of slopes."""
import sys, os; sys.path.insert(0, os.path.dirname(__file__))
import numpy as np, geopandas as gpd
from rasterio.features import rasterize
from rasterio.transform import from_origin
from load import ROOT
ws = gpd.read_file(ROOT / "native/build/india/watersheds.json"); x0, y0, x1, y1 = ws.total_bounds; s = .000278
w, h = int((x1 - x0) / s), int((y1 - y0) / s); t = from_origin(x0, y1, s, s)
g = [(q, i + 1) for i, q in enumerate(ws.geometry)]
a, b, c = (rasterize(v, (h, w), transform=t, all_touched=k, dtype="int32") for v, k in ((g, True), (g, False), (g[::-1], True)))
print("pixels", (b > 0).sum(), "touched differs from centre in", ((a != b) & (b > 0)).sum(), "with a reversed list", ((a != c) & (b > 0)).sum(), "outside all by the centre", ((a > 0) & (b == 0)).sum())

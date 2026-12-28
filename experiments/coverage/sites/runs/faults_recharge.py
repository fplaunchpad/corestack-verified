"""Runs CoRE Stack's functions for drainage density, rasters and lithology on made-up data."""
import os, sys, tempfile, warnings
sys.path.insert(0, os.path.dirname(__file__)); warnings.filterwarnings("ignore")
import numpy as np, geopandas as gpd, rasterio
from shapely.geometry import box, LineString
from load import module

dd = module("computing/misc/drainage_density_local_compute.py")

def density(ws, ls):
    w = gpd.GeoDataFrame({"area_in_ha": [a for _, a in ws]}, geometry=[g for g, _ in ws], crs=4326)
    l = gpd.GeoDataFrame({"ORDER": [o for _, o in ls]}, geometry=[g for g, _ in ls], crs=4326)
    r = dd._compute_drainage_density(w, l)
    return r[[c for c in r.columns if c.startswith("drainage_density_") and "stream" not in c]]

A, B = box(78, 13, 78.01, 13.01), box(78.01, 13, 78.02, 13.01)
area = gpd.GeoSeries([A], crs=4326).to_crs(6933).area[0] / 1e4
print("1. a line on the common side of two watersheds, then one in the middle of the first")
print(density([(A, area), (B, area)], [(LineString([(78.01, 13), (78.01, 13.01)]), 1)]).to_string())
print(density([(A, area), (B, area)], [(LineString([(78.005, 13), (78.005, 13.01)]), 1)]).to_string())
print("2. orders 0, 12 and 11, one line each")
for o in (0, 12, 11):
    print(o, density([(A, area)], [(LineString([(78.005, 13), (78.005, 13.01)]), o)]).values.tolist())
print("3. area 0, and area missing")
for a in (0.0, float("nan")):
    print(a, density([(A, a), (B, area)], [(LineString([(78.005, 13), (78.005, 13.01)]), 1)]).values.tolist())
print("4. length on EPSG:7755 against the ellipsoid, 1 km to the north")
from pyproj import Geod
for lat in (8, 13.5, 20, 24, 28, 34, 37):
    s = LineString([(78, lat), (78, lat + .01)])
    print(lat, round(gpd.GeoSeries([s], crs=4326).to_crs(7755).length[0] / Geod(ellps="WGS84").geometry_length(s), 5))

print("5. raster of an attribute")
rv = module("computing/clart/rasterize_vector.py")
def burn(shapes, res=0.000278):
    d = tempfile.mkdtemp()
    g = gpd.GeoDataFrame({"DD": [v for _, v in shapes]}, geometry=[s for s, _ in shapes], crs=4326)
    g.to_file(d + "/a.shp"); rv.rasterize_vector(d + "/a.shp", d + "/a.tif", "DD")
    with rasterio.open(d + "/a.tif") as f:
        return f.read(1), f.bounds, f.nodata
u = 0.000278
def b(x0, y0, x1, y1): return box(78 + x0 * u, 13 + y0 * u, 78 + x1 * u, 13 + y1 * u)
import io, contextlib
def show(t, shapes):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            a, bo, nd = burn(shapes)
        print(t, a.tolist(), "nodata", nd)
    except Exception as e:
        print(t, type(e).__name__, str(e)[:120])
show("3.6 by 2.6 pixels      ", [(b(0, 0, 3.6, 2.6), 5.0)])
show("0.6 wide               ", [(b(0, 0, .6, 2.6), 5.0)])
show("two side by side at 1.5", [(b(0, 0, 1.5, 2.1), 1.0), (b(1.5, 0, 4.1, 2.1), 2.0)])
show("the same, other order  ", [(b(1.5, 0, 4.1, 2.1), 2.0), (b(0, 0, 1.5, 2.1), 1.0)])
show("one value missing      ", [(b(0, 0, 2.1, 2.1), 1.0), (b(2, 0, 4.1, 2.1), None)])
show("one missing, first     ", [(b(0, 0, 2.1, 2.1), None), (b(2, 0, 4.1, 2.1), 1.0)])

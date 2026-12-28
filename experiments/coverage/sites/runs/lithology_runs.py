"""Runs generate_lithology_layer of CoRE Stack on made-up shapefiles."""
import os, sys, tempfile, io, contextlib, warnings
sys.path.insert(0, os.path.dirname(__file__)); warnings.filterwarnings("ignore")
import geopandas as gpd
from shapely.geometry import box
from load import module
m = module("computing/clart/lithology.py")
m.valid_gee_text = lambda s: s
m.is_gee_asset_exists = lambda a: False
m.shutil.rmtree = lambda p: None
kept = {}

def run(rocks, aquifers):
    """rocks: (group, rock, age); aquifers: (principal, major, age, rif). All cover the same land."""
    d = tempfile.mkdtemp() + "/"
    os.makedirs(d + "inputs/X"); os.makedirs(d + "yield_aquifer/X"); os.makedirs(d + "output")
    gpd.GeoDataFrame({"GROUP_NAME": [r[0] for r in rocks], "LITHOLOGIC": [r[1] for r in rocks],
                      "AGE": [r[2] for r in rocks]},
                     geometry=[box(78 + i, 13, 79 + i, 14) for i in range(len(rocks))], crs=4326
                     ).to_file(d + "inputs/X/Lithology.shp")
    gpd.GeoDataFrame({"Principal_": [a[0] for a in aquifers], "Major_Aqui": [a[1] for a in aquifers],
                      "Age": [a[2] for a in aquifers], "Major_Aq_1": "c", "Recommende": [a[3] for a in aquifers]},
                     geometry=[box(78, 13, 78 + len(rocks), 14)] * len(aquifers), crs=4326
                     ).to_file(d + "yield_aquifer/X/aquifer.shp")
    m.LITHOLOGY_PATH = d
    m.rasterize_vector = lambda *a: None
    with contextlib.redirect_stdout(io.StringIO()):
        m.generate_lithology_layer(None, "X")
    g = gpd.read_file(d + "output/X/X.shp")
    return [(r["Principal_"], r["Recommende"], r["Lithology_"]) for _, r in g.iterrows()]

if __name__ == "__main__":
    q = ("Sandstone", "Sandstone", "Eocene", 12.0); lim = ("Limestone", "Limestone", "Eocene", 6.0)
    sha = ("Shale", "Shale", "Eocene", 4.0); un = (None, "Unknown", None, 20.0)
    for t, r, a in [
        ("group missing, aquifer name missing", [(None, "QX", "ZZ")], [q, un]),
        ("all of the rock missing", [(None, None, None)], [q, un]),
        ("nothing fits", [("QQ", "QX", "ZZ")], [q, lim]),
        ("limestone written twice", [("QQ", "LIMESTONE LIMESTONE SANDSTONE QUARTZ", "ZZ")], [q, lim]),
        ("tie, first in the list", [("QQ", "SHALE LIMESTONE", "ZZ")], [sha, lim]),
        ("tie, other order", [("QQ", "SHALE LIMESTONE", "ZZ")], [lim, sha]),
        ("age only", [("QQ", "QX", "Eocene")], [q]),
        ("age decides a tie", [("QQ", "SHALE LIMESTONE", "Jurassic")], [lim, ("Shale", "Shale", "Jurassic", 4.0)]),
        ("factor 9.99 10 15 15.01", [("QQ", w, "Z") for w in ("AAA", "BBB", "CCC", "DDD")],
         [("AAA", "", "", 9.99), ("BBB", "", "", 10.0), ("CCC", "", "", 15.0), ("DDD", "", "", 15.01)]),
        ("factor missing", [("QQ", "SHALE", "ZZ")], [("Shale", "Shale", "X", None), lim]),
        ("factor 0", [("QQ", "SHALE", "ZZ")], [("Shale", "Shale", "X", 0.0), lim]),
    ]:
        try: print(t, run(r, a))
        except Exception as e: print(t, type(e).__name__, str(e)[:150])

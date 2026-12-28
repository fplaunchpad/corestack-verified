"""The correction of evapotranspiration for a farm of which only a part is cropped, and for a farm without any. Uses the
project's own functions for the cropping intensity and for the figures of a farm. Needs a Python with rasterio, geopandas and shapely."""
import ast, pathlib, sys, tempfile
sys.path.insert(0, str(pathlib.Path(__file__).parent))
import numpy as np, geopandas as gpd, rasterio
from rasterio.transform import from_origin
from shapely.geometry import box
from project import et, checkout, fake

KHARIF, DOUBLE, SHRUBS = 8, 10, 12
names = {'np': np, 'Path': pathlib.Path, 'LULC_BASE_DIR': '', 'LULC_VERSION': 'v3', 'ensure_file_exists': lambda p, _: open(p).close()}
tree = ast.parse((checkout / 'computing/local_compute_helper.py').read_text())
wanted = [n for n in tree.body if getattr(n, 'name', '') in ('compute_cropping_intensity', 'resolve_lulc_raster_paths')]; assert len(wanted) == 2
exec(compile(ast.Module(wanted, []), 'local_compute_helper.py', 'exec'), names)
fake('computing.local_compute_helper', ALL_CROP_CLASSES=(8, 9, 10, 11), SINGLE_CROP_CLASSES=(8, 9), LULC_BASE_DIR='',
     compute_cropping_intensity=names['compute_cropping_intensity'], resolve_lulc_raster_paths=names['resolve_lulc_raster_paths'])

s = 0.00009; at = from_origin(78, 13.1, s, s)
def farm(col): return box(78 + col * s, 13.1 - 20 * s, 78 + (col + 10) * s, 13.1 - 10 * s)      # 10 by 10 pixels
farms = gpd.GeoDataFrame({'farm_id': ['all of it', 'a tenth']}, geometry=[farm(10), farm(30)], crs='EPSG:4326')
def figures(aet, pet, crop):
    land = np.full((40, 60), SHRUBS, 'uint8'); land[10:20, 10:20] = crop; land[10:11, 30:40] = crop
    with tempfile.TemporaryDirectory() as d:
        for y in (2017, 2018, 2019):
            with rasterio.open(f'{d}/lulc_v3_{y}_{y + 1}.tif', 'w', driver='GTiff', height=40, width=60, count=1, dtype='uint8', crs='EPSG:4326', transform=at) as o: o.write(land, 1)
        table = et.compute_farm_cropping_intensity(farms, [2019], d)
    x = table.crop_intensity.to_numpy()
    layer = lambda v: np.concatenate([np.full((12, 40, 60), v, 'float64'), np.full((1, 40, 60), v * 365, 'float64')])
    out = et._run_zonal_stats(farms.copy(), layer(aet), at, layer(pet), at, crop_intensity=x, year=2019)
    print(f'AET {aet} and PET {pet} mm a day, crops a year {2 if crop == DOUBLE else 1}')
    for i, row in out.iterrows(): print(f"   cropped: {row.farm_id:10} intensity {x[i]:.2f}   corrected July {row.aet_corrected_jul:.3f}   MAI of July {row.mai_jul:.3f}, October {row.mai_oct:.3f}")
figures(1.5, 4.0, KHARIF); figures(0.0, 4.0, KHARIF); figures(0.0, 4.0, DOUBLE)

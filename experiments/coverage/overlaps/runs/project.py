"""The project's own functions, taken out of the checkout with stand-ins for its imports."""
import json, os, sys, tempfile, types, warnings
from pathlib import Path
import geopandas as gpd, numpy as np, pandas as pd, rasterio, rasterio.merge, shapely
from affine import Affine
from rasterio.windows import Window
from shapely.geometry import box, Polygon, MultiPolygon, shape
from pull import pull, R
import rule
from shared import atoms, of_json, rect
warnings.filterwarnings('ignore')
H = 'computing/local_compute_helper.py'
class C: SINGLE_KHARIF, SINGLE_NON_KHARIF, DOUBLE_CROPPING, TRIPLE_ANNUAL_PERENNIAL = 8, 9, 10, 11
h = pull(H, {'validate_geometry', 'get_union_geometry', 'resolve_aez_code', 'read_validated_vector_file', 'get_watershed_areas_in_hectares', 'compute_cropping_intensity', 'SINGLE_CROP_CLASSES', 'ALL_CROP_CLASSES'},
         gpd=gpd, pd=pd, np=np, LulcClass=C, ensure_file_exists=lambda *a: None, AEZ_VECTOR_PATH='')
aq = pull('computing/misc/aquifer_vector_local.py', {'YIELD_VALUE_MAP', 'PRINCIPAL_AQUIFERS', 'PRINCIPAL_AQUIFER_PERCENT_COLUMNS', '_safe_string', '_safe_int', '_normalize_principal_name', '_map_yield_value',
          '_build_empty_aquifer_properties', '_build_aquifer_properties', '_prepare_aquifers_for_intersection', '_compute_aquifer_properties_for_watersheds', 'compute_watershed_specific_yield'},
          np=np, pd=pd, shapely=shapely, validate_geometry=h['validate_geometry'], get_watershed_areas_in_hectares=h['get_watershed_areas_in_hectares'])
so = pull('computing/misc/soge_vector_local_compute.py', {'_compute_soge_for_watersheds'}, gpd=gpd, pd=pd)
class Log:
    def __getattr__(s, n): return lambda *a, **k: None
et = pull('computing/farm_boundaries/et_intersection.py', {'_get_aez_zones', '_farm_pixel_window', '_farm_pixel_weights', '_weighted_band_means', '_extract_farm_zonal_means', 'compute_farm_cropping_intensity'},
          np=np, pd=pd, gpd=gpd, box=box, warnings=warnings, logger=Log(), CRS='EPSG:4326', AEZ_MIN_OVERLAP_FRAC=0.001, AEZ_GEOJSON='', rasterio=rasterio, Window=Window, LulcClass=C)
def aquifers(*rows):
    d = pd.DataFrame([dict(Principal_=p, yeild__=y) for p, y, _ in rows])
    for c in ('Age', 'Major_Aq_1', 'Major_Aqui', 'zone_m'): d[c] = ''
    d['Lithology_'] = 1; d['Recommende'] = 1
    return gpd.GeoDataFrame(d, geometry=[g for *_, g in rows], crs=4326)

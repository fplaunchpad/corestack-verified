"""Run with an audited local checkout of core-stack-backend at the pinned revision.
Only named functions are imported, avoiding server, DB and queue initialization.
Do not use with untrusted files. See README for the list of adapters."""
import ast,sys,logging,contextlib,io
from enum import IntEnum
from contextlib import ExitStack
from pathlib import Path
import geopandas as gpd, numpy as np, pandas as pd, rasterio
from shapely.geometry import mapping
from rasterio.mask import mask
import pipeline
from tempfile import TemporaryDirectory
PIN='d5cdc25d74709680d4616a6344f4fd75a90a5520'
class LulcClass(IntEnum):
    SINGLE_KHARIF=8
    SINGLE_NON_KHARIF=9
    DOUBLE_CROPPING=10
    TRIPLE_ANNUAL_PERENNIAL=11
EXCEL_SHEET_BY_KEY={'croppingintensity_annual':'croppingIntensity_annual'}
logger=logging.getLogger('ci')
def ensure_file_exists(path,_):
    if not Path(path).is_file(): raise FileNotFoundError(path)
def load(root):
    selections=[
        ('computing/local_compute_helper.py','compute_pixel_area_grid compute_categorical_raster_areas_for_watersheds compute_union_categorical_area_across_rasters_for_watersheds'),
        ('computing/cropping_intensity/cropping_intensity_local.py','INITIAL_YEAR YEARLY_CLASS_DEFINITIONS _compute_yearly_area_columns _compute_total_croppable_area _compute_cropping_intensity_columns'),
        ('stats_generator/utils.py','create_excel_crop_inten')]
    for filename,names in selections:
        path=root/filename
        nodes=ast.parse(path.read_text()).body
        wanted=names.split()
        code=[x for x in nodes if (isinstance(x,ast.FunctionDef) and x.name in wanted)
              or (isinstance(x,ast.Assign) and getattr(x.targets[0],'id','') in wanted)]
        assert len(code)==len(wanted), filename
        exec(compile(ast.Module(body=code,type_ignores=[]),str(path),'exec'),globals())
def upstream(folder):
    g=gpd.read_file(folder/'watersheds.geojson')
    g['area_in_ha']=g.area/10000
    paths=sorted(folder.glob('????.tif'))
    with contextlib.redirect_stdout(io.StringIO()):
        g=_compute_yearly_area_columns(g,paths,2017)
        g=_compute_total_croppable_area(g,paths,2024)
        return _compute_cropping_intensity_columns(g,2017,2024)
def suite():
    with TemporaryDirectory() as d:
        root=Path(d); good=root/'good'; bad=root/'shifted'
        pipeline.fixture(good)
        g=upstream(good)
        pipeline.run(good,root/'out')
        real=gpd.read_file(root/'out/intensity.gpkg')
        assert real.crs==g.crs and real.uid.equals(g.uid) and real.geom_equals(g).all()
        cols=[k for k in g.columns if k not in ('uid','geometry')]
        np.testing.assert_allclose(g[cols].values,real[cols].values,rtol=0,atol=1e-12)
        with pd.ExcelWriter(root/'reference.xlsx',engine='openpyxl') as w:
            create_excel_crop_inten(g.__geo_interface__,None,w,2017,2024)
        sheet='croppingIntensity_annual'
        a,b=[pd.read_excel(p,sheet_name=sheet) for p in [root/'reference.xlsx',root/'out/annual.xlsx']]
        pd.testing.assert_frame_equal(a,b,check_exact=True)
        print(len(g)*len(cols),'numeric vector values agree within 1e-12, worksheet identical in',a.size,'cells')
        pipeline.fixture(bad,True)
        u=upstream(bad)
        print('upstream helper returned',len(u),'watersheds for a 1 m shifted grid')
        try: pipeline.run(bad,root/'shift')
        except ValueError as exc: assert str(exc)=='different grids'
        else: raise AssertionError('shift was accepted')
        print('prototype rejected the shifted grid')
if __name__=='__main__':
    load(Path(sys.argv[1]))
    suite()

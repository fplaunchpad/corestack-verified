"""Independent comparison with the pinned local compute helper. Trusted sources only."""
import contextlib
import io
from pathlib import Path
import sys
import geopandas as gpd
import rasterio
import pandas as pd
import numpy as np
import compare

checkout, rasters, published, output = map(Path, sys.argv[1:5])
compare.load(checkout)
layers = [rasters / f'{y}.tif' for y in range(2017, 2026)]
for layer in layers:
    with rasterio.open(layer) as src:
        print(layer.name, src.shape, src.crs, src.nodata, tuple(src.transform)[:6], flush=True)
p = gpd.read_file(published).set_index('uid')
binary = gpd.read_file(rasters / "layer.zip").set_index("uid")
assert binary.index.is_unique and set(binary.index) == set(p.index) and binary.crs == p.crs
p.geometry = binary.loc[p.index].geometry
g = p[['geometry','area_in_ha']].copy().reset_index()
with contextlib.redirect_stdout(io.StringIO()):
    g = compare._compute_yearly_area_columns(g, layers, 2017)
    g = compare._compute_total_croppable_area(g, layers, 2025)
    g = compare._compute_cropping_intensity_columns(g, 2017, 2025)
g = g.set_index('uid')
cols = [k for k in g if k not in ('area_in_ha','geometry')]
g[cols].to_csv(output / 'reference.csv')
with pd.ExcelWriter(output / 'reference.xlsx', engine='openpyxl') as writer:
    compare.create_excel_crop_inten(g.reset_index().__geo_interface__, None, writer, 2017, 2025)
for name, other in [('published', p)] + [(d, gpd.read_file(Path(d)/'intensity.gpkg').set_index('uid')) for d in sys.argv[5:]]:
    assert g.index.is_unique and other.index.is_unique and set(g.index) == set(other.index)
    print(name)
    for prefix in ['cropping_intensity_', 'total_cropable_', 'single_', 'doubly_', 'triply_']:
        names=[c for c in cols if c.startswith(prefix)]
        delta=(g[names]-other.loc[g.index,names]).abs()
        assert np.isfinite(delta.to_numpy()).all()
        print(prefix,delta.size,delta.max().max(),(delta>1e-6).sum().sum())
    if name!='published':
        np.testing.assert_allclose(g[cols],other.loc[g.index,cols],rtol=0,atol=1e-7)
        assert g.geom_equals(other.loc[g.index]).all() and g.crs==other.crs
        a,b=[pd.read_excel(f,sheet_name='croppingIntensity_annual') for f in
             (output/'reference.xlsx',Path(name)/'annual.xlsx')]
        pd.testing.assert_frame_equal(a,b,check_exact=True)
        print('Matching worksheet cells',a.size)

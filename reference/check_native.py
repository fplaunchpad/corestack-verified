"""Optional independent reader and upstream comparison. Run from reference/."""
from pathlib import Path
import sys
import tempfile
import pandas as pd
import geopandas as gpd
import numpy as np
import compare


def check(checkout, inputs, output):
    compare.load(checkout)
    expected = compare.upstream(inputs)
    actual = gpd.read_file(output / 'intensity.gpkg')
    assert actual.crs == expected.crs and actual.uid.equals(expected.uid)
    assert actual.geom_equals(expected).all()
    cols = [k for k in expected.columns if k not in ('uid', 'geometry')]
    assert set(actual.columns) == set(expected.columns)
    np.testing.assert_allclose(expected[cols].values, actual[cols].values, rtol=0, atol=1e-12)
    with tempfile.TemporaryDirectory() as tmp:
        ref = Path(tmp) / 'ref.xlsx'
        with pd.ExcelWriter(ref, engine='openpyxl') as w:
            compare.create_excel_crop_inten(expected.__geo_interface__, None, w, 2017, 2024)
        a, b = [pd.read_excel(p, sheet_name='croppingIntensity_annual')
                for p in [ref, output / 'annual.xlsx']]
        pd.testing.assert_frame_equal(a, b, check_exact=True)
        print(len(cols)*len(actual), 'numeric vector values within 1e-12,',
              len(actual), 'geometries, CRS, IDs, headers and', a.size, 'exact worksheet cells')


if __name__ == '__main__':
    check(*map(Path, sys.argv[1:]))

"""Makes the real inputs of Chintamani, in the format described in arrays.py.

usage: inputs.py MAPS LAND_COVER OUT      needs rasterio and geopandas
MAPS is native/build/pipelines/E, LAND_COVER is native/build/india with 2023.tif to 2025.tif and layer.zip.

The window is the part of the 30 m grid that the land cover touches, and 12 pixels more on each side, about 350 m.
Land cover beyond its file is missing: the file ends at the box of the watersheds.
- inside     1 where the centre of the pixel is in one of the 114 watersheds
- watershed  the number of that watershed in the order of its uid, 0 outside. The rule does not use it
- road       1 where a road touches the pixel, as rasterio finds with `all_touched`
- stream     1 for a stream of order 3 to 7
- ndvi       missing everywhere, since there is no map of it
A coarse map gives a 30 m pixel the value of the coarse pixel that holds its centre.
"""
import json
import pathlib
import sys

import numpy as np

import arrays
import second as s

YEARS = (2023, 2024, 2025)
MARGIN = 12
FILES = {"rain": "annualPrecipitation", "temperature": "meanAnnualTemperature", "aridity": "aridityIndex",
         "evapotranspiration": "referenceEvapoTranspiration", "top_ph": "topsoilPH", "top_carbon": "topsoilOC",
         "top_cec": "topsoilCEC", "top_density": "topsoilBD", "sub_ph": "subsoilPH", "sub_carbon": "subsoilOC",
         "sub_cec": "subsoilCEC", "sub_density": "subsoilBD", "elevation": "elevation", "slope": "slope",
         "aspect": "aspect", "top_texture": "topsoilTexture", "sub_texture": "subsoilTexture",
         "drainage": "drainage", "awc": "AWC"}


def row_areas(top, step, width, rows):
    """Ground area of a pixel of each row on the WGS 84 ellipsoid, in whole square centimetres."""
    b, e = 6356752.314245179, 0.0818191908426215
    x = e * np.sin(np.radians(top - step * np.arange(rows + 1)))
    zone = b * b / (2 * e) * (x / (1 - x * x) + np.arctanh(x))
    return np.rint(np.radians(width) * (zone[:-1] - zone[1:]) * 1e4).astype("i8")[:, None]


def ten_thousandths(x):
    """Halves away from 0. Exact for the 16-bit and 32-bit numbers of the files: x * 10,000 fits in 38 bits."""
    assert x.dtype.kind in "iu" and x.dtype.itemsize <= 2 or x.dtype == "float32", x.dtype
    x = x.astype("f8") * s.UNIT
    return (np.sign(x) * np.floor(np.abs(x) + 0.5)).astype("i8")


def main(maps, land, out):
    import geopandas as gpd
    import rasterio
    from rasterio.features import rasterize
    from rasterio.transform import Affine
    maps, land = pathlib.Path(maps), pathlib.Path(land)
    with rasterio.open(maps / "slope.tif") as f:
        grid, size = f.transform, f.shape
    cover = []
    for year in YEARS:
        with rasterio.open(land / f"{year}.tif") as f:
            cover.append(np.where(f.read(1) == f.nodata, -1, f.read(1).astype("i8")))
            fine = f.transform
    step = grid.a
    right, down = (fine.c - grid.c) / fine.a, (grid.f - fine.f) / fine.a
    assert max(abs(right - round(right)), abs(down - round(down)), abs(step / fine.a - 3)) < 1e-6, "the grids do not fit"
    right, down = round(right), round(down)
    first = down // 3 - MARGIN, right // 3 - MARGIN
    last = -(-(down + cover[0].shape[0]) // 3) + MARGIN, -(-(right + cover[0].shape[1]) // 3) + MARGIN
    assert min(first) >= 0 and last[0] <= size[0] and last[1] <= size[1], "the 30 m maps are too small"
    rows, columns = last[0] - first[0], last[1] - first[1]
    here = Affine(step, 0, grid.c + first[1] * step, 0, -step, grid.f - first[0] * step)
    y, x = here.f - (np.arange(rows) + 0.5) * step, here.c + (np.arange(columns) + 0.5) * step

    def sample(name):
        with rasterio.open(maps / f"{name}.tif") as f:
            r, c = (f.transform.f - y) / -f.transform.e, (x - f.transform.c) / f.transform.a
            edge = min(np.abs(r - np.rint(r)).min(), np.abs(c - np.rint(c)).min())
            assert edge > 1e-6, f"{name}: a centre is on an edge"
            values = f.read(1)[np.ix_(np.floor(r).astype(int), np.floor(c).astype(int))]
            return values, np.zeros(values.shape, bool) if f.nodata is None else values == f.nodata

    result = {}
    for name, file in FILES.items():
        values, gone = sample(file)
        if name in s.MEASURED:
            result[name] = np.where(gone, s.MISSING, ten_thousandths(values))
        else:
            assert (values == np.floor(values)).all(), name
            result[name] = np.where(gone, s.NO_CODE, values.astype("i8"))
    result["ndvi"] = np.full((rows, columns), s.MISSING, "i8")
    order, _ = sample("distToDrainage")
    result["stream"] = ((order >= 3) & (order <= 7)).astype("i8")
    roads = [f["geometry"] for f in json.loads((maps / "roads.geojson").read_text())["features"]]
    result["road"] = rasterize(roads, (rows, columns), transform=here, all_touched=True, dtype="uint8").astype("i8")
    sheds = gpd.read_file(f"zip://{land / 'layer.zip'}").sort_values("uid")
    result["watershed"] = rasterize([(g, i) for i, g in enumerate(sheds.geometry, 1)], (rows, columns), transform=here,
                                    dtype="int32").astype("i8")
    result["inside"] = (result["watershed"] > 0).astype("i8")
    top, left = down - 3 * first[0], right - 3 * first[1]
    for i, year in enumerate(cover, 1):
        wide = np.full((3 * rows, 3 * columns), -1, "i8")
        wide[top:top + year.shape[0], left:left + year.shape[1]] = year
        result[f"cover{i}"] = wide
    result["area"] = row_areas(here.f, step, step, rows)
    result["fine_area"] = row_areas(here.f, step / 3, step / 3, 3 * rows)
    arrays.save(out, result)
    (pathlib.Path(out) / "names.json").write_text(json.dumps(
        {"watersheds": sheds.uid.tolist(), "years": YEARS, "first_row": first[0], "first_column": first[1]}))
    print(f"{rows} x {columns} pixels of 30 m, {result['inside'].sum()} inside, {result['road'].sum()} with a road, "
          f"{result['stream'].sum()} with a stream")
    print(f"area of a pixel: {result['area'].min()} to {result['area'].max()} cm2")


if __name__ == "__main__":
    main(*sys.argv[1:])

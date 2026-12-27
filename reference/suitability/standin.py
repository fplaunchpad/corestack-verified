"""A stand-in for Earth Engine, enough to run CoRE Stack's own functions of this pipeline from the checkout on arrays.

`load(checkout)` gives the project's modules, with this file in the place of `ee` and empty shells in the place of the
database and the server. `raster(...)` runs `get_pss`, `sites(...)` runs `generate_vector`.

What is assumed about Earth Engine, from its documentation, and not tested here:
- a comparison gives 1 or 0, and no value where an operand has none; `where` changes a pixel only where the test has a
  value and it is not 0; an expression has no value where an operand has none;
- numbers are compared as 64-bit numbers, so a stored 32-bit number is compared as it is;
- the mode of several years ignores years without a value, and takes the lowest of equally frequent values;
- `fastDistanceTransform` gives the squared distance in pixels to the nearest pixel that has a value and is not 0;
- a map of 10 m is read at 30 m by the pixel at the centre;
- a mean over a site counts pixels of 30 m that have a value, each the same.
An image is an array of numbers and an array of "has a value", on pixels of 30 m or of 10 m.
"""
import hashlib
import importlib
import pathlib
import re
import sys
import types

import numpy as np


KNOWN = {}         # distances that were worked out before: the same maps come back in several runs


def squared(yes):
    """dx*dx + dy*dy to the nearest "yes". First along the rows, then over rows further and further away. It is exact up
    to 100 pixels, which is 1 km on a map of 10 m. Beyond that it is known to be more, and no limit here is so far."""
    c = np.arange(yes.shape[1])
    big = 1 << 30
    west = np.maximum.accumulate(np.where(yes, c, -big), 1)
    east = np.minimum.accumulate(np.where(yes, c, big)[:, ::-1], 1)[:, ::-1]
    along = np.minimum(np.minimum(c - west, east - c), 1 << 20).astype("i8") ** 2
    out = along.copy()
    for dy in range(1, min(101, yes.shape[0])):
        out[dy:] = np.minimum(out[dy:], along[:-dy] + dy * dy)
        out[:-dy] = np.minimum(out[:-dy], along[dy:] + dy * dy)
    return out


class World:
    """The maps by the name under which the code asks for them, the area and the sizes of pixels."""
    images = {}
    roads = clip30 = clip10 = area30 = area10 = None
    exported = None


class Number:
    def __init__(self, v):
        self.v = v.v if isinstance(v, Number) else v

    def _new(self, v):
        return Number(v)

    lt = lambda s, o: Number(int(s.v < Number(o).v))
    gte = lambda s, o: Number(int(s.v >= Number(o).v))
    Or = lambda s, o: Number(int(bool(s.v) or bool(Number(o).v)))
    subtract = lambda s, o: Number(s.v - Number(o).v)
    divide = lambda s, o: Number(s.v / Number(o).v)
    abs = lambda s: Number(abs(s.v))
    round = lambda s: Number(float(np.floor(s.v + 0.5)))
    int = lambda s: Number(int(s.v))


class PixelArea:
    """The area of the pixels of whichever image it is multiplied with, in square metres."""
    def __init__(self, f=lambda x: x):
        self.f = f

    def sqrt(self):
        return PixelArea(np.sqrt)

    def on(self, fine):
        return self.f(World.area10 if fine else World.area30)


class Image:
    def __init__(self, source, has=None, name="constant"):
        if isinstance(source, (int, float)):
            shape = World.clip30.shape
            source, has = np.full(shape, float(source)), np.ones(shape, bool)
        elif isinstance(source, str):
            source, has = World.images[source]
        elif isinstance(source, Image):
            self.bands = dict(source.bands)
            return
        self.bands = {name: (source, has)}

    @staticmethod
    def of(bands):
        out = Image.__new__(Image)
        out.bands = bands
        return out

    @staticmethod
    def pixelArea():
        return PixelArea()

    def one(self):
        assert len(self.bands) == 1, list(self.bands)
        return next(iter(self.bands.values()))

    def _each(self, f):
        return Image.of({k: f(*v) for k, v in self.bands.items()})

    def _with(self, other, f):
        """f on this and another image or number; a 10 m map meets a 30 m map at the centres."""
        if isinstance(other, PixelArea):
            return self._each(lambda x, h: (f(x, other.on(x.shape != World.clip30.shape)), h))
        if isinstance(other, Image):
            (a, ha), (b, hb) = at30(self.one()), at30(other.one())
            if self.one()[0].shape == other.one()[0].shape:
                (a, ha), (b, hb) = self.one(), other.one()
            return Image(f(a, b), ha & hb, next(iter(self.bands)))
        return self._each(lambda x, h: (f(x, Number(other).v), h))

    lt = lambda s, o: s._with(o, lambda a, b: (a < b) * 1.0)
    lte = lambda s, o: s._with(o, lambda a, b: (a <= b) * 1.0)
    gt = lambda s, o: s._with(o, lambda a, b: (a > b) * 1.0)
    gte = lambda s, o: s._with(o, lambda a, b: (a >= b) * 1.0)
    eq = lambda s, o: s._with(o, lambda a, b: (a == b) * 1.0)
    And = lambda s, o: s._with(o, lambda a, b: ((a != 0) & (b != 0)) * 1.0)
    Or = lambda s, o: s._with(o, lambda a, b: ((a != 0) | (b != 0)) * 1.0)
    multiply = lambda s, o: s._with(o, lambda a, b: a * b)
    sqrt = lambda s: s._each(lambda x, h: (np.sqrt(x), h))
    reproject = lambda s, crs, scale: s

    def where(self, test, value):
        (x, h), (t, th) = at30(self.one()), at30(test.one())
        return Image(np.where(th & (t != 0), float(Number(value).v), x), h, next(iter(self.bands)))

    def updateMask(self, mask):
        t, th = at30(mask.one())
        return self._each(lambda x, h: (x, h & th & (t != 0)))

    def clip(self, geometry):
        def cut(x, h):
            return x, h & (World.clip30 if x.shape == World.clip30.shape else World.clip10)
        return self._each(cut)

    def rename(self, name):
        name = name[0] if isinstance(name, list) else name
        return Image.of({name: self.one()})

    def select(self, names):
        if names in (["b1"], ["predicted_label"]):
            return self
        return Image.of({n: self.bands[n] for n in ([names] if isinstance(names, str) else names)})

    def addBands(self, other):
        return Image.of({**self.bands, **other.bands})

    def expression(self, text, values):
        images = {k: at30(v.one()) for k, v in values.items() if isinstance(v, Image)}
        numbers = {k: Number(v).v for k, v in values.items() if not isinstance(v, Image)}
        used = set(re.findall(r"[A-Za-z_]\w*", text))
        assert used == set(images) | set(numbers), used
        result = eval(text, {"__builtins__": {}}, {**numbers, **{k: v[0] for k, v in images.items()}})
        return Image(result, np.logical_and.reduce([v[1] for v in images.values()]))

    def fastDistanceTransform(self):
        def far(x, h):
            yes = h & (x != 0)
            if not yes.any():
                return np.full(x.shape, np.inf), np.ones(x.shape, bool)
            key = x.shape, hashlib.sha256(np.packbits(yes).tobytes()).digest()
            if key not in KNOWN:
                KNOWN[key] = squared(yes).astype(float)
            return KNOWN[key], np.ones(x.shape, bool)
        return self._each(far)

    def bandNames(self):
        return types.SimpleNamespace(size=lambda: Number(len(self.bands)))

    def reduceRegion(self, reducer, geometry, scale, maxPixels):
        x, h = self.one()
        here = h & geometry
        return {"final_score": float(x[here].mean()) if here.any() else None}


Number.gt = lambda s, o: s.v > o


def at30(pair):
    """A map of 10 m by the pixels at the centres of the 30 m pixels."""
    return pair if pair[0].shape == World.clip30.shape else (pair[0][1::3, 1::3], pair[1][1::3, 1::3])


class ImageCollection:
    def __init__(self, images):
        self.images = images

    def mode(self):
        votes = [i.one() for i in self.images]
        best, count = np.zeros(votes[0][0].shape), np.zeros(votes[0][0].shape, int)
        there = sum(np.bincount(x[h].astype(int), minlength=256) for x, h in votes)      # classes are 0 to 255
        for value in np.nonzero(there)[0]:
            here = sum((h & (x == value)).astype(int) for x, h in votes)
            best, count = np.where(here > count, value, best), np.maximum(here, count)
        return Image(best, count > 0)


class FeatureCollection:
    def __init__(self, source):
        self.source = source

    def reduceToImage(self, properties, reducer):
        return Image(World.roads.astype(float), World.roads.astype(bool))

    def geometry(self):
        return self

    def map(self, f):
        return [f(x) for x in self.source]


class Feature:
    def __init__(self, pixels):
        self.pixels, self.properties = pixels, {}

    geometry = lambda self: self.pixels

    def set(self, properties):
        self.properties.update(properties)
        return self


class Dictionary:
    def __init__(self, d):
        self.d = d

    def get(self, key):
        return self.d[Number(key).v]


def engine():
    ee = types.ModuleType("ee")
    ee.Image, ee.ImageCollection, ee.FeatureCollection, ee.Number, ee.Dictionary = Image, ImageCollection, FeatureCollection, Number, Dictionary
    ee.String = lambda text: text
    ee.Reducer = types.SimpleNamespace(first=lambda: "first", mean=lambda: "mean", min=lambda: "min")
    ee.Algorithms = types.SimpleNamespace(If=lambda t, a, b: a if (t.v if isinstance(t, Number) else t) else b, IsEqual=lambda a, b: a == b)
    terrain = lambda name: lambda image: Image(name)
    ee.Terrain = types.SimpleNamespace(slope=terrain("slope"), aspect=terrain("aspect"))
    return ee


class Shell(types.ModuleType):
    """A module in which every name exists and does nothing."""
    def __getattr__(self, name):
        if name.startswith("__"):
            raise AttributeError(name)
        return name if name.isupper() else (lambda *a, **k: None)


def load(checkout):
    """The project's modules: raster, vector, properties and profile, and its default profile."""
    checkout = pathlib.Path(checkout).resolve()
    sys.dont_write_bytecode = True
    sys.modules["ee"] = engine()
    utils = "computing.plantation.utils."
    shells = {name: Shell(name) for name in (
        "plantations", "plantations.models", "plantations.management", "plantations.management.commands", "utilities",
        "utilities.constants", "utilities.gee_utils", "utilities.logger", "gee_computing", "gee_computing.models",
        "organization", "organization.models", "projects", "projects.models", "django", "django.contrib", "django.contrib.auth",
        "django.core", "django.core.management", "django.core.management.base", "computing", "computing.utils",
        "computing.plantation", "computing.plantation.utils", utils + "harmonized_ndvi", utils + "plantation_utils",
        utils + "lulc_attachment", utils + "ndvi_attachment")}
    sys.modules.update(shells)
    shells["django.core.management.base"].BaseCommand = object
    shells["computing.plantation"].__path__ = [str(checkout / "computing/plantation")]
    shells["computing.plantation.utils"].__path__ = [str(checkout / "computing/plantation/utils")]
    shells["plantations.management.commands"].__path__ = [str(checkout / "plantations/management/commands")]
    quiet = types.SimpleNamespace(**{k: lambda *a, **b: None for k in ("info", "warning", "error", "exception")})
    shells["utilities.logger"].setup_logger = lambda name: quiet
    gee = shells["utilities.gee_utils"]
    gee.valid_gee_text = lambda text: text
    gee.get_gee_dir_path = lambda parts, asset_path: "/"
    gee.harmonize_band_types = lambda image, kind: image

    def export(image, **rest):
        World.exported = image
    gee.export_raster_asset_to_gee = export

    class Paths(dict):
        __missing__ = lambda self, key: {"path": key}
    shells[utils + "plantation_utils"].dataset_info = Paths()
    ndvi = lambda start, end, roi: types.SimpleNamespace(select=lambda name: types.SimpleNamespace(reduce=lambda how: Image("NDVI")))
    shells[utils + "harmonized_ndvi"].Get_Padded_NDVI_TS_Image = ndvi
    shells[utils + "ndvi_attachment"].get_ndvi_data = lambda sites, *rest: sites
    get = lambda name: importlib.import_module(name)
    seed = get("plantations.management.commands.seed_default_plantation")
    code = types.SimpleNamespace(
        raster=get("computing.plantation.site_suitability_raster"), profile=get(utils + "process_profile"),
        properties=get(utils + "site_properties"), vector=get("computing.plantation.site_suitability_vector"),
        variables=seed.CONFIG_VARIABLES, weights=seed.CONFIG_WEIGHT)
    code.vector.get_site_properties = lambda sites, *rest: sites
    for name in ("raster", "profile", "properties", "vector"):
        assert str(checkout) in getattr(code, name).__file__
    return code


def raster(code, own=None, project=False):
    """Runs `get_pss` on the maps of World for 2023 to 2025. `own` is (variables, weights) of a project's profile.

    Gives {band: (numbers, has a value)}: Climate, Soil, Topography, Ecology, Socioeconomic, final_score."""
    row = types.SimpleNamespace(config_weight=code.weights, config_variables=code.variables)

    class Found(list):
        exists = lambda self: bool(self)
    mine = Found([types.SimpleNamespace(config_variables=own[0], config_weight=own[1])] if own else [])
    code.raster.PlantationProfile = types.SimpleNamespace(objects=types.SimpleNamespace(get=lambda profile_id: row, filter=lambda project: mine))
    where = types.SimpleNamespace(name="p", state=types.SimpleNamespace(state_name="S")) if project or own else None
    World.exported = None
    out = sys.stdout
    sys.stdout = types.SimpleNamespace(write=lambda t: None, flush=lambda: None)
    try:
        code.raster.get_pss(FeatureCollection(None), 2023, 2025, "name", org="o", project=where, state="s", district="d", block="b")
    finally:
        sys.stdout = out
    return World.exported.bands


def cover_names(code):
    return [f"{code.raster.PAN_INDIA_RIVER_BASIN_LULC_V3_BASE_PATH}_{y}_{y + 1}" for y in (2023, 2024, 2025)]


def sites(code, score, has, pixels, is_default):
    """Runs `generate_vector` on a map of classes: the properties it gives to each site of `pixels`."""
    World.clip30 = np.ones(score.shape, bool)
    image = Image(score, has, "final_score")
    features = [Feature(p) for p in pixels]
    code.vector.generate_vector(FeatureCollection(features), 2023, 2025, image, is_default, "d", "a", "s", "project")
    return [f.properties for f in features]

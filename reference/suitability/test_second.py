"""The worked examples of rule.md, section 11, by number."""
import unittest
from fractions import Fraction as F

import second as s

P = {"rain": 600, "temperature": 24, "aridity": 3000, "evapotranspiration": 2000,
     "top_ph": "6.4", "top_cec": 12, "top_carbon": "0.86", "top_density": "1.54",
     "sub_ph": "6.3", "sub_cec": 15, "sub_carbon": "0.38", "sub_density": "1.52",
     "ndvi": "0.3", "elevation": 850, "slope": 3, "aspect": 180}
CODES = {"top_texture": 2, "sub_texture": 5, "drainage": 4, "awc": 1}
DEFAULT = s.default_profile()
AWAY = {"road": 130, "stream": 250, "settlement": 70}


def label_of(name, value, profile=DEFAULT, missing="best", unlisted="best"):
    return s.label(profile, name, value, missing, unlisted)


def pixel(cover=(8, 8, 8), missing="best", unlisted="best", tie="lowest", scale="five", away=None, **change):
    """Labels, themes, final score, class of land and class of one pixel; distances are given in whole metres."""
    values = {**{k: s.to_unit(F(v)) for k, v in P.items()}, **CODES}
    for k, v in change.items():
        values[k] = v if k in CODES or v == s.MISSING else s.to_unit(F(v))
    here = s.land_class(cover, tie)
    labels = {k: label_of(k, v, missing=missing, unlisted=unlisted) for k, v in values.items()}
    labels["land_cover"] = label_of("land_cover", here, missing=missing, unlisted=unlisted)
    for k, metres in {**AWAY, **(away or {})}.items():
        # n = metres^2 with pixels of 1 m x 1 m = 10,000 cm2 is exactly this distance.
        labels[k] = s.distance_label(DEFAULT, k, metres ** 2, 10_000, unlisted)
    themes, final = s.scores(s.WEIGHTS, labels)
    return labels, dict(zip(s.THEMES, themes)), final, here, final is not None and s.pixel_class(scale, final)


def small_map(cover=(8, 8, 8), **change):
    """P as a map of one pixel, without roads, streams and settlements."""
    data = {k: [[s.to_unit(F(v))]] for k, v in P.items()}
    data.update({k: [[v]] for k, v in CODES.items()})
    data.update(inside=[[1]], road=[[0]], stream=[[0]], area=[9_000_000], fine_area=[1_000_000] * 3,
                cover=[[[y] * 3 for _ in range(3)] for y in cover])
    data.update(change)
    return data


ALL = [(None, 0), (0, None)]


def own(percentages=(35, 20, 25, 10, 10), unwanted=(), **change):
    """An own profile in which everything is wanted but the variables of `unwanted`."""
    wanted = {name: ALL for name in s.MEASURED}
    wanted.update({name: [(0, None)] for name in s.DISTANCES})
    wanted.update({name: list(s.CHOICES[name]) for name in s.CODED})
    for name in unwanted:
        wanted[name] = [(900_000_000, None)] if name in s.MEASURED else wanted[name]
    wanted.update(change)
    return s.own_profile(wanted, dict(zip(s.THEMES, percentages)))


class Examples(unittest.TestCase):
    def test_01_pixel(self):
        labels, themes, final, _, five = pixel()
        want = dict(rain=5, temperature=1, aridity=5, evapotranspiration=1, top_ph=1, top_carbon=3, top_cec=2,
                    top_texture=2, top_density=4, sub_ph=1, sub_carbon=3, sub_cec=1, sub_texture=1, sub_density=3,
                    drainage=1, awc=1, road=3, stream=5, settlement=2, ndvi=3, land_cover=5, elevation=1, slope=1,
                    aspect=1)
        self.assertEqual(labels, want)
        self.assertEqual(themes, dict(climate=30_000, soil=15_500, topography=10_000, ecology=40_000,
                                      distances=33_300))
        self.assertEqual((final, five), (2_343_000, 2))
        self.assertEqual(pixel(scale="site")[4], 1)

    def test_02_slope_at_a_limit(self):
        labels, themes, final, _, five = pixel(slope=5)
        self.assertEqual((labels["slope"], themes["topography"], final, five), (2, 14_000, 2_443_000, 2))
        self.assertEqual(pixel(slope="4.9999")[0]["slope"], 1)

    def test_03_rain_at_a_limit(self):
        self.assertEqual(pixel(rain=1000)[0]["rain"], 5)
        self.assertEqual(pixel(rain="1000.0001")[0]["rain"], 4)

    def test_04_stored_number(self):
        stored = F(0.4000000059604645)
        self.assertEqual(s.to_unit(stored), 4000)
        labels, _, final, _, _ = pixel(sub_carbon=stored)
        self.assertEqual((labels["sub_carbon"], final), (3, 2_343_000))
        labels, _, final, _, _ = pixel(sub_carbon="0.4001")
        self.assertEqual((labels["sub_carbon"], final), (2, 2_333_000))
        self.assertEqual([s.to_unit(F(x)) for x in ("0.00005", "-0.00005", "0.00004", "-0.00004")], [1, -1, 0, 0])

    def test_05_class_limit(self):
        _, themes, final, _, five = pixel(slope=12, top_carbon="1.5", away={"stream": 200})
        self.assertEqual((themes["topography"], themes["distances"], themes["soil"]), (18_000, 30_000, 15_000))
        self.assertEqual((final, five), (2_500_000, 3))

    def test_06_missing_ndvi(self):
        for way, want in (("best", (1, 30_000, 2_243_000)), ("worst", (5, 50_000, 2_443_000)),
                          ("none", (None, None, None))):
            labels, themes, final, _, _ = pixel(ndvi=s.MISSING, missing=way)
            self.assertEqual((labels["ndvi"], themes["ecology"], final), want)
            self.assertEqual(themes["climate"], 30_000)
        out = s.run(small_map(ndvi=[[s.MISSING]]), DEFAULT, missing="none")
        self.assertEqual([out[k][0][0] for k in ("ecology", "final", "state", "class", "climate")],
                         [-1, -1, 3, -1, 30_000])

    def test_07_missing_rain(self):
        labels, themes, final, _, _ = pixel(rain=s.MISSING)
        self.assertEqual((labels["rain"], themes["climate"], final), (1, 16_000, 1_853_000))
        self.assertEqual(pixel(rain=s.MISSING, missing="worst")[0]["rain"], 5)

    def test_08_unlisted(self):
        for way, want in (("best", (1, 2_143_000)), ("worst", (5, 2_343_000))):
            labels, _, final, here, _ = pixel(cover=(13, 13, 13), unlisted=way)
            self.assertEqual((labels["land_cover"], final), want)
            self.assertTrue(s.is_shown(False, here))
        self.assertEqual([pixel(drainage=7, unlisted=w)[0]["drainage"] for w in ("best", "worst")], [1, 4])

    def test_09_code_0(self):
        for way in ("best", "worst", "none"):
            labels, _, final, _, _ = pixel(top_texture=0, missing=way, unlisted=way)
            self.assertEqual((labels["top_texture"], final), (5, 2_373_000))

    def test_10_land_cover(self):
        for tie in ("lowest", "latest", "none"):
            self.assertEqual(s.land_class((8, 8, 10), tie), 8)
            self.assertEqual(s.land_class((0, 12, 12), tie), 12)
            self.assertEqual(s.land_class((0, 0, 9), tie), 9)
            self.assertEqual(s.land_class((0, 0, 0), tie), -1)
        self.assertEqual([s.land_class((6, 8, 10), t) for t in ("lowest", "latest", "none")], [6, 10, -1])
        forest = small_map(cover=(6, 6, 6))
        self.assertEqual(s.run(forest, DEFAULT)["state"], [[2]])
        self.assertEqual(s.run(forest, own(), scale="own")["state"], [[4]])

    def test_11_distance(self):
        def at(n, area):
            return s.distance_label(DEFAULT, "road", n, area, "best")
        self.assertEqual([at(4, 8_700_000), at(5, 8_700_000), at(4, 9_000_000), at(0, 9_000_000),
                          at(None, 9_000_000)], [1, 2, 2, 1, 5])
        self.assertEqual(s.nearest([[1, 0, 0], [0, 0, 0]]), [[0, 1, 4], [1, 2, 5]])
        self.assertEqual(s.nearest([[0, 0]]), [[None, None]])

    def test_12_wanted_range(self):
        ph = own(top_ph=[(55_000, 72_000)])
        self.assertEqual([label_of("top_ph", x, ph) for x in (55_000, 71_999, 72_000, s.MISSING)], [1, 1, 0, 1])
        self.assertEqual(label_of("top_ph", s.MISSING, ph, missing="worst"), 0)
        rain = own(rain=[(None, 500_000), (1_000_000, None)])
        self.assertEqual([label_of("rain", x * s.UNIT, rain) for x in (49, 50, 99, 100)], [1, 0, 0, 1])
        out = s.run(small_map(), own(top_ph=[(75_000, 55_000)]), scale="own")
        self.assertEqual((out["accepted"], out["final"], out["state"]), (False, [[-1]], [[-1]]))
        both = own(top_ph=[(50_000, 70_000), (70_000, 90_000)])
        self.assertEqual(label_of("top_ph", 70_000, both), 1)

    def test_12_directions(self):
        for name, ranges in s.DIRECTIONS.items():
            profile = own(aspect=ranges)
            for x in list(range(0, 3_600_001, 112_500)) + [224_999, 225_000, 3_374_999, 3_375_000, 3_600_000]:
                self.assertEqual(label_of("aspect", x, profile), int(s.direction_name(x) == name))
            self.assertEqual([label_of("aspect", x, profile) for x in (-1, 3_600_001)], [0, 0])

    def test_13_own_profile(self):
        out = s.run(small_map(), own(unwanted=("rain",)), scale="own")
        self.assertEqual((out["climate"], out["final"], out["class"]), ([[6_500]], [[877_500]], [[1]]))
        labels = {v: int(v in s.GROUPS["climate"] + s.GROUPS["distances"]) for v in s.VARIABLES}
        _, final = s.scores({**s.WEIGHTS, "final": (40, 20, 20, 10, 10)}, labels)
        self.assertEqual((final, s.pixel_class("own", final)), (500_000, 0))

    def test_14_weights(self):
        tens = own((10,) * 5)
        self.assertFalse(s.run(small_map(), tens, total="refuse", scale="own")["accepted"])
        out = s.run(small_map(), tens, scale="own")
        self.assertEqual((out["final"], out["class"]), ([[500_000]], [[0]]))

    def test_15_site(self):
        states, classes = [2] * 97 + [4] * 3, [-1] * 97 + [1] * 3
        self.assertEqual(s.site(states, classes, "leave"), (1, 10_000))
        self.assertEqual(s.site(states, classes, "count"), (0, 9_700))

    def test_16_tie_in_a_site(self):
        self.assertEqual(s.answer(4, 2, 4, "leave"), (1, 5_000))
        self.assertEqual(s.answer(3, 1, 3, "leave"), (0, 6_666))

    def test_17_empty(self):
        self.assertEqual(s.answer(0, 0, 5, "leave"), (-1, -1))
        self.assertEqual(s.answer(0, 0, 5, "count"), (0, 10_000))
        self.assertEqual([s.answer(0, 0, 0, o) for o in ("leave", "count")], [(-1, -1)] * 2)
        out = s.run(small_map(inside=[[0]]), DEFAULT)
        self.assertEqual((out["accepted"], out["state"]), (True, [[1]]))

    def test_18_names(self):
        self.assertEqual([s.aridity_name(x) for x in (20_000_000, 19_999_999, -1, s.MISSING)],
                         ["semi-arid", "arid", None, None])
        self.assertEqual([s.direction_name(x) for x in (3_375_000, 3_374_999, 0, s.MISSING, 3_600_001)],
                         ["north", "north-west", "north", None, None])


if __name__ == "__main__":
    unittest.main()

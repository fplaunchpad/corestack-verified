"""The library, CoRE Stack's own functions and the published layers of Chintamani, against second.py.

usage: published.py CHECKOUT LAYERS RAW_FORTNIGHT.json DATA_DIR [SERIES] [ROUNDS]
DATA_DIR is filled by inputs.py. SERIES is the number of random series, ROUNDS of made-up gaps.

1. Trend and slope against pymannkendall, on random series with ties and gaps and on every published one.
2. The project's workbook, its indicators for the filters and two functions of the watershed report, run
   from the checkout on the published layers. Nothing of them is copied here. Django, the settings and
   the other modules that are not installed have stand-ins.
3. The same on ROUNDS copies of the layers in which years are taken out at random, the report on the first.
4. Inputs on which the project stops.
5. The figures about Chintamani that rule.md and faults.md give for the choices.

A difference has to be the one that `as_code` states, or lie within the bound that follows from the
rounding of the workbook to two decimals. Exits with 1 on any other.
"""
import copy, importlib.abc, importlib.machinery, io, json, logging, pathlib, random, shutil, sys, tempfile
import contextlib, math, types, warnings
from collections import Counter
from unittest.mock import MagicMock
import numpy as np
import pandas as pd
import pymannkendall
import inputs, second
from second import DEFAULTS, M

sys.dont_write_bytecode = True      # nothing is written in the checkout
checkout, layers, raw_fortnight, data = map(pathlib.Path, sys.argv[1:5])
SERIES = int(sys.argv[5]) if len(sys.argv) > 5 else 60_000
ROUNDS = int(sys.argv[6]) if len(sys.argv) > 6 else 2
WORD = {"increasing": 1, "no trend": 0, "decreasing": -1}
YEARS = inputs.YEARS
bad = []


def say(good, text):
    print(("" if good else "NOT EXPLAINED: ") + text, flush=True)
    if not good:
        bad.append(text)


# 1. The library

def library(x):
    r = pymannkendall.original_test([math.nan if v == M else v for v in x])
    return WORD[r.trend], r.slope


def against_library(series):
    """Series on which trend or slope is another one. With 2 to 4 values the library says no trend."""
    out = []
    for x in series:
        t, s = library(x)
        ours, slope = second.trend(x), second.slope(x)
        few = len(second.present(x)) < 5
        if (ours != M or t != 0) if few else ours != t:
            out.append(("trend", x, ours, t))
        if abs(slope - 100 * s) > 0.5 + 1e-9 * abs(100 * s):
            out.append(("slope", x, slope, 100 * s))
    return out


def random_series(rng):
    n = rng.randint(2, 14) if rng.random() < 0.95 else rng.randint(15, 100)
    top = rng.choice([1, 2, 3, 6, 20, 10**6])
    lean = rng.choice([0, 0, 0.3, 1, -1, -0.3]) * top / n
    x = [round(rng.randint(-top, top) + lean * i * 2) for i in range(n)]
    if rng.random() < 0.3:
        x = [M if rng.random() < 0.3 else v for v in x]
    return x if len(second.present(x)) > 1 else random_series(rng)


# 2. The project

class Standins(importlib.abc.MetaPathFinder, importlib.abc.Loader):
    """Empty modules for those that are not installed, and for modules of the server."""
    names = ("django", "rest_framework", "nrm_app", "yaml", "computing", "geoadmin", "utilities", "stats_generator.models",
             "stats_generator.local_layers", "dpr.models")

    def find_spec(self, name, path=None, target=None):
        if any(name == n or name.startswith(n + ".") for n in self.names):
            return importlib.machinery.ModuleSpec(name, self, is_package=True)

    def create_module(self, spec):
        m = MagicMock(name=spec.name)
        m.__path__, m.__spec__, m.__name__ = [], spec, spec.name
        return m

    def exec_module(self, module):
        pass


class Project:
    def __init__(self, folder):
        self.folder = pathlib.Path(folder)
        sys.meta_path.insert(0, Standins())
        for package in ("stats_generator", "dpr"):     # without running the __init__ of the project
            p = types.ModuleType(package)
            p.__path__ = [str(checkout / package)]
            sys.modules[package] = p
        import stats_generator.utils as utils, stats_generator.mws_indicators as filters, dpr.gen_mws_report as report
        self.utils, self.filters, self.report = utils, filters, report
        filters.resolve_stats_excel_base_dir = lambda *_: self.folder
        report.DATA_DIR_TEMP = f"{self.folder}/"
        filters.fetch_drought_layer_years = lambda: [str(y) for y in YEARS]
        self.tests = []         # each trend that the report asks for
        report.mk = types.SimpleNamespace(original_test=self.listen)
        logging.disable(logging.CRITICAL)

    def listen(self, x):
        r = pymannkendall.original_test(x)
        self.tests.append(WORD[r.trend])
        return r

    def run(self, got, last_season=2024, report=True):
        """The figures for each watershed: from the filters, and trends from the report."""
        folder = self.folder / "S" / "D"
        shutil.rmtree(folder, ignore_errors=True)
        folder.mkdir(parents=True)
        collection = {k: {"features": [{"properties": p} for p in v]} for k, v in got.items()}
        u = self.utils
        with warnings.catch_warnings(), contextlib.redirect_stdout(io.StringIO()) as printed:
            warnings.simplefilter("ignore")
            with pd.ExcelWriter(folder / "d_b.xlsx", engine="openpyxl") as writer:
                u.create_excel_annual_mws(u.parse_geojson_annual_mws(collection["water"]), None, writer)
                u.create_excel_crop_inten(collection["crops"], None, writer, YEARS[0], YEARS[-1])
                u.create_excel_crop_drou(collection["drought"], None, writer, YEARS[0], YEARS[-1])
                u.create_excel_seas_mws([u.process_feature(f) for f in collection["fortnight"]["features"]], None, writer, YEARS[0], last_season)
            if not (folder / "D_B.xlsx").exists():      # a file system that tells the two names apart
                shutil.copy(folder / "d_b.xlsx", folder / "D_B.xlsx")
            self.filters.Response.reset_mock()
            self.filters.generate_mws_data_for_kyl_filters("S", "D", "B", "json", regenerate=True)
            made = folder / "D_B_KYL_filter_data.json"
            if not made.exists():
                return self.filters.Response.call_args_list[0].args[0]["message"]
            out = {r["mws_id"]: r for r in json.loads(made.read_text())}
            for uid in out if report else ():
                self.tests = []
                text = self.report.get_cropping_intensity("S", "D", "B", uid)[0]
                assert len(self.tests) == 1, "the report did not test the cropping intensity"
                balance = self.report.get_water_balance_data("S", "D", "B", uid)
                out[uid]["report"] = self.tests[:2] + [text, balance[0], balance[4]]
            for kind in ("crop", "tree"):
                if kind in got:
                    rows = u.create_excel_for_ndvi(collection[kind], f"{kind}_trend").to_dict("records")
                    out[kind] = {r["UID"]: r for r in rows}
        return out


def two_decimals(x, unit):
    """What is left of a list after the workbook, in the units of the rule."""
    return [M if v == M else round(round(v / unit, 2) * unit) for v in x]


def as_code(w):
    """The input that the rule has to be given to get what the project gets from w: its handling of gaps."""
    zero = lambda x: [0 if v == M else v for v in x]
    c = dict(w)
    rainy = 8       # the annual layer has no column for the ninth year
    for k in ("rain", "runoff", "storage", "kharif"):
        c[k] = w[k][:rainy]
    c["rain sum"], c["runoff sum"], c["kharif"] = zero(c["rain"]), zero(c["runoff"]), zero(c["kharif"])
    for k in ("intensity", "one", "two", "three", "spell"):
        c[k] = zero(w[k])
    c["farmland"] = 0 if w["farmland"] == M else w["farmland"]
    c["labels"] = [[v if v in (1, 2, 3) else 0 for v in y] or [0] for y in w["labels"]]
    return c


def compare(rows, project, absent, notes, reports=True):
    """Differences that neither as_code nor the rounding of the workbook explains."""
    out, worst = [], Counter()
    for uid, w in rows.items():
        p, c, rule = project[uid], as_code(w), second.indicators(w)
        no_trend = lambda t: 0 if t == M else t         # the library, for fewer than five values

        def look(what, got, code, bound, ours):
            """got: the project. code: the rule on as_code. ours: the rule on the input itself. All in the project's unit."""
            if got == -9999 or code is None:
                if not (got == -9999 and code is None):
                    out.append((what, uid, got, code))
            else:
                worst[what] = max(worst[what], abs(got - code))
                if abs(got - code) > bound:
                    out.append((what, uid, got, code, bound))
            same = got != -9999 and ours is not None and abs(got - ours) <= bound
            if not same and not (got == -9999 and ours is None):
                notes[what] += 1

        def label(what, got, values, unit, ours):
            t = no_trend(second.trend(values))
            if int(got) != t:
                rounded = no_trend(second.trend(two_decimals(values, unit)))
                notes["label changed by the rounding of the workbook"] += 1
                if int(got) != rounded:
                    out.append((what, uid, got, t, rounded))
            if int(got) != ours:
                notes[f"{what}, fewer than 5 values" if ours == M else what] += 1

        real = lambda v, unit: None if v == M else v / unit
        # A yearly figure in the workbook is 0.005 off at most. The means are rounded to four decimals.
        half = 0.005 + 0.00005 + 1e-9
        look("avg_precipitation", p["avg_precipitation"], real(second.mean(c["rain sum"], 1), 1000), half + 0.0005, real(rule["rain_mean"], 1000))
        look("avg_runoff", p["avg_runoff"], real(second.mean(c["runoff sum"], 1), 1000), half + 0.0005, real(rule["runoff_mean"], 1000))
        look("mean_annual_delta_g_mm", p["mean_annual_delta_g_mm"], real(second.mean(c["storage"], 1), 1000), half + 0.0005, real(rule["storage_mean"], 1000))
        look("cropping_intensity_avg", p["cropping_intensity_avg"], second.mean(c["intensity"], 1) / 1e4, half + 0.00005, real(rule["intensity_mean"], 1e4))
        label("trend_annual_rainfall", p["trend_annual_rainfall"], c["rain"], 1000, rule["rain_trend"])
        label("cropping_intensity_trend", p["cropping_intensity_trend"], c["intensity"][:6], 10_000, rule["intensity_trend"])
        # Each quotient moves by 0.01 at most, and so does their median.
        look("cropping_intensity_trend_value", p["cropping_intensity_trend_value"], second.slope(c["intensity"][:6]) / 1e6, 0.01 + 1e-6, real(rule["intensity_slope"], 1e6))
        if M in c["storage"]:
            look("trend_g", int(p["trend_g"]), None, 0, real(rule["ground_trend"], 1))
        else:
            label("trend_g", p["trend_g"], c["storage"], 1000, rule["ground_trend"])
        rain, kharif = sum(c["rain sum"]), sum(c["kharif"])
        share, year = kharif / rain, rain / len(c["rain"]) / 1000
        look("kharif_annual_rainfall_ratio", p["kharif_annual_rainfall_ratio"], share, (1 + share) * half / (year - half) + 0.00005 + 1e-9, real(rule["kharif_share"], 1e4))
        for k, name in (("one", "avg_single_cropped"), ("two", "avg_double_cropped"), ("three", "avg_triple_cropped")):
            land, share = c["farmland"] / 1e8, second.share_of_land(c[k], c["farmland"], 1) / 1e4 if c["farmland"] else 0
            bound = (100 + share) * 0.005 / (land - 0.005) + 0.0001 + 1e-9 if land else 0
            look(name, p[name], share, bound, real(rule[f"{k}_share"], 1e4))
        category, weeks = second.drought(c["labels"], 1, 5, 0, 0)
        lost = ("onset", uid) in absent
        look("drought_category", p["drought_category"], None if lost else category, 0, real(rule["drought_category"], 1))
        look("max_drought_weeks", p["max_drought_weeks"], weeks, 0, real(rule["drought_weeks"], 1))
        look("avg_number_dry_spell", p["avg_number_dry_spell"], second.mean([v * 10_000 for v in c["spell"]], 1) / 1e4, 0.0001 + 1e-9, real(rule["spell_mean"], 1e4))
        # A null is skipped here. A property that is absent becomes the text "0", which is read back as 0.
        have = [0 if ("spell", uid, i) in absent else v for i, v in enumerate(w["spell"])]
        have = [v for v in have if v != M]
        look("max_dry_spell_weeks", p["max_dry_spell_weeks"], max(have) if have else None, 0, real(rule["spell_max"], 1))
        # The project counts 29 February in 2020 and 2024.
        days = [second.day_number(o) + (y % 4 == 0) for y, o in zip(YEARS, w["onset"]) if o != M]
        look("monsoon_onset_day_range", p["monsoon_onset_day_range"], None if lost or not days else max(days) - min(days), 0, real(rule["onset_range"], 1))
        if reports:
            inten, ground, _, _, balance = p["report"]
            given = [0 if ("crops", uid, i) in absent else v for i, v in enumerate(w["intensity"])]
            nine = second.indicators(w, {"drop": 0})["intensity_trend"]
            label("report, cropping intensity", inten, given, 10_000, nine)
            label("report, groundwater", ground, c["storage"], 1000, rule["ground_trend"])
            if M not in c["storage"]:
                look("report, mean water balance", balance, rule["storage_mean"] / 1000, 0.01 + 0.0005 + 1e-9, rule["storage_mean"] / 1000)
    return out, worst


def ndvi(got, kind, rows, notes):
    """The project's summary of NDVI. It leaves missing dates out and closes the gap."""
    out, worst = [], Counter()
    for uid, x in rows.items():
        p, v = got[kind][uid], second.present(x)
        if len(v) < 2:
            notes[f"NDVI, no values, told as {p[f'{kind}_trend']}"] += 1
            if (p[f"{kind}_trend"], p[f"{kind}_slope"]) != ("No trend", -9999):
                out.append((kind, uid, p))
            continue
        trend, slope, mean = second.trend(v), second.slope(v), second.mean(v, 1)
        if WORD[p[f"{kind}_trend"].lower()] != (0 if trend == M else trend):
            out.append((kind, uid, p, trend))
        # A value is 0.5 millionths off at most, so a quotient is one off at most.
        for what, unit, bound in ((slope, 1e8, 1e-6 + 1e-8), (mean, 1e6, 1.01e-6)):
            key = f"{kind}_{'slope' if what is slope else 'mean'}"
            off = abs(p[key] - what / unit)
            worst[key] = max(worst[key], off)
            if off > bound:
                out.append((key, uid, p[key], what / unit))
        notes["NDVI, slope with closed gaps"] += slope != second.slope(x)
    return out, worst


def gaps(got, bin_kharif, rng):
    """Copies of the layers with years taken out, their input for the rule, and what is absent, not null."""
    new, absent, rows = {k: copy.deepcopy(got[k]) for k in ("water", "crops", "drought", "crop")}, set(), {}
    new["fortnight"] = [dict(p) for p in got["fortnight"]]
    pick = lambda most: rng.sample(range(9), rng.choice([0, 1, 1, 2, most]))

    def take(p, kind, uid, i, *keys):
        """The property is null, or not there."""
        gone = rng.random() < 0.5
        for k in keys:
            if gone:
                p.pop(k, None)
            else:
                p[k] = None
        if gone:
            absent.update({(kind, uid), (kind, uid, i)})

    for w, c, d, f, k in zip(*(new[k] for k in ("water", "crops", "drought", "fortnight")), bin_kharif):
        uid, k = w["uid"], list(k)
        assert uid == c["uid"] == d["uid"] == f["uid"]
        for i in pick(5):
            if i < 8 and sum(f"{y}_{y + 1}" in w for y in YEARS) > 2:      # part 4 has fewer than two years of rain
                key = f"{YEARS[i]}_{YEARS[i] + 1}"
                one = rng.random() < 0.3
                if one:         # one figure of the year
                    year = json.loads(w[key])
                    if rng.random() < 0.5:
                        year["RunOff"] = None
                    else:
                        year["DeltaG"] = year["G"] = None
                    w[key] = json.dumps(year)
                else:
                    del w[key]
        for i in pick(5):
            for key in [t for t in f if t[:4] == str(YEARS[i]) and t[5:7] in ("07", "08", "09", "10")]:
                del f[key]
            k[i] = M
        for i in pick(9):
            y = YEARS[i]
            take(c, "crops", uid, i, f"cropping_intensity_{y}", *(f"{n}_cropped_area_{y}" for n in ("single", "doubly", "triply")))
        if rng.random() < 0.1:
            take(c, "farmland", uid, 0, "total_cropable_area_ever_hydroyear_2017_2025")
        for i in pick(9):
            take(d, "labels", uid, i, f"drought_labels_{YEARS[i]}")
        for i in pick(9):
            take(d, "spell", uid, i, f"dryspell_length_{YEARS[i]}")
        for i in pick(9):
            take(d, "onset", uid, i, f"monsoon_onset_{YEARS[i]}")
        rows[uid] = inputs.watershed(w, c, d, k)
    lists = {}
    for p in new["crop"]:
        dates = sorted(k for k in p if k != "uid")
        for k in rng.sample(dates, rng.choice([1, 20, 150, len(dates) - 3, len(dates)])):
            p[k] = None
        lists[p["uid"]] = [inputs.whole(p[k], 10**6) for k in dates]
    return new, rows, lists, absent


def report(what, out, worst, notes):
    for o in out[:8]:
        print("   ", *o)
    say(not out, f"{what}: {len(out)} differences without an explanation")
    print("   largest difference within the bounds:", ", ".join(f"{k} {v:.2g}" for k, v in worst.items() if v > 1e-12))
    print("   watersheds where the project and the rule differ:", ", ".join(f"{k} {v}" for k, v in sorted(notes.items())) or "none")


if __name__ == "__main__":
    files = {k: second.from_text((data / f"{k}.txt").read_text()) for k in ("crop", "tree")}
    names = json.loads((data / "names.json").read_text())["names"]
    crop, tree = ({u: w for u, (w, _) in zip(names, files[k])} for k in ("crop", "tree"))

    rng = random.Random(3)
    some = [random_series(rng) for _ in range(SERIES)]
    out = against_library(some)
    for o in out[:5]:
        print("   ", *o)
    kinds = Counter(second.trend(x) for x in some)
    ties = sum(len(set(second.present(x))) < len(second.present(x)) for x in some)
    say(not out, f"library {pymannkendall.__version__}, {SERIES} random series ({ties} with ties, {sum(M in x for x in some)} with gaps, {kinds[1]} increasing, "
        f"{kinds[-1]} decreasing, {kinds[M]} too short): {len(out)} other answers")
    listed = []
    for u, w in crop.items():
        if second.present(w["rain"]):
            listed += [w[k] for k in ("rain", "kharif", "runoff", "storage", "intensity", "one", "two", "three", "spell")]
            listed += [w["intensity"][:6], second.running_total(w["storage"])]
        listed += [t for k in (crop, tree) if k[u]["ndvi"] for t in (k[u]["ndvi"], second.yearly_ndvi(9, k[u]["ndvi"], k[u]["season"], 20))]
    out = against_library(listed)
    say(not out, f"library, {len(listed)} series of the published layers: {len(out)} other answers")
    unrounded = 0
    raw = {k: [f["properties"] for f in json.loads((layers / n).read_text())["features"]] for k, n in inputs.FILES.items()}
    for kind, rows in (("crop", crop), ("tree", tree)):
        for p in raw[kind]:
            x = [v for k, v in sorted(p.items()) if k != "uid"]
            unrounded += WORD[pymannkendall.original_test(x).trend] != second.trend(rows[p["uid"]]["ndvi"])
    say(not unrounded, f"library on the NDVI as published, without rounding, {len(raw['crop']) + len(raw['tree'])} series: {unrounded} other answers")

    raw["fortnight"] = [f["properties"] for f in json.loads(raw_fortnight.read_text())["features"]]
    for k in ("water", "crops", "drought", "fortnight"):
        raw[k].sort(key=lambda p: p["uid"])
    have = [u for u in names if second.present(crop[u]["rain"])]
    assert [p["uid"] for p in raw["fortnight"]] == have
    kharif = [crop[u]["kharif"] for u in have]
    with tempfile.TemporaryDirectory(dir=data) as folder:
        project = Project(folder)
        got, notes = project.run(raw), Counter()
        assert not isinstance(got, str), got
        out, worst = compare({u: crop[u] for u in have}, got, set(), notes)
        for kind, rows in (("crop", crop), ("tree", tree)):
            o, m = ndvi(got, kind, {u: w["ndvi"] for u, w in rows.items() if w["ndvi"]}, notes)
            out, worst = out + o, worst + m
        report(f"the project on the published layers, {len(have)} watersheds", out, worst, notes)

        rng, out, worst, notes = random.Random(11), [], Counter(), Counter()
        for turn in range(ROUNDS):
            new, rows, lists, absent = gaps(raw, kharif, rng)
            got = project.run(new, report=turn == 0)
            if isinstance(got, str):
                say(False, f"the project stopped on made-up gaps: {got}")
                continue
            o, m = compare(rows, got, absent, notes, reports=turn == 0)
            o2, m2 = ndvi(got, "crop", lists, notes)
            out, worst = out + o + o2, worst | m | m2
        report(f"the project with years taken out, {ROUNDS * len(have)} watersheds", out, worst, notes)

        few = {k: raw[k][:3] for k in ("water", "crops", "drought", "fortnight")}
        for left in (0, 1, 2):
            new = copy.deepcopy(few)
            for y in YEARS[left:]:
                new["water"][1].pop(f"{y}_{y + 1}", None)
            if left == 0:       # a year that is there and has no figures
                new["water"][1]["2017_2018"] = json.dumps(dict.fromkeys(("Precipitation", "RunOff", "ET", "DeltaG", "G")))
            got = project.run(new, report=False)
            stops = isinstance(got, str) and "division by zero" in got
            say(stops == (left < 2), f"one of 3 watersheds has {left} years of rain: " + (f"no file at all, \"{got}\"" if stops else "the file is written"))
        late = project.run(few, last_season=2025, report=False)
        uid = few["water"][0]["uid"]
        early = project.run(few, report=False)
        print(f"kharif share of {uid} with seasons to 2024-25: {early[uid]['kharif_annual_rainfall_ratio']}, to 2025-26: {late[uid]['kharif_annual_rainfall_ratio']}, "
              f"the rule: {second.indicators(crop[uid])['kharif_share'] / 1e4}")

    results = lambda rows, **a: [second.indicators(w, a) for u, w in rows.items() if u in have or w["ndvi"]]
    trends = lambda rows, key, **a: Counter(r[key] for r in results(rows, **a) if r[key] != M)
    differ = lambda a, b, *keys: sum(any(x[k] != y[k] for k in keys) for x, y in zip(a, b))
    base = results(crop)
    figures = [
        ("NDVI of crops, by 0", trends(crop, "ndvi_trend"), {1: 110, 0: 4}),
        ("NDVI of crops, by 1", trends(crop, "ndvi_trend", by=1), {1: 17, 0: 97}),
        ("NDVI of trees, by 0", trends(tree, "ndvi_trend"), {1: 112, 0: 2}),
        ("NDVI of trees, by 1", trends(tree, "ndvi_trend", by=1), {1: 14, 0: 100}),
        ("groundwater, level 0", trends(crop, "ground_trend"), {0: 114}),
        ("groundwater, level 1", trends(crop, "ground_trend", level=1), {-1: 45, 1: 1, 0: 68}),
        ("another trend of cropping with drop 0", differ(base, results(crop, drop=0), "intensity_trend"), 2),
        ("fewer weeks of drought with peak 1", differ(base, results(crop, peak=1), "drought_weeks"), 12),
        ("largest difference in weeks", max(a["drought_weeks"] - b["drought_weeks"] for a, b in zip(base, results(crop, peak=1))), 5),
        ("two equal years of intensity after the workbook", sum(len(set(two_decimals(crop[u]["intensity"], 10_000))) < 9 for u in have), 40),
    ]
    for name, value, claimed in figures:
        say(value == claimed, f"{name}: {dict(value) if isinstance(value, Counter) else value}" + ("" if value == claimed else f", the rule says {claimed}"))
    r = second.indicators(crop["3_3360"], {"by": 1})
    say((r["ndvi_trend"], r["ndvi_slope"]) == (0, 867_125), "example 15, NDVI of 3_3360 by yearly means")
    print(f"{len(bad)} things not explained")
    sys.exit(bool(bad))

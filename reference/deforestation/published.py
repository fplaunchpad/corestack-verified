"""Compares second.py with CoRE Stack's own functions, run from the checkout (see project.py).

usage: published.py OUT           OUT is the folder that inputs.py filled
       published.py --made-up     only the made-up lists, fewer of them, for breaks.py

CoRE Stack publishes no layer of this calculation, so its functions are run here: on the maps of the
district for both sets of years, on the later years with six divisions, and on made-up lists of
pixels. gap is 2 and ahead is 1, which is closest to what the code does.

The known faults of the project are written here from their description, each as a change of one step
of the rule:

    202  a class from 25 to 29 is read again as a distance, and classified once more
    984  the last bin of the threshold takes its upper end, there is no bin when all distances are
         equal, and the shares of the bins are added in floating point
    237  a region without a rate gets that of the next region in the order of class and division
    983  the scaling is repeated at most four times, and no map is written after the fourth
    nan  when no pixel that can lose forest has a rate above 0, the map has no numbers (this has no
         issue; faults.md, 5)

The rule with all five changes must give what the code gives, everywhere. So a difference between the
rule and the code that is not one of these ends this program with an error. Each change is made only
where the fault can matter, so it cannot hide a mistake of second.py elsewhere. For every difference the
program looks for the faults without which it is not explained.
"""
import collections
import itertools
import json
import math
import os
import pathlib
import random
import shutil
import sys
import tempfile
from fractions import Fraction

import numpy as np
import pandas as pd
import rasterio
from rasterio.transform import Affine

import cases
import inputs
import project
import second

P = second.P
FAULTS = ("202", "984", "237", "983", "nan")
STAGES = {"test": ((1, 2), 2), "application": ((1, 3), 3)}


def expect(ok, what):
    if not ok:
        sys.exit(f"published: {what}")


# --- the faults, and the rule with some of them ---------------------------------------------------

def threshold_984(d):
    """None where the code stops with an error."""
    d = np.asarray(d)
    if not len(d) or d.min() == d.max():
        return None
    low = int(d.min())
    bins = math.ceil((int(d.max()) - low) / 25)
    counts = np.bincount(np.minimum((d - low) // 25, bins - 1), minlength=bins).tolist()
    share = 0.0
    for k, c in enumerate(counts):
        share += c / len(d)
        if share >= 0.995:
            return low + 25 * k + 12
    raise AssertionError("shares do not add up")


def meets_984(d):
    """Only then can the fault matter: the largest distance is where a bin ends, or a share is 99.5% exactly."""
    d = np.asarray(d)
    if not len(d) or (d.max() - d.min()) % 25 == 0:
        return True
    return (1000 * np.cumsum(np.bincount((d - d.min()) // 25)) == 995 * len(d)).any()


def meets_983(regions, total):
    """Only then can the fault matter: in proportion to the rates alone, a pixel would get P or more."""
    return any(total * l >= P * a * sum(n * Fraction(k, b) for n, k, b in regions) for _, l, a in regions)


def classes_202(d, n):
    turned = list(range(31))
    for c in range(25, 31):
        while turned[c] < 30 and second.class_of(turned[c], n) > turned[c]:
            turned[c] = second.class_of(turned[c], n)
    return np.array(turned)[second.classes(d, n)]


def rate_237(region, table):
    later = [r for r in sorted(table) if r >= region]
    return (later[0][0], *table[later[0]]) if later else None


def spread_983(regions, total):
    """At most four times: scale by what is missing, and cut at P."""
    n = np.array([r[0] for r in regions], float)
    q = P * np.array([r[1] / r[2] for r in regions])
    ratio, passes = total / (n * q).sum(), 0
    while ratio > 1.00001:
        if passes == 4:
            return None
        q = np.minimum(P, q * ratio)
        ratio, passes = total / (n * q).sum(), passes + 1
    return None if passes == 4 else np.minimum(P, q * ratio).tolist()


def model(px, years, faults):
    """The rule with some of the faults, gap 2 and ahead 1: N, and for each stage its table, its regions
    and the map (mm2 for each pixel, None when there is none)."""
    d1, gone = px["d1"], second.losses(px, 1, 3)[1]
    n = (threshold_984 if "984" in faults and meets_984(d1[gone]) else second.threshold)(d1[gone])
    if n is None:
        return {"N": None}
    sort = classes_202 if "202" in faults else second.classes
    out = {"N": n}
    for name, (period, start) in STAGES.items():
        table = second.fitted(sort(d1, n), px["division"], *second.losses(px, *period))
        can = px["inside"] & (px[f"s{start}"] == 1)
        key = sort(px[f"d{start}"], n) * 1000 + px["division"]
        ids, count = np.unique(key[can], return_counts=True)
        regions = [((int(k) // 1000, int(k) % 1000), int(c)) for k, c in zip(ids, count)]
        total = (P * int(second.losses(px, 2, 3)[1].sum()) if name == "test"
                 else P * int(gone.sum()) // (years[2] - years[0]))
        rates = [rate_237(r, table) if "237" in faults else second.rate(r, table, 2) for r, _ in regions]
        density = None
        if None not in rates:
            parts = [(c, l, a) for (_, c), (_, l, a) in zip(regions, rates)]
            if not any(l for _, l, _ in parts):
                density = [math.nan if "nan" in faults else 0] * len(parts) if "nan" in faults or not total else None
            else:
                density = (spread_983 if "983" in faults and meets_983(parts, total) else second.spread)(parts, total)
        chart = None
        if density is not None:
            empty = "nan" in faults and not any(r[1] for r in rates)
            chart = np.full(len(d1), math.nan if empty else 0.0)
            if not empty:
                look = np.zeros(31_000)
                look[ids] = density
                chart[can] = look[key[can]]
        out[name] = {"table": [(*r, *v) for r, v in table.items()], "regions": [(*r, c) for r, c in regions], "map": chart}
    return out


def rule(px, years):
    """What second.py gives, in the form of `model`. Pixels outside have 0, as in the code."""
    r = second.calculate({**px, "inside": px["inside"].astype(np.int64)}, years, 2, 1)
    expect(r["status"] in (0, 2), f"refused: {r.get('reason')}")
    if r["status"]:
        return {"N": None}
    return {"N": r["N"], **{s: {"table": r[s]["table"], "regions": r[s]["regions"],
                                "map": np.maximum(r[s]["pixels"], 0) if r[s]["status"] == 0 else None} for s in STAGES}}


def differences(a, b):
    """The parts in which two results differ. Maps may differ by single precision and one mm2."""
    if a["N"] != b["N"]:
        return {"N"}
    out = set()
    if a["N"] is None:
        return out
    for s in STAGES:
        for k in ("table", "regions"):
            if a[s][k] != b[s][k]:
                out.add(f"{s} {k}")
        u, v = a[s]["map"], b[s]["map"]
        if (u is None) != (v is None) or (u is not None and not np.allclose(u, v, rtol=3e-7, atol=2, equal_nan=True)):
            out.add(f"{s} map")
    return out


# --- the code -------------------------------------------------------------------------------------

def band(path):
    with rasterio.open(path) as r:
        return r.read(1)


def read_code(folder, maps, px):
    """What the run left in its folder, in the form of `model`."""
    out = {"N": maps.nrt}
    if maps.nrt is None:
        return out
    files = {"test": ("CAL", "Prediction_Modeling_Region_CNF", "Adjucted_Density_Map_CNF"),
             "application": ("HRP", "Prediction_Modeling_Region_VP", "Adjucted_Density_Map_VP")}
    for s, (table, region, density) in files.items():
        t = pd.read_csv(folder / f"Relative_Frequency_Table_{table}.csv").astype(float)
        ids, count = np.unique(band(folder / f"Acre_{region}.tif"), return_counts=True)
        path = folder / f"Acre_{density}.tif"
        out[s] = {"table": [(int(i) // 1000, int(i) % 1000, int(l), int(a)) for i, l, a, _ in t.to_numpy()],
                  "regions": [(int(i) // 1000, int(i) % 1000, int(c)) for i, c in zip(ids, count) if i],
                  "map": band(path).ravel().astype(float) * 1e10 if path.exists() else None}
    return out


def run_stages(maps):
    """The steps of run_udefarp. One that stops with an error leaves no map, and the next goes on."""
    errors = []
    for step in ("testing_stage_fitting_phase_CAL", "testing_stage_prediction_phase_cnf",
                 "application_stage_fitting_phase_HRP", "application_stage_prediction_phase_VP"):
        try:
            with project.quiet():
                os.chdir(maps.working_directory)                  # the first step does this for the others
                getattr(maps, step)()
        except (ValueError, IndexError) as e:
            errors.append(f"{step}: {type(e).__name__}: {e}")
            if maps.nrt is None:
                break
    return errors


def on_a_list(px, years):
    """The code on a list of pixels, given as a map of one row."""
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t).resolve()
        with project.quiet():
            maps = project.RiskMaps(str(t), str(t), *years, "", "made")
        def write(name, a, kind):
            with rasterio.open(t / name, "w", driver="GTiff", height=1, width=len(a), count=1, dtype=kind,
                               crs="EPSG:6933", transform=Affine(25, 0, 0, 0, -25, 0)) as w:
                w.write(np.asarray(a).astype(kind)[None, :], 1)
        write("made_jurisdiction_mask.tif", px["inside"], "uint8")
        write("made_districts.tif", px["division"], "int16")
        names = []
        for k, y in enumerate(years, 1):
            write(f"made_{y}.tif", px[f"s{k}"], "uint8")
            write(f"forest_edge_distance_{y}.tif", px[f"d{k}"], "int32")
            names.append(str(t / f"made_{y}.tif"))
        with project.quiet():
            for a, b, to in ((0, 1, maps.deforestation_cal), (0, 2, maps.deforestation_hrp), (1, 2, maps.deforestation_cnf)):
                maps.gee_manager.generate_deforestation_map(names[a], names[b], to)
        errors = run_stages(maps)
        return read_code(t, maps, px), errors


# --- the comparison -------------------------------------------------------------------------------

def explain(px, years, code, name):
    """The differences, and the smallest sets of faults that explain all of them."""
    plain = rule(px, years)
    expect(not differences(model(px, years, ()), plain), f"{name}: the model without faults is not the rule")
    found = differences(plain, code)
    left = differences(model(px, years, FAULTS), code)
    expect(not left, f"{name}: {sorted(left)} differ, and the known faults do not explain it")
    if not found:
        return found, ()
    for size in range(1, len(FAULTS) + 1):
        for some in itertools.combinations(FAULTS, size):
            if not differences(model(px, years, some), code):
                return found, some


def elsewhere(a, b):
    """Hectares that lie in other pixels."""
    return np.abs(a - b).sum() / 2 / 1e10


def district(out, years, divisions=None):
    given, folder = out / "given", out / (f"run_{years[0]}" + ("_divisions" if divisions is not None else ""))
    shutil.rmtree(folder, ignore_errors=True)
    (folder / "base").mkdir(parents=True)
    for name, source in [(f"made_{y}", f"forest_{y}") for y in years] + [("made_jurisdiction_mask", "district"),
                                                                       ("made_districts", "district")]:
        (folder / "base" / f"{name}.tif").symlink_to((given / f"{source}.tif").resolve())
    with project.quiet():
        maps = project.RiskMaps(str((folder / "base").resolve()), str(folder.resolve()), *years, "", "made")
        maps.prepare_data()
        maps.final_check()
    raw, *_ = next(second.read_cases(out / f"{years[0]}.txt"))
    if divisions is not None:
        raw = {**raw, "division": divisions}
        with rasterio.open(maps.administrative_divisions) as r:
            profile = r.profile
        with rasterio.open(maps.administrative_divisions, "w", **profile) as w:
            w.write(divisions.reshape(profile["height"], -1).astype("uint8"), 1)
    label = f"{years[0]}, {years[1]}, {years[2]}" + (", six divisions" if divisions is not None else "")
    px, *_ = second.checked(raw, years, 2, 1)
    expect((band(maps.jurisdiction_mask).ravel() == px["inside"]).all(), f"{label}: district")
    expect((band(maps.administrative_divisions).ravel() == raw["division"]).all(), f"{label}: divisions")
    for k, y in enumerate(years, 1):
        expect((band(folder / f"made_{y}.tif").ravel() == raw[f"s{k}"]).all(), f"{label}: forest {y}")
        expect((band(folder / f"forest_edge_distance_{y}.tif").ravel() == raw[f"d{k}"]).all(), f"{label}: distance {y}")
    for (a, b), path in (((1, 2), maps.deforestation_cal), ((1, 3), maps.deforestation_hrp), ((2, 3), maps.deforestation_cnf)):
        expect((band(path).ravel() == second.losses(px, a, b)[1]).all(), f"{label}: losses {a} to {b}")
    expect(not run_stages(maps), f"{label}: the code stopped")
    code = read_code(folder, maps, px)
    found, why = explain(px, years, code, label)
    mine = rule(px, years)
    print(f"{label}: district, forest, distances and losses equal in {len(raw['inside'])} pixels; N = {code['N']}")
    for s, start in (("test", 2), ("application", 3)):
        names = {"test": "Vulnerability_Map_CNF.tif", "application": "Acre_Vulnerability_VP.tif"}
        other = int((band(folder / names[s]).ravel() != np.where(px["inside"], second.classes(px[f"d{start}"], mine["N"]), 0)).sum())
        a, b = mine[s]["map"], code[s]["map"]
        print(f"  {s}: {other} pixels in another class; {b.sum() / 1e10:.5f} ha, rule {a.sum() / 1e10:.5f} ha, "
              f"{elsewhere(a, b):.1f} ha elsewhere; largest difference {np.abs(a - b).max() / 1e10:.2e} ha")
    print(f"  {'no difference' if not found else 'differs in ' + ', '.join(sorted(found)) + ': explained by ' + ' and '.join(why)}")

    # the project's own check of the areas
    with project.quiet():
        project.estimate("made", *years, str(folder), str(folder))
    row = pd.read_csv(folder / "deforestation_area_estimates.csv").iloc[0]
    seen = P * int(second.losses(px, 2, 3)[1].sum()) / 1e10
    can = px["inside"] & (px["s2"] == 1)
    wrong, right = code["application"]["map"][can].sum() / 1e10, code["test"]["map"][can].sum() / 1e10
    expect(math.isclose(row.ground_truth_deforestation_area_ha, seen, rel_tol=1e-6)
           and math.isclose(row.predicted_deforestation_area_ha, wrong, rel_tol=1e-4)
           and math.isclose(right, seen, rel_tol=1e-5), f"{label}: the check of the areas")
    print(f"  area check: predicted {row.predicted_deforestation_area_ha:.0f} ha, seen {seen:.0f} ha. It reads the map of the "
          f"application (202); that of the test has {right:.0f} ha")
    return found, why


def plain_case(rng):
    """Distances and losses that meet few of the faults: many pixels, every distance lost now and then, and
    none at the end of a bin. When little is left near the edge, pixels get full."""
    far = (25, 43, 66, 94, 133)
    divisions = rng.choice(((1,), (1, 2), (0, 7, 999)))
    risk = sorted((rng.uniform(.05, .6) for _ in far), reverse=True)
    late = rng.choice((.5, 1, 1, 1.6))                          # more or less loss in the second period
    stays = rng.choice((1, 1, 1, .3))                           # near the edge, how often a forest pixel exists
    px = {k: [] for k in second.NAMES}
    for _ in range(rng.choice((150, 400, 800))):
        k = rng.randrange(5)
        s1 = int(k > 1 or rng.random() < stays)
        s2 = int(rng.random() > risk[k]) if s1 else int(rng.random() < .2)
        s3 = int(rng.random() > min(1, risk[k] * late)) if s2 else int(rng.random() < .1)
        move = min(4, max(0, k + rng.choice((-1, 0, 0, 0, 1))))
        row = (1, rng.choice(divisions), s1, s2, s3, far[k] * s1, far[move] * s2, far[move] * s3)
        for name, v in zip(second.NAMES, row):
            px[name].append(v)
    return px, rng.choice(((2005, 2010, 2015), (2000, 2001, 2002)))


def no_numbers():
    """The application, too, can give a map without numbers: losses at 25 and 55 m, and all the forest that is
    left at 1,000 m, where none was lost."""
    rows = [(1, 1, 1, 1, 0, 25, 25, 0), (1, 1, 1, 0, 0, 55, 0, 0), (1, 1, 1, 1, 1, 1000, 1000, 1000)]
    raw = {k: np.array([*v, 0]) for k, v in zip(second.NAMES, zip(*rows))}
    code, _ = on_a_list(raw, (2005, 2010, 2015))
    mine = second.calculate(raw, (2005, 2010, 2015), 2, 1)["application"]
    expect(np.isnan(code["application"]["map"]).all() and mine["status"] == 4, "the map without numbers")
    print("no rate above 0 in the application: the code writes a map of NaN, the rule refuses (4)")


def made_up(count):
    rng = random.Random(202)
    tally, both, errors = collections.Counter(), collections.Counter(), collections.Counter()
    todo = [(c, y) for c, y, *_ in cases.chosen() if -1 not in c["s1"] + c["s2"] + c["s3"]]
    todo += [(c, y) for c, y, *_ in (cases.random_case(rng, unknown=False) for _ in range(count // 2))]
    todo += [plain_case(rng) for _ in range(count - count // 2)]
    for number, (raw, years) in enumerate(todo):
        raw = {k: np.array(list(v) + [0]) for k, v in raw.items()}      # one pixel outside: the code wants both values
        px, *_ = second.checked(raw, years, 2, 1)
        code, stops = on_a_list(raw, years)
        found, why = explain(px, years, code, f"made-up {number}")
        if code["N"] is None and rule(px, years)["N"] is None:
            tally["no threshold on both sides"] += 1
        elif not found:
            tally["equal"] += 1
            clean = rule(px, years)
            both["several divisions"] += len({r[1] for r in clean["application"]["regions"]}) > 1
            both["a map on both sides"] += clean["application"]["map"] is not None
            both["a stage without a map on both sides"] += any(clean[s]["map"] is None for s in STAGES)
        else:
            tally[" and ".join(why)] += 1
        for e in stops:
            errors[e.split(":")[1].strip()] += 1
    print(f"made-up: {len(todo)} lists of pixels, every difference explained")
    for k, v in tally.most_common():
        print(f"  {v:5} {k if k in ('equal', 'no threshold on both sides') else 'explained by ' + k}")
    print("  among the equal: " + ", ".join(f"{k} {v}" for k, v in both.items()))
    print("  the code stopped with: " + ", ".join(f"{k} {v}" for k, v in errors.items()))
    for f in FAULTS:
        expect(any(f in k for k in tally), f"fault {f} was never needed")
    if count >= 600:
        expect(all(tally[f] for f in FAULTS), "a fault was never needed alone")
        expect(min(both.values()) > 5, "too few equal results")


def main(out):
    no_numbers()
    if out == "--made-up":
        return made_up(100)
    out = pathlib.Path(out)
    made_up(600)
    first = district(out, (2005, 2010, 2015))
    expect(first == ({"test table", "test regions", "test map", "application table", "application regions",
                      "application map"}, ("202",)), f"2005: {first}")
    expect(district(out, (2010, 2015, 2020)) == (set(), ()), "2010: a difference")
    grid = json.loads((out / "grid.json").read_text())
    raw, *_ = next(second.read_cases(out / "2010.txt"))
    square = {k: v.reshape(grid["rows"], grid["columns"]) for k, v in raw.items()}
    parts = np.broadcast_to(inputs.altered(square)["division"], square["inside"].shape) * square["inside"]
    district(out, (2010, 2015, 2020), parts.ravel())
    print("published: every difference is explained")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: published.py OUT | --made-up")
    main(sys.argv[1])

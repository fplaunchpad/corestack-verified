"""Checks the files of inputs.py against the raw layers, without code of inputs.py or second.py.

usage: check_inputs.py LAYERS RAW_FORTNIGHT.json OUT_DIR

It reads the numbers of the text files one by one, and the layers with floating point. Each number has
to be within half a unit of the published one. RAW_FORTNIGHT.json is the published layer of 14-day
periods, from which published_fortnight.bin was made. Each period there was rounded to a thousandth
of a mm, so a sum of nine may be 4.5 off.
"""
import glob, json, sys

folder, raw, out = sys.argv[1:4]
MISSING, ARGS = -10**12, [1, 3, 384145882, 0, 5, 0, 0, 0, 20]
YEARS = [str(y) for y in range(2017, 2026)]


def layer(word):
    path, = glob.glob(f"{glob.escape(folder)}/*{word}.json")
    return {f["properties"]["uid"]: f["properties"] for f in json.load(open(path))["features"]}


water, crops, dry = layer("deltaG_well_depth*"), layer("_intensity"), layer("_drought")
fortnight = {f["properties"]["uid"]: f["properties"] for f in json.load(open(raw))["features"]}
listed = json.load(open(f"{out}/names.json"))
assert listed["years"] == [int(y) for y in YEARS]
wrong, count, widest = [], {}, 0


def same(what, uid, got, expected, half=0.5):
    """Numbers against published ones, None for a missing one."""
    global widest
    count[what] = count.get(what, 0) + len(expected)
    if len(got) != len(expected):
        return wrong.append((what, uid, "length", len(got), len(expected)))
    for g, e in zip(got, expected):
        if e is None or g == MISSING:
            good = e is None and g == MISSING
        else:
            good = abs(g - e) <= half + 1e-9 * abs(e)
            if what == "kharif":
                widest = max(widest, abs(g - e))
        if not good:
            wrong.append((what, uid, g, e))


for kind in ("crop", "tree"):
    ndvi = layer(f"_{kind}")
    assert sorted(set(water) | set(ndvi)) == sorted(listed["names"]), "names"
    numbers = [int(t) for t in open(f"{out}/{kind}.txt").read().split()]
    at = 0

    def take(n):
        global at
        at += n
        return numbers[at - n:at]

    def some():
        return take(take(1)[0])

    assert take(1) == [len(listed["names"])]
    for uid in listed["names"]:
        w, c, d, v = water.get(uid), crops.get(uid), dry.get(uid), ndvi.get(uid)
        same("arguments", uid, take(9), ARGS, 0)
        same("n", uid, take(1), [9], 0)
        year = [json.loads(w[f"{y}_{int(y) + 1}"]) if w and f"{y}_{int(y) + 1}" in w else {} for y in YEARS]
        of = lambda key, unit: [y[key] * unit if key in y else None for y in year]
        area = lambda key, unit: [c[f"{key}_{y}"] * unit if c else None for y in YEARS]
        same("rain", uid, some(), of("Precipitation", 1e3))
        rain = None
        if uid in fortnight:
            rain = {k: json.loads(p)["Precipitation"] for k, p in fortnight[uid].items() if k[:2] == "20"}
            rain = [sum(p for k, p in rain.items() if k[:4] == y and k[5:7] in ("07", "08", "09", "10")) * 1e3 for y in YEARS]
        same("kharif", uid, some(), rain or [None] * 9, 4.5)
        same("runoff", uid, some(), of("RunOff", 1e3))
        same("storage", uid, some(), of("DeltaG", 1e3))
        same("intensity", uid, some(), area("cropping_intensity", 1e4))
        for key in ("single", "doubly", "triply"):
            same("cropped areas", uid, some(), area(f"{key}_cropped_area", 1e8))
        same("farmland", uid, take(1), [c["total_cropable_area_ever_hydroyear_2017_2025"] * 1e8 if c else None])
        same("n", uid, take(1), [9], 0)
        for y in YEARS:
            text = d[f"drought_labels_{y}"] if d else "[]"
            got = some()
            same("labels", uid, got, [int(t) for t in text.strip("[]").split(",") if t.strip()], 0)
            if d:       # the layer also has the number of weeks of each class
                weeks = [d[f"number_of_weeks_in_{k}_drought_{y}"] for k in ("no", "mild", "moderate", "severe")]
                same("weeks of a class", uid, [got.count(k) for k in range(4)], weeks, 0)
        same("spell", uid, some(), [d[f"dryspell_length_{y}"] if d else None for y in YEARS], 0)
        onset = [d[f"monsoon_onset_{y}"] if d else None for y in YEARS]
        assert all(o is None or o[:5] == f"{y}-" for y, o in zip(YEARS, onset))
        same("onset", uid, some(), [o and int(o.split("-")[1]) * 100 + int(o.split("-")[2]) for o in onset], 0)
        dates = sorted(k for k in v or {} if k != "uid")
        same("NDVI", uid, some(), [v[k] * 1e6 for k in dates])
        # A date belongs to the year that began on the last 1 July.
        same("year of a date", uid, some(), [sum(k >= f"{y}-07-01" for y in YEARS) for k in dates], 0)
    assert at == len(numbers), "numbers are left over"

print(", ".join(f"{k} {n}" for k, n in count.items()))
print(f"kharif: at most {widest:.2f} thousandths of a mm from the sum of the unrounded periods")
for w in wrong[:10]:
    print("WRONG", *w)
print(f"{sum(count.values())} numbers compared, {len(wrong)} wrong")
sys.exit(bool(wrong))

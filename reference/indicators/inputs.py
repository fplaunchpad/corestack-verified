"""Makes the real inputs of Chintamani for pipeline B, in the format of second.py.

usage: inputs.py LAYERS FORTNIGHT.bin OUT_DIR

LAYERS is the folder with the published layers that experiments/pipelines/B/boundary.md names.
FORTNIGHT.bin is published_fortnight.bin of reference/inputs: 114 watersheds in the order of their
names, 234 periods of 14 days from 1 July 2017, 5 figures in thousandths of a mm, the first is rain.

OUT_DIR/crop.txt    the watersheds with the NDVI of crops
OUT_DIR/tree.txt    the same with the NDVI of trees
OUT_DIR/names.json  the names in the order of both files, and the years

n is 9, for 2017-18 to 2025-26. The layer of the water balance has 8 years, so the last year of rain,
runoff and storage is missing. Rain of kharif is the sum over the periods whose first day is in July
to October. The six watersheds without NDVI have no dates. The six that are only in the NDVI layers
come last, with everything else missing. The arguments are those of the code.
"""
import array, datetime as dt, json, pathlib, sys
from decimal import Decimal
import second
from second import M

YEARS = range(2017, 2026)
FILES = {"water": "mws_layers.deltaG_well_depth_chik_ballapur_chintamani.json",
         "crops": "crop_intensity.chik_ballapur_chintamani_intensity.json",
         "drought": "drought.chik_ballapur_chintamani_drought.json",
         "crop": "ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_crop.json",
         "tree": "ndvi_timeseries.ndvi_timeseries_chik_ballapur_chintamani_tree.json"}
HA, MM, SHARE, NDVI = 10**8, 1000, 10_000, 10**6     # cm2 in a hectare, and parts of the other units


def layer(folder, name):
    text = (pathlib.Path(folder) / FILES[name]).read_text()
    rows = [f["properties"] for f in json.loads(text, parse_float=Decimal)["features"]]
    out = {r["uid"]: r for r in rows}
    assert len(out) == len(rows)
    return out


def whole(value, unit):
    """A published number in whole units, a half up."""
    if value is None:
        return M
    return int((Decimal(value) * unit + Decimal("0.5")).to_integral_value("ROUND_FLOOR"))


def year_of(date):
    """The number of the year, from 1 July, that holds the date. 2017-18 is 1."""
    return date.year - YEARS[0] + (date.month >= 7)


def kharif_rain(path, watersheds):
    a = array.array("i", pathlib.Path(path).read_bytes())
    assert len(a) == watersheds * 234 * 5
    first = [dt.date(2017, 7, 1) + dt.timedelta(14 * p) for p in range(234)]
    out = []
    for w in range(watersheds):
        total = [0] * len(YEARS)
        for p, day in enumerate(first):
            if 7 <= day.month <= 10:
                total[year_of(day) - 1] += a[(w * 234 + p) * 5]
        out.append(total)
    return out


def watershed(water, crops, drought, kharif):
    w = {"n": len(YEARS), "kharif": kharif, "ndvi": [], "season": []}
    years = [json.loads(water.get(f"{y}_{y + 1}") or "{}", parse_float=Decimal) for y in YEARS]
    for name, key in (("rain", "Precipitation"), ("runoff", "RunOff"), ("storage", "DeltaG")):
        w[name] = [whole(y.get(key), MM) for y in years]
    w["intensity"] = [whole(crops.get(f"cropping_intensity_{y}"), SHARE) for y in YEARS]
    for name, key in (("one", "single"), ("two", "doubly"), ("three", "triply")):
        w[name] = [whole(crops.get(f"{key}_cropped_area_{y}"), HA) for y in YEARS]
    w["farmland"] = whole(crops.get("total_cropable_area_ever_hydroyear_2017_2025"), HA)
    w["labels"] = [json.loads(drought.get(f"drought_labels_{y}") or "[]") for y in YEARS]
    w["spell"] = [whole(drought.get(f"dryspell_length_{y}"), 1) for y in YEARS]
    onset = [drought.get(f"monsoon_onset_{y}") for y in YEARS]
    w["onset"] = [tuple(map(int, o.split("-")))[1:] if o else M for o in onset]
    return w


def make(folder, fortnight):
    """The watersheds for crops and for trees, and their names."""
    got = {k: layer(folder, k) for k in FILES}
    names = sorted(got["water"])
    assert names == sorted(got["crops"]) == sorted(got["drought"])
    assert sorted(got["crop"]) == sorted(got["tree"])
    rain = kharif_rain(fortnight, len(names))
    base = [watershed(got["water"][u], got["crops"][u], got["drought"][u], k) for u, k in zip(names, rain)]
    more = sorted(set(got["crop"]) - set(names))
    base += [second.empty(len(YEARS)) for _ in more]
    names += more
    out = {}
    for kind in ("crop", "tree"):
        out[kind] = []
        for u, w in zip(names, base):
            dates = sorted((dt.date.fromisoformat(k), v) for k, v in got[kind].get(u, {}).items() if k != "uid")
            out[kind].append({**w, "ndvi": [whole(v, NDVI) for _, v in dates],
                              "season": [year_of(d) for d, _ in dates]})
    return out, names


if __name__ == "__main__":
    folder, fortnight, out = sys.argv[1:4]
    got, names = make(folder, fortnight)
    out = pathlib.Path(out)
    out.mkdir(parents=True, exist_ok=True)
    for kind, rows in got.items():
        text = "".join(second.as_text(w, second.DEFAULTS) for w in rows)
        (out / f"{kind}.txt").write_text(f"{len(rows)}\n{text}")
    (out / "names.json").write_text(json.dumps({"names": names, "years": list(YEARS)}))
    print(f"{len(names)} watersheds, {len(YEARS)} years, files crop.txt and tree.txt in {out}")

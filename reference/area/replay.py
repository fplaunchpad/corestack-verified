"""Replay one CoRE Stack workbook regression. Use the pinned files or a full git clone."""
import argparse
import ast
import hashlib
import io
import json
import logging
import subprocess
import textwrap
import zipfile
from decimal import Decimal
from pathlib import Path
from fractions import Fraction

import pandas as pd

BEFORE = "d156599c514b7a0bb5664892b27808e18dcf0847"
FIX = "44ee50a961cd4f82e320982c315db1375b4d8c7b"
DEC = "d5cdc25d74709680d4616a6344f4fd75a90a5520"
DIGEST = {
    BEFORE: "d8a3170b51920cddd85f9860d224275a3a07ba1f27eacba3eacd35a1ba80cd28",
    FIX: "66717e4a4bad6d01bf75fecf26bf9594e0d6738fc45ff3e3ceaef2e5f2a3929d",
    DEC: "38cb35b62c85d54b2a6e50d7cfadf23d21db62477dc88d1dc895ac6118185a8a",
}
BH = "docs/challenges/core_stack_innovation_2025/data/cropping_Gujarat_Bhavnagar_Bhavnagar.geojson"


def verified(data, expected):
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError("Input differs from pinned bytes")
    return data


def fetch(backend, rev, path, expected):
    if not (backend / ".git").exists():
        filename = {"stats_generator/utils.py": rev + ".py", BH: "bhavnagar.json",
                    "stats_generator/mws_indicators.py": "mws_indicators.py"}[path]
        src = backend / filename
        data = src.read_bytes()
    else:
        data = subprocess.check_output(["git", "-C", backend, "show", rev + ":" + path])
    return verified(data, expected)


def writer(backend, rev):
    data = fetch(backend, rev, "stats_generator/utils.py", DIGEST[rev])
    fn, = [f for f in ast.parse(data).body if isinstance(f, ast.FunctionDef)
           and f.name == "create_excel_crop_inten"]
    scope = dict(pd=pd, logger=logging.getLogger("replay"),
                 EXCEL_SHEET_BY_KEY={"croppingintensity_annual":"croppingIntensity_annual"})
    exec(compile(ast.Module(body=[fn], type_ignores=[]), rev, "exec"), scope)
    return scope[fn.name]


def hundredths(n):
    x = Decimal(str(n)) * 100
    if not x.is_finite() or x < 0 or x != int(x):
        raise ValueError(f"Expected nonnegative two-decimal area, got {n}")
    return int(x)


def downstream(backend, frames):
    """Hold the December KYL calculation fixed and vary only the workbook."""
    path = "stats_generator/mws_indicators.py"
    raw = fetch(backend, DEC, path,
                "96dffa18bf3cfa508293a7596b42a7d9c4fdb4519ff4e9f1512c80bdc51b08bc")
    lines = raw.decode().splitlines()
    # The two reviewed blocks of generate_mws_data_for_kyl_filters.
    blocks = [compile(textwrap.dedent("\n".join(lines[a-1:b])), path, "exec")
              for a, b in [(380, 442), (1446, 1452)]]
    names = ["avg_single_cropped", "avg_double_cropped", "avg_triply_cropped",
             "lulc_crop_percent"]
    outputs = []
    for frame in frames:
        results = []
        for uid in frame.index:
            context = {"df_crp_intensity_mws_data": frame.loc[[uid]]}
            for block in blocks:
                exec(block, context)
            results.append([context[name] for name in names])
        outputs.append(pd.DataFrame(results, columns=names, index=frame.index))
    pd.testing.assert_frame_equal(outputs[1], outputs[2], check_exact=True)
    changed = (outputs[0] != outputs[1]).sum()
    print("Changes in December KYL calculations:", {k: int(n) for k, n in changed.items()})
    if "2_28284" in frame.index:
        print("2_28284 crop percent before and after:",
              outputs[0].loc["2_28284", "lulc_crop_percent"],
              outputs[1].loc["2_28284", "lulc_crop_percent"])


def fraction(value):
    if value is None:
        return "-"
    q = Fraction(str(value))
    return f"{q.numerator}/{q.denominator}"


def replay(place, data, end, backend, output, expected_uids):
    key = f"total_cropable_area_ever_hydroyear_2017_{end}"
    features = [f["properties"] for f in data["features"]]
    source = {p["uid"]: p[key] for p in features}
    assert len(source) == len(features) == expected_uids
    print(place, len(source), "UIDs,", sum("sum" in p for p in features), "with sum")
    runs = []
    for rev in DIGEST:
        out = io.BytesIO()
        with pd.ExcelWriter(out, engine="openpyxl") as book:
            writer(backend, rev)(data, None, book, 2017, end)
        frame = pd.read_excel(io.BytesIO(out.getvalue())).set_index("UID").sort_index()
        assert frame.index.is_unique and set(frame.index) == set(source)
        runs.append(frame)
        with (output / f"{place}-{rev[:7]}.areas").open("w") as f:
            for p in features:
                cell = hundredths(frame.loc[p["uid"], "sum_area_in_ha"])
                print(fraction(p.get(key)), fraction(p.get("sum")), cell, sep="\t", file=f)
        rejected = set()
        flagged = 0
        with (output / f"{place}-{rev[:7]}.tsv").open("w") as f:
            for uid, row in frame.iterrows():
                u = hundredths(row.sum_area_in_ha)
                for y in range(2017, end + 1):
                    a, b, c = (hundredths(row[f"{kind}_cropped_area_in_ha_{y}-{y+1}"])
                             for kind in ["single","doubly","triply"])
                    print(uid, y, a, b, c, u, sep="\t", file=f)
                    if a + b + c > u + 2:
                        rejected.add(uid)
                        flagged += 1
        mismatch = sum(abs(Decimal(str(row.sum_area_in_ha))-Decimal(str(source[uid]))) > Decimal("0.005")
                       for uid, row in frame.iterrows())
        affected = rev == BEFORE and place != "Bhavnagar"
        expected = expected_uids if affected else 0
        assert len(rejected) == mismatch == expected
        assert flagged == expected * (end - 2017 + 1)
        assert (frame.sum_area_in_ha == 0).sum() == expected
        print(rev[:7], "zero union:", int((frame.sum_area_in_ha == 0).sum()),
              "source mismatches:",mismatch,"bound failures (UIDs, years across UIDs):", len(rejected), flagged)
    pd.testing.assert_frame_equal(runs[1], runs[2], check_exact=True)
    print("Changed cells by column:", {k: int(n) for k, n in (runs[0] != runs[1]).sum().items() if n})
    intensities = runs[0].filter(like="cropping_intensity_unit_less")
    assert intensities.size == expected_uids * (end - 2017 + 1)
    pd.testing.assert_frame_equal(intensities, runs[2][intensities.columns], check_exact=True)
    print("Unchanged intensity cells:", intensities.size)
    downstream(backend, runs)


def test_missing(backend):
    """Construct two records with identical IDs, one missing and one explicit."""
    missing = {"uid": "example", "area_in_ha": 100}
    observed = dict(missing, sum=0, total_cropable_area_ever_hydroyear_2017_2017=0,
                    single_cropped_area_2017=0, single_kharif_cropped_area_2017=0,
                    single_non_kharif_cropped_area_2017=0, doubly_cropped_area_2017=0,
                    triply_cropped_area_2017=0, cropping_intensity_2017=0)
    write = writer(backend, DEC)
    frames = []
    for properties in (missing, observed):
        out = io.BytesIO()
        with pd.ExcelWriter(out, engine="openpyxl") as book:
            write({"features": [{"properties": properties}]}, None, book, 2017, 2017)
        frames.append(pd.read_excel(io.BytesIO(out.getvalue())))
    pd.testing.assert_frame_equal(*frames, check_exact=True)
    values = frames[0].drop(columns=["UID", "area_in_ha"])
    assert values.size == 7 and (values == 0).all().all()
    print("Synthetic December check: absent and explicit zeros produce identical rows.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("backend", type=Path, help="Backend Git checkout or pinned files directory")
    parser.add_argument("layer", type=Path, help="Pinned Chintamani JSON or input ZIP")
    parser.add_argument("output", type=Path, help="New directory for the nine TSV extracts")
    args = parser.parse_args()
    args.output.mkdir()
    bh = json.loads(fetch(args.backend, BEFORE, BH,
                    "3356a43f6ddea92f568fc35df24a6c077e45eae243008336884e109e2e1be5cf"))
    if zipfile.is_zipfile(args.layer):
        with zipfile.ZipFile(args.layer) as archive:
            raw = archive.read("watersheds.json")
    else:
        raw = args.layer.read_bytes()
    ch = json.loads(verified(raw, "d6b7dfb035779aab21ace9396b6736839f3f3ea5608db2f3fa305261cf10291b"))
    replay("Bhavnagar", bh, 2023, args.backend, args.output, 116)
    # Controlled ablation. Only remove the redundant square-metre field.
    for feat in bh["features"]:
        del feat["properties"]["sum"]
    replay("Bhavnagar_without_sum", bh, 2023, args.backend, args.output, 116)
    replay("Chintamani", ch, 2025, args.backend, args.output, 114)
    test_missing(args.backend)


if __name__ == "__main__":
    main()

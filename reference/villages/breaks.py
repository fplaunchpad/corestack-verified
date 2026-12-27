"""Puts one mistake into a copy of second.py or inputs.py and runs the tests
that have to catch it.

    python breaks.py [WORD]     (needs geopandas; about seven minutes)

With WORD, only the mistakes that have it in their name.  Two run at once.
The first entry has no mistake, and all tests have to pass on it."""
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / "native/build/villages-data"
S, I = "second.py", "inputs.py"
EX, CASES, PUB, CHECK = ("examples.py", "cases.py", "published.py",
                         "check_inputs.py")

# name, file, text, wrong text, the tests that must catch it
MISTAKES = [
    ("none", I, "", "", []),
    ("shares to the nearest", S, "else 10_000 * a // b",
     "else (10_000 * a + b // 2) // b", [EX, CASES, PUB]),
    ("a share of nobody is 0", S,
     "return -1 if a == -1 or b in (-1, 0) else",
     "return -1 if -1 in (a, b) else 0 if b == 0 else", [EX, CASES, PUB]),
    ("a tie of areas goes to the highest number", S,
     "(-p[1], p[0]))[0] if pairs", "(-p[1], -p[0]))[0] if pairs",
     [EX, CASES]),
    ("the row with the fewest people", S, "tuple(max(known, key",
     "tuple(min(known, key", [EX, CASES, PUB]),
    ("the last of two equal rows", S, "tuple(max(known, key",
     "tuple(max(known[::-1], key", [CASES]),
    ("a missing count is left out of a sum", S,
     "tuple(-1 if any(r[k] == -1 for r in rows)\n"
     "                 else sum(r[k] for r in rows)",
     "tuple(sum(max(r[k], 0) for r in rows)", [EX, CASES]),
    ("SC and ST: the sum of two rounded shares", S,
     "for c in (literate, sc, st, both))",
     "for c in (literate, sc, st)) + (-1 if both == -1 or not people else "
     "share(sc, people) + share(st, people),)", [EX, CASES, PUB]),
    ("rows without a village count", S, "        if v:\n", "        if 1:\n",
     [CASES]),
    ("a village with a gap takes part", S, "[-1 not in c for c in counts]",
     "[c[0] != -1 for c in counts]", [CASES]),
    ("the divisor is the area alone", S,
     "divisor = [max(s, sum(a for _, a in p))", "divisor = [max(s, 0)",
     [EX, CASES]),
    ("people divided by the watershed", S, "area // divisor[v - 1]",
     "area // areas[w - 1]", [EX, CASES]),
    ("whole villages for the home", S,
     'return 100 * count if r["home"][v - 1] == w else 0',
     "return 100 * count", [EX, CASES]),
    ("no gaps for a watershed without people", S, "gaps += 1", "gaps += some",
     [EX, CASES]),
    ("the last year is left out", S, '<= year <= d["last"]',
     '<= year < d["last"]', [EX, CASES, PUB]),
    ("an unknown category is always left out", S,
     'category == 0 and d["unknown"] == 2', "category == 0", [EX, CASES]),
    ("unknown not added to community assets", S,
     'column = 7 if category == 0 and d["unknown"] == 1 else category',
     "column = category", [CASES]),
    ("outside is asked before the year", S, "if year == -1:",
     "if not regions:\n            five[OUTSIDE] += 1\n"
     "        elif year == -1:", [CASES]),
    ("the last village of a work", S, "[v[:1] for v in", "[v[-1:] for v in",
     [EX, CASES]),
    ("exactly `least` is low", S, 't < d["least"]', 't <= d["least"]',
     [EX, CASES]),
    ("no layer looks like no works", S, 'if d["have"] == 0:\n        none',
     "if False:\n        none", [EX, CASES]),
    ("depth in metres", S, "unit * 1000 // depth", "unit // depth",
     [EX, CASES, PUB]),
    ("a spread area of 0 counts", S, "if spread >= 1:", "if spread >= 0:",
     [CASES, PUB]),
    ("no area matches the largest body", S, "wanted = area or 0",
     "wanted = area or 10**10", [EX, CASES, PUB]),
    ("noarea = 1 takes the first of several", S, "if len(near) == 1 else",
     "if near else", [EX, CASES]),
    ("a tie of bodies goes to the last", S, "key=lambda c: (c[1], c[0])",
     "key=lambda c: (c[1], -c[0])", [EX, CASES]),
    ("a point without an area wins", S, "order = (difference is None,",
     "order = (difference is not None,", [EX, CASES]),
    ("keep = 0 takes the first point", S, 'if d["keep"] == 0 else',
     "if False else", [EX, CASES, PUB]),
    ("equal pairs accepted", S, "need(before < tuple(pair)",
     "need(before <= tuple(pair)", [EX, CASES]),
    ("slack forgotten", S, 'area + d["slack"], 5', "area, 5", [EX, CASES]),
    ("overlap above the watershed accepted", S,
     "min(w[i - 1], v[j - 1])", "v[j - 1]", [CASES]),
    ("SC and ST above the people accepted", S, "sc + st <= people",
     "max(sc, st) <= people", [EX, CASES]),
    ("101 years accepted", S, "+ 1 <= 100", "<= 100", [CASES]),
    ("one point too many accepted", S, "len(points) <= 100_000",
     "len(points) <= 100_001", [CASES]),
    ("bodies checked after points", S,
     "    check_bodies(d)\n    check_points(d)",
     "    check_points(d)\n    check_bodies(d)", [CASES]),
    ("areas in zone 44", I, "to_crs(32643)", "to_crs(32644)", [CHECK]),
    ("the last part stands for a village", I,
     'if f["properties"]["vill_ID"] == c])\n               for c in census]',
     'if f["properties"]["vill_ID"] == c][-1:])\n               for c in '
     "census]", [CHECK]),
    ("rows of a village in another order of fields", I,
     '("TOT_P", "P_LIT", "P_SC", "P_ST")', '("TOT_P", "P_LIT", "P_ST", "P_SC")',
     [CHECK, PUB]),
    ("two spaces not joined", I, '" ".join((text or "").split())',
     '(text or "").strip()', [CHECK]),
    ("year 20 is 1920", I, "2000 + int(m[3])", "1900 + int(m[3])",
     [CHECK, PUB]),
    ("longitude and latitude exchanged", I,
     '(p["lon"], p["lat"]) for p in records', '(p["lat"], p["lon"]) for p in '
     "records", [CHECK, PUB]),
    ("bodies within a watershed only", I,
     'body_watersheds=pairs(b_shape, w_shape, "intersects")',
     'body_watersheds=pairs(b_shape, w_shape, "within")', [CHECK, PUB]),
    ("villages numbered in falling order", I,
     'for f in parts} - {0})', 'for f in parts} - {0}, reverse=True)',
     [CHECK]),
    ("areas of overlap in hectares", I,
     "intersection(v_metric[v - 1]).area]", "intersection(v_metric[v - 1])"
     ".area / 1e4]", [CHECK, PUB]),
]


def run(case):
    name, file, text, wrong, must = case
    with tempfile.TemporaryDirectory(dir=DATA) as folder:
        code = Path(folder) / "code"
        code.mkdir()
        for f in HERE.glob("*.py"):
            shutil.copy(f, code)
        source = (code / file).read_text()
        if text:
            if source.count(text) != 1:
                return name, f"the text is {source.count(text)} times", False
            (code / file).write_text(source.replace(text, wrong))
        data = Path(folder) if file == I else DATA
        env = os.environ | dict(VILLAGES_ROOT=str(ROOT),
                                VILLAGES_DATA=str(data),
                                PYTHONDONTWRITEBYTECODE="1")

        def fails(test, *arguments):
            done = subprocess.run(
                [sys.executable, str(code / test), *arguments], env=env,
                capture_output=True, text=True)
            return done.returncode != 0

        if file == I and fails(I):
            return name, "inputs.py itself stops", False
        tests = must or [EX, CASES, PUB, CHECK]
        caught = [t for t in tests if fails(
            t, *([str(ROOT / ".tools/core-stack-backend")]
                 if t == PUB else []))]
        return name, ", ".join(caught) or "nothing", caught == must


def main():
    word = sys.argv[1] if len(sys.argv) > 1 else ""
    cases = [m for m in MISTAKES if word in m[0]]
    bad = 0
    with ThreadPoolExecutor(2) as pool:
        for name, caught, right in pool.map(run, cases):
            bad += not right
            print(f"{'' if right else 'WRONG  '}{name}: caught by {caught}",
                  flush=True)
    print(f"{len(cases)} runs, {bad} not as expected")
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()

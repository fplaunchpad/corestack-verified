"""Puts a mistake into a copy of the programs and runs the tests. Each has to be caught.

usage: breaks.py CHECKOUT MAPS LAND_COVER [WORD]      needs rasterio and geopandas
With WORD, only the mistakes that have it in their name. A mistake in second.py or arrays.py has to be caught by the
worked examples (test_second.py) or by cases.py; the output says which. Those marked `project` are in the tables or
weights that both programs share, and have to be caught by published.py, without the real maps. A mistake in inputs.py
has to be caught by check_inputs.py. The first line of each kind changes nothing, and has to pass. Two run at once.
"""
import pathlib
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).resolve().parent
S, A, I = "second.py", "arrays.py", "inputs.py"

# file, name, text, wrong text
MISTAKES = [
    (S, "nothing changed", "", ""),
    (S, "round down", "(2 * abs(scaled.numerator) + scaled.denominator) // (2 * scaled.denominator)", "abs(scaled.numerator) // scaled.denominator"),
    (S, "halves towards 0", "+ scaled.denominator) //", "+ scaled.denominator - 1) //"),
    (S, "rain at 1000 is in the next piece", '"rain": _table("<= 1000 5', '"rain": _table("< 1000 5'),
    (S, "slope 5 is in the piece before", "< 0 -; < 5 1;", "< 0 -; <= 5 1;"),
    (S, "aspect 67.5 gets the worse label", "< 67.5 3", "<= 67.5 3"),
    (S, "aspect 360 is unlisted", "<= 360 3", "< 360 3"),
    (S, "slope below 0 is flat", '"slope": _table("< 0 -; < 5 1', '"slope": _table("< 5 1'),
    (S, "NDVI above 0.9 gets 5", '<= 0.9 1", UNLISTED', '<= 0.9 1", 5'),
    (S, "very rich soil gets 1", '"top_cec": _table("<= 5 4; <= 10 3; <= 13 2; < 26 1", 5)', '"top_cec": _table("<= 5 4; <= 10 3; <= 13 2; < 26 1", 1)'),
    (S, "texture 2 and 3 exchanged", "enumerate((5, 3, 2, 1))", "enumerate((5, 3, 1, 2))"),
    (S, "land cover 12 is unlisted", "5, 5, 5, 5, 1))),", "5, 5, 5, 5))),"),
    (S, "a missing value is a small number", "    if value == MISSING:\n        return absent(missing, worst)\n    found", "    found"),
    (S, "a missing code is unlisted", "return absent(missing, worst)\n        return line[value]", "return absent(unlisted, worst)\n        return line[value]"),
    (S, "code 0 is missing", "if value == NO_CODE:", "if value in (NO_CODE, 0):"),
    (S, "worst is always 5", '"worst": worst, "none": None}[argument]', '"worst": 5 if worst else 0, "none": None}[argument]'),
    (S, "worst in an own profile is 1", "            return absent(missing, 0)", "            return absent(missing, 1)"),
    (S, "a wanted range holds its upper end", "(b is None or value < b)", "(b is None or value <= b)"),
    (S, "a wanted range does not hold its lower end", "(a is None or a <= value)", "(a is None or a < value)"),
    (S, "north without 360", "(3_375_000, 3_600_001)", "(3_375_000, 3_600_000)"),
    (S, "337.5 is not north", "(3_375_000, 3_600_001)", "(3_375_001, 3_600_001)"),
    (S, "a distance at a limit is below it", "return n * area - metres * metres * 10_000", "return n * area - metres * metres * 10_000 - 1"),
    (S, "metres for hundredths of a metre", "metres * metres * 10_000", "metres * metres * 1_000"),
    (S, "no road means on the road", "if n is None:\n            return 1", "if n is None:\n            return -1"),
    (S, "distance along the row and the column only", "n = step * step + above[r][x] ** 2", "n = (step + above[r][x]) ** 2"),
    (S, "the search stops too early", "step * step >= best:", "step * step >= best - 1:"),
    (S, "the search looks to the east only", "for x in {c - step, c + step}:", "for x in {c + step}:"),
    (S, "the settlement is seen from the corner", "[line[1::3] for line in", "[line[0::3] for line in"),
    (S, "land cover from the corner", "here = cover[3 * r + 1][3 * c + 1]", "here = cover[3 * r][3 * c]"),
    (S, "the area of a 30 m pixel for settlements", 'data["fine_area"][3 * r + 1] if name == "settlement"', 'data["area"][r] if name == "settlement"'),
    (S, "class 13 has no vote", "if 1 <= y <= 13]", "if 1 <= y <= 12]"),
    (S, "class 0 has a vote", "if 1 <= y <= 13]", "if 0 <= y <= 13]"),
    (S, "one year is not enough", "    if len(votes) == 1:\n        return votes[0]\n", ""),
    (S, "a tie to the first year", '"latest": votes[-1]', '"latest": votes[0]'),
    (S, "a tie to the highest class", '"lowest": min(votes)', '"lowest": max(votes)'),
    (S, "stream of order 8", "3 <= order <= 7", "3 <= order <= 8"),
    (S, "pH once in the nutrients", '"rooting": ("top_ph", "top_density", "sub_ph", "sub_density")', '"rooting": ("top_carbon", "top_density", "sub_ph", "sub_density")'),
    (S, "drainage without its hundred", "else 100 * labels[v] for v in", "else 10 * labels[v] for v in"),
    (S, "an absent label counts as 0", "        return None\n    return times", "        parts = [p or 0 for p in parts]\n    return times"),
    (S, "topography and ecology exchanged", '("climate", "soil", "topography", "ecology", "distances")', '("climate", "soil", "ecology", "topography", "distances")'),
    (S, "a class holds its upper limit", "final >= limit for limit", "final > limit for limit"),
    (S, "3 is suitable", "final < 3_000_000", "final <= 3_000_000"),
    (S, "0.5 is suitable", "final > 500_000", "final >= 500_000"),
    (S, "forest is shown", "cover == 5 or cover >= 7", "cover >= 5"),
    (S, "forest is not shown in an own profile", "return cover >= 5 if own", "return cover >= 7 if own"),
    (S, "no score before no land", "            if not is_shown(own, here):\n                out[\"state\"][r][c] = 2\n            elif final is None:\n                out[\"state\"][r][c] = 3",
     "            if final is None:\n                out[\"state\"][r][c] = 3\n            elif not is_shown(own, here):\n                out[\"state\"][r][c] = 2"),
    (S, "half is unsuitable", "if 2 * s >= d:", "if 2 * s > d:"),
    (S, "the confidence is rounded", "return 1, s * 10_000 // d", "return 1, (s * 10_000 + d // 2) // d"),
    (S, "leave and count exchanged", '{"leave": k, "count": n}', '{"leave": n, "count": k}'),
    (S, "an empty site is unsuitable", "return -1, -1", "return 0, 10_000"),
    (S, "aridity at a limit", "if value < limit * UNIT:", "if value <= limit * UNIT:"),
    (S, "directions start at north", "(value + 225_000)", "(value + 224_999)"),
    (S, "no check of the weights", 'if total == "refuse":', 'if total == "never":'),
    (S, "a sum of 99 is enough", "need(sum(line) == 100", "need(99 <= sum(line) <= 100"),
    (S, "a backward range is accepted", "or b is None or a < b", "or b is None or a != b"),
    (S, "half a metre is accepted", "limit % UNIT == 0 and", ""),
    (S, "limits may be equal", "a[0] < b[0] for", "a[0] <= b[0] for"),
    (S, "an own profile may leave out a theme", 'need(percentages.get(theme) is not None, f"{theme}: no percentage")', "percentages = {**dict(zip(THEMES, WEIGHTS['final'])), **percentages}"),
    (S, "an own profile may leave out a variable", '            need(wanted, f"{name}: nothing is wanted")\n', "            wanted = profile['wanted'][name] = wanted or [(0, 1)] if name not in CODED else wanted or [6]\n"),
    (S, "any scale for any profile", 'need(own == (scale == "own")', 'need(True or own == (scale == "own")'),
    (S, "nearly missing is accepted", "lambda v: v == MISSING or -LARGEST <= v <= LARGEST", "lambda v: v <= LARGEST"),
    (S, "a refusal keeps zeros", '[[-1] * len(line) for line in data["inside"]]', '[[0] * len(line) for line in data["inside"]]'),
    (A, "nothing changed in the arrays", "", ""),
    (A, "arrays: at most as less than", 'limit + (side == "le")', "limit"),
    (A, "arrays: the search stops too early", "if dx * dx > most:", "if dx * dx > most // 4:"),
    (A, "arrays: rows only downwards", "away = np.minimum(r - before, after - r)", "away = r - before"),
    (A, "arrays: distances at a limit", "-(-top // area)", "top // area"),
    (A, "arrays: a map without a road", "FAR = 1 << 62", "FAR = 1"),
    (A, "arrays: an absent label is 9", 'gone[theme] |= labels[name] == 9', 'gone[theme] |= labels[name] == 8'),
    (A, "arrays: forest is shown", "(cover >= 5) & (cover != 6)", "cover >= 5"),
    (A, "arrays: missing codes", "line[256] = spread(missing, worst)", "line[256] = spread(unlisted, worst)"),
    ("project", "nothing changed for the project", "", ""),
    ("project", "weights of rain and temperature", '"climate": (35, 35, 15, 15)', '"climate": (40, 30, 15, 15)'),
    ("project", "weights of road and settlement", '"distances": (34, 33, 33)', '"distances": (33, 33, 34)'),
    ("project", "weights of soil", '"soil": (20, 20, 20, 20, 20)', '"soil": (20, 20, 20, 25, 15)'),
    ("project", "weights of the themes", '"final": (35, 20, 25, 10, 10)', '"final": (35, 25, 20, 10, 10)'),
    ("project", "a limit of temperature", "<= 15 3; <= 20 2", "<= 16 3; <= 20 2"),
    ("project", "a label of the subsoil texture", "enumerate((5, 3, 5, 3, 2, 1, 5, 1, 5, 1, 3, 5, 2, 5))", "enumerate((5, 3, 5, 3, 2, 1, 5, 1, 5, 1, 3, 5, 3, 5))"),
    ("project", "a list of codes", '"awc": range(1, 8)', '"awc": range(1, 7)'),
    ("project", "north-east and north-west exchanged", '("north-east", "east", "south-east", "south", "south-west", "west", "north-west"))},', '("north-west", "east", "south-east", "south", "south-west", "west", "north-east"))},'),
    ("project", "a tie to the highest class", '"lowest": min(votes)', '"lowest": max(votes)'),
    (I, "nothing changed in the inputs", "", ""),
    (I, "inputs: numbers cut off", "np.floor(np.abs(x) + 0.5)", "np.floor(np.abs(x))"),
    (I, "inputs: one row too far south", "first = down // 3 - MARGIN,", "first = down // 3 - MARGIN + 1,"),
    (I, "inputs: values from the corner", "(np.arange(rows) + 0.5) * step", "np.arange(rows) * step + step / 50"),
    (I, "inputs: land cover moved by a pixel", "left = down - 3 * first[0], right - 3 * first[1]", "left = down - 3 * first[0], right - 3 * first[1] + 1"),
    (I, "inputs: years in another order", "YEARS = (2023, 2024, 2025)", "YEARS = (2025, 2024, 2023)"),
    (I, "inputs: streams of order 2", "(order >= 3)", "(order >= 2)"),
    (I, "inputs: only roads through a centre", "all_touched=True", "all_touched=False"),
    (I, "inputs: pH and carbon exchanged", '"top_ph": "topsoilPH", "top_carbon": "topsoilOC"', '"top_ph": "topsoilOC", "top_carbon": "topsoilPH"'),
    (I, "inputs: a sphere", "0.0818191908426215", "0.0008"),
    (I, "inputs: areas of the next row", "row_areas(here.f, step, step, rows)", "row_areas(here.f - step, step, step, rows)"),
    (I, "inputs: NDVI is 0", "np.full((rows, columns), s.MISSING", "np.full((rows, columns), 0"),
    (I, "inputs: watersheds by touch", "dtype=\"int32\")", "dtype=\"int32\", all_touched=True)"),
]


def main(checkout, maps, land, word=""):
    checkout, maps, land = (str(pathlib.Path(p).resolve()) for p in (checkout, maps, land))

    def one(mistake):
        file, name, text, wrong = mistake
        kind, file = file, S if file == "project" else file
        with tempfile.TemporaryDirectory() as folder:
            folder = pathlib.Path(folder)
            for path in here.glob("*.py"):
                shutil.copy(path, folder)
            source = (folder / file).read_text()
            if text:
                if source.count(text) != 1:
                    return name, None, f"the text is there {source.count(text)} times"
                (folder / file).write_text(source.replace(text, wrong))

            def fails(*command):
                return subprocess.run([sys.executable, *map(str, command)], cwd=folder, capture_output=True).returncode != 0
            if kind == I:
                out = folder / "data"
                caught = ["inputs.py"] if fails("inputs.py", maps, land, out) else []
                caught += ["check_inputs.py"] if not caught and fails("check_inputs.py", maps, land, out) else []
            elif kind == "project":
                caught = ["published.py"] if fails("published.py", checkout, maps, "-", 200, 5, "quick") else []
            else:
                caught = [test for test, *rest in (("test_second.py",), ("cases.py", 500, 3)) if fails(test, *rest)]
            return name, caught, ""

    bad = 0
    with ThreadPoolExecutor(2) as pool:
        for name, caught, note in pool.map(one, [m for m in MISTAKES if word in m[1]]):
            fine = caught is not None and bool(caught) != name.startswith("nothing changed")
            bad += not fine
            print("ok   " if fine else "WRONG", name, "-", note or ", ".join(caught) or "passes", flush=True)
    sys.exit(f"{bad} not as they should be" if bad else print("every mistake is caught"))


if __name__ == "__main__":
    main(*sys.argv[1:])

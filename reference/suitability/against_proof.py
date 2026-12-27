"""The proved program of native/suitability against second.py, on the maps of cases.py.

usage: against_proof.py [NUMBER [SEED [PROGRAM]]]      default 1500 7 native/build/suitability/run

NUMBER random maps, the maps with scores at the class limits, and every refusal of cases.py that can be written in the
format of the program. Each map gets up to three random sites. Compared are acceptance, nine numbers for each pixel and
four for each site. The two programs were written from the words of the rule by agents that did not see each other's
work. Exits with 1 when a number differs.
"""
import collections
import concurrent.futures as cf
import pathlib
import random
import subprocess
import sys
import tempfile
from array import array

import cases
import second as s

ROOT = pathlib.Path(__file__).resolve().parents[2]
ARIDITY = ("hyper-arid", "arid", "semi-arid", "dry sub-humid", "humid")
DIRECTIONS = ("north", "north-east", "east", "south-east", "south", "south-west", "west", "north-west")


def sites_for(rng, data, limit=3):
    def mean(cuts, top):
        return rng.choice((s.MISSING, -1, 0, top, top + 1, rng.randint(0, top), rng.choice(cuts) - rng.randint(0, 1)))
    rows, columns = len(data["inside"]), len(data["inside"][0]) if data["inside"] else 0
    return [([[int(rng.random() < 0.6) for _ in range(columns)] for _ in range(rows)],
             mean((3_000_000, 20_000_000, 50_000_000, 65_000_000), 100_000_000),
             mean([225_000 + 450_000 * i for i in range(8)], 3_600_000)) for _ in range(rng.randint(0, limit))]


def numbers(data, profile, arguments, other, sites):
    """The input of the program. KeyError or TypeError when it cannot be written."""
    out = array("i")

    def items(line, put):
        out.append(len(line))
        for x in line:
            put(x)
    row = lambda line: items(line, out.append)
    grid = lambda g: items(g, row)
    grid(data["inside"])
    items([data[n] for n in s.MEASURED], grid)
    items([data[n] for n in s.SOIL_CODES], grid)
    grid(data["road"]), grid(data["stream"])
    items(data["cover"], grid)
    row(data["area"]), row(data["fine_area"])
    measured = s.MEASURED + s.DISTANCES
    if profile["kind"] == "default":
        out.append(0)

        def table(t):
            items(t[0], lambda x: out.extend((x[0], int(x[1] == "le"), -1 if x[2] is None else x[2])))
            out.append(-1 if t[1] is None else t[1])
        items([profile["tables"][n] for n in measured], table)
        items([profile["tables"][n] for n in s.CODED], lambda t: items(t, out.extend))
        weights = profile["weights"]
    else:
        out.append(1)

        def wanted(r):
            a, b = r
            out.extend((1, b) if a is None else (2, a) if b is None else (0, a, b))
        items([profile["wanted"].get(n, []) for n in measured], lambda line: items(line, wanted))
        items([profile["wanted"].get(n, []) for n in s.CODED], row)
        weights = {**s.WEIGHTS, "final": [profile["percentages"][t] for t in s.THEMES]}
    for group in s.GROUPS:
        row(weights[group])
    stand_in = ("best", "worst", "none")
    out.extend((stand_in.index(arguments["missing"]), stand_in.index(arguments["unlisted"]),
                ("lowest", "latest", "none").index(arguments["tie"]), ("accept", "refuse").index(arguments["total"]),
                ("five", "site", "own").index(arguments["scale"]), ("leave", "count").index(other)))
    items(sites, lambda x: (grid(x[0]), out.extend(x[1:])))
    return out


def expected(result, arguments, other, sites, seen):
    if not result["accepted"]:
        return [0]
    out = [1]
    parts = ("state", "class", "cover") + s.THEMES + ("final",)
    for r, line in enumerate(result["state"]):
        for c in range(len(line)):
            out.extend(result[p][r][c] for p in parts)
            # Land without a class in the three years: 0 in the program and -1 in second.py. Both write -1 outside.
            if line[c] != 1 and out[-7] == -1:
                out[-7] = 0
                seen["land without a class"] += 1
    place = lambda names, name: -1 if name is None else names.index(name)
    for pixels, dry, way in sites:
        here = [(r, c) for r, line in enumerate(pixels) for c, v in enumerate(line) if v]
        states, classes = ([result[p][r][c] for r, c in here] for p in ("state", "class"))
        out.extend((-1, -1) if arguments["scale"] == "five" else s.site(states, classes, other, arguments["scale"]))
        out.extend((place(ARIDITY, s.aridity_name(dry)), place(DIRECTIONS, s.direction_name(way))))
    return out


def main(count=1500, seed=7, program=ROOT / "native/build/suitability/run"):
    program, made = pathlib.Path(program).resolve(), []
    cases.write = lambda file, number, *case: made.append(case)
    with tempfile.TemporaryDirectory() as folder:
        try:
            cases.main(count, seed, pathlib.Path(folder) / "not_used")
        except SystemExit as end:
            if end.code:
                raise
        rng, seen, jobs = random.Random(int(seed)), collections.Counter(), []
        for i, (data, profile, arguments, result) in enumerate(made):
            other, sites = rng.choice(("leave", "count")), sites_for(rng, data)
            try:
                jobs.append((i, numbers(data, profile, arguments, other, sites), expected(result, arguments, other, sites, seen)))
            except (KeyError, TypeError):
                seen["cannot be written"] += 1
                continue
            seen["accepted" if result["accepted"] else "refused"] += 1
            seen["sites"] += len(sites) if result["accepted"] else 0
            seen["pixels"] += sum(map(len, data["inside"])) if result["accepted"] else 0

        def run(job):
            i, given, right = job
            source, target = pathlib.Path(folder) / f"{i}.in", pathlib.Path(folder) / f"{i}.out"
            source.write_bytes(given.tobytes())
            done = subprocess.run([program, source, target], capture_output=True, text=True)
            if done.returncode:
                return i, done.stderr.strip()[-200:]
            got = array("i")
            got.frombytes(target.read_bytes())
            return None if got.tolist() == right else (i, [(k, a, b) for k, (a, b) in enumerate(zip(got, right)) if a != b][:4]
                                                       or (len(got), len(right)))
        with cf.ThreadPoolExecutor(3) as pool:
            wrong = [w for w in pool.map(run, jobs) if w]
    print(dict(seen))
    for w in wrong[:10]:
        print("WRONG, case and (place, proved program, second program):", *w)
    sys.exit(f"{len(wrong)} maps differ" if wrong else print("the proved program gives every number of the second program"))


if __name__ == "__main__":
    main(*sys.argv[1:])

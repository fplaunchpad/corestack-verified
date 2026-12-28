"""The proved program of native/deforestation against second.py.

usage: against_proof.py [NUMBER [SEED]] [MAP ...]      default 3000 11. MAP is a text file of inputs.py, for a real district

NUMBER random maps, every way of cases.py to leave section 2 by one step, its chosen cases, and the given maps. Every status,
table, region, rate, density, rest and pixel is compared. The two programs were written from the words of the rule by agents
that did not see each other's work. Exits with 1 when a result differs.
"""
import collections
import pathlib
import random
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

import numpy as np

import cases
import second

RUN = pathlib.Path(__file__).resolve().parents[2] / "native/build/deforestation/run"
STAGES = ("test", "application")


def columns(px):
    """32-bit columns. A value outside 32 bits only occurs where it is not read, and is cut."""
    out = []
    for k in second.NAMES:
        a = np.asarray(px[k], dtype=np.int64)
        big = (a < -2 ** 31) | (a >= 2 ** 31)
        assert not (big & (np.asarray(px["inside"]) == 1)).any()
        out.append(np.clip(a, -2 ** 31, 2 ** 31 - 1).astype("<i4"))
    return out


def lines(r):
    """What the README of the proof says that is printed for the result `r` of the second program."""
    out = [f"status {r['status']}"]
    if r["status"]:
        return out
    out.append(f"N {r['N']}")
    for g in STAGES:
        s = r[g]
        out += [f"{g}.status {s['status']}", f"{g}.T {s['total']}"]
        out += [f"{g}.table %d %d %d %d" % row for row in s["table"]]
        out += [f"{g}.region %d %d %d" % row for row in s["regions"]]
        if s["status"] == 0:
            out += [f"{g}.density {c} {d} {o} {l} {a} {q}" for (c, d, _), (o, l, a), q in zip(s["regions"], s["origins"], s["densities"])]
            out.append(f"{g}.rest {s['rest']}")
    return out


def one(case):
    """(agrees, what was reached, seconds of the proved program)"""
    px, years, gap, ahead = case
    r = second.calculate(*case)
    with tempfile.TemporaryDirectory() as t:
        with open(f"{t}/in", "wb") as f:
            f.write(np.array([len(px["inside"]), *years, gap, ahead], dtype="<i8").tobytes())
            for c in columns(px):
                f.write(c.tobytes())
        start = time.time()
        p = subprocess.run([RUN, f"{t}/in", f"{t}/out"], capture_output=True, text=True, timeout=300)
        took = time.time() - start
        given = np.fromfile(f"{t}/out", dtype="<i8")
    want = [r[g]["pixels"] for g in STAGES if r["status"] == 0 and r[g]["status"] == 0]
    want = np.concatenate(want) if want else np.zeros(0, dtype=np.int64)
    reached = [f"status {r['status']}"] + ([f"{g} {r[g]['status']}" for g in STAGES] if r["status"] == 0 else [])
    return p.returncode == 0 and p.stdout.splitlines() == lines(r) and np.array_equal(given, want), reached, took


def main(args):
    numbers = [int(a) for a in args if a.isdigit()]
    number, seed = (numbers + [3000, 11][len(numbers):])[:2]
    rng = random.Random(seed)
    wrong = 0
    groups = {"random": [cases.random_case(rng) for _ in range(number)], "one step outside, and inside": list(cases.spoilt(rng)), "chosen": list(cases.chosen())}
    for name, group in groups.items():
        with ThreadPoolExecutor(4) as ex:
            out = list(ex.map(one, group))
        good = sum(ok for ok, _, _ in out)
        wrong += len(out) - good
        print(f"{name}: {good} of {len(out)} agree;", dict(sorted(collections.Counter(k for _, ks, _ in out for k in ks).items())))
    for path in (a for a in args if not a.isdigit()):
        for case in second.read_cases(path):
            ok, reached, took = one(case)
            wrong += not ok
            print(f"{path}: {'agrees' if ok else 'DIFFERS'}, {len(case[0]['inside'])} pixels, {took:.1f} s, {reached}", flush=True)
    sys.exit(wrong > 0)


if __name__ == "__main__":
    main(sys.argv[1:])

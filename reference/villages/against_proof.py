"""The proved program of native/villages against second.py.

usage: against_proof.py [NUMBER [SEED [PROGRAM]]]      default 3000 7 native/build/villages/villages

NUMBER random inputs, every refusal of cases.py with the nearest input that is accepted, the longest tables, and
Chintamani with 48 choices of the arguments. Every number of every result is compared. The two programs were written from
the words of the rule by agents that did not see each other's work. Exits with 1 when a number differs.
"""
import collections
import concurrent.futures as cf
import itertools
import pathlib
import random
import subprocess
import sys
import tempfile

import cases
import second as s

ROOT = pathlib.Path(__file__).resolve().parents[2]
REAL = ROOT / "native/build/villages-data/chintamani.txt"
SAME = {"main": "main_village", "watershed_works_shares": "watershed_category_shares",
        "village_works_shares": "village_category_shares", "watershed_five": "watershed_numbers",
        "village_five": "village_numbers"}
COLUMNS = {"people": ["watershed_" + n for n in ("people", "literate", "sc", "st")],
           "people_shares": [f"watershed_{n}_share" for n in ("literate", "sc", "st")],
           "counts": ["village_" + n for n in ("people", "literate", "sc", "st")],
           "village_shares": [f"village_{n}_share" for n in ("literate", "sc", "st", "both")]}


def wanted(d):
    status, _, r = s.run(d)
    lines = {}
    for name in s.RESULTS if status == 0 else ():
        if name in COLUMNS:
            for k, column in enumerate(COLUMNS[name]):
                lines[column] = [row[k] for row in r[name]]
        else:
            lines[SAME.get(name, name)] = s.flat(r[name])
    return status, lines


def given(program, d, folder):
    path = pathlib.Path(folder) / f"{id(d)}.in"
    s.write(d, path)
    with open(path) as f:
        out = subprocess.run([program], stdin=f, capture_output=True, text=True)
    path.unlink()
    if out.returncode:
        return f"stopped with {out.returncode}: {out.stderr[:200]}", {}
    first, *rest = out.stdout.splitlines()
    lines = [line.split() for line in rest]
    assert len({line[0] for line in lines}) == len(lines), "a result is given twice"
    return int(first), {line[0]: list(map(int, line[1:])) for line in lines}


def main():
    number, seed = (int(a) for a in (sys.argv[1:3] + ["3000", "7"][len(sys.argv[1:3]):]))
    program = sys.argv[3] if len(sys.argv) > 3 else str(ROOT / "native/build/villages/villages")
    rng = random.Random(seed)
    groups = [("random inputs", (cases.some_input(rng) for _ in range(number))),
              ("refusals and the nearest accepted", (cases.SMALL | c for _, c in cases.refusals())),
              ("longest tables", (cases.SMALL | c for _, c in cases.too_long()))]
    if REAL.exists():
        real = s.read(REAL)
        groups.append(("Chintamani", (
            real | dict(parts=p, carry=c, unknown=u, shared=h, noarea=k, keep=k)
            for p, c, u, h, k in itertools.product((0, 1), (0, 1, 2), (0, 2), (0, 1), (0, 1)))))
    wrong = 0
    with tempfile.TemporaryDirectory() as folder, cf.ThreadPoolExecutor(2) as pool:
        for title, inputs in groups:
            statuses, numbers, bad = collections.Counter(), 0, 0
            inputs = list(inputs)
            for d, got in zip(inputs, pool.map(lambda d: given(program, d, folder), inputs)):
                want = wanted(d)
                statuses[want[0]] += 1
                numbers += sum(map(len, want[1].values()))
                if got != want:
                    bad += 1
                    if bad < 4:
                        names = [n for n in {**want[1], **got[1]} if want[1].get(n) != got[1].get(n)]
                        print(f"  differs: status {want[0]} and {got[0]}, results {names}")
            wrong += bad
            print(f"{title}: {len(inputs) - bad} of {len(inputs)} agree, {numbers} numbers, by status {dict(sorted(statuses.items()))}")
    return wrong > 0


if __name__ == "__main__":
    sys.exit(main())

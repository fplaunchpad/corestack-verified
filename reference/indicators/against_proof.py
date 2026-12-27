"""The proved program of native/indicators against second.py.

usage: against_proof.py [NUMBER [SEED [PROGRAM]]]      default 6000 7 native/build/indicators/run

NUMBER random inputs, NUMBER / 20 long ones, the fixed cases and the refusals of cases.py with their neighbours, and the
240 inputs of Chintamani with 13 choices of the arguments. Every result is compared. The two programs were written from the
words of the rule by agents that did not see each other's work. Exits with 1 when a result differs.
"""
import pathlib
import random
import subprocess
import sys

import cases
import second as s

ROOT = pathlib.Path(__file__).resolve().parents[2]
REAL = ROOT / "native/build/indicators-data"
ARGS = ["least", "drop", "crit", "level", "weeks", "sure", "peak", "by", "dates"]
CHOICES = [{}, {"drop": 0}, {"level": 1}, {"by": 1}, {"by": 1, "dates": 27}, {"weeks": 6}, {"peak": 1}, {"sure": 1},
           {"least": 8}, {"least": 9}, {"crit": 270_554_345}, {"crit": 0}, {"level": 1, "by": 1, "peak": 1, "drop": 0, "least": 5}]


def text(w, a):
    """One watershed in the format that the README of the proof gives."""
    line = lambda v: " ".join(map(str, [len(v), *v]))
    onset = [s.M if o == s.M else 100 * o[0] + o[1] for o in w["onset"]]
    rows = [f"{w['n']} {len(w['ndvi'])}", " ".join(str(a[k]) for k in ARGS), str(w["farmland"])]
    rows += [line(w[k]) for k in s.LISTS] + [str(len(w["labels"]))]
    return "\n".join(rows + [line(v) for v in [*w["labels"], w["spell"], onset, w["ndvi"], w["season"]]]) + "\n"


def given(program, inputs):
    out = subprocess.run([program], input="".join(text(*x) for x in inputs), capture_output=True, text=True)
    if out.returncode:
        sys.exit(f"stopped with {out.returncode}: {out.stderr[:200]}")
    blocks = [b.strip().splitlines() for b in out.stdout.split("watershed ")[1:]]
    assert len(blocks) == len(inputs), "another number of watersheds"
    for i, (number, *lines) in enumerate(blocks):
        assert int(number) == i + 1
        pairs = [line.split() for line in lines]
        assert lines == ["refused"] or len({p[0] for p in pairs}) == len(pairs) == len(s.RESULTS)
        yield "refused" if lines == ["refused"] else {k: int(v) for k, v in pairs}


def long_case(rng):
    """Like a random case, with up to 260 dates and, half of the time, few different values."""
    w, a = cases.random_case(rng)
    k, top = rng.randint(200, 260), rng.choice([3, 50, 10**6])
    drift = rng.choice([0, 0, 1, 40, 4000])
    w["ndvi"] = [s.M if rng.random() < 0.1 else max(-10**6, min(10**6, rng.randint(-top, top) + drift * i)) for i in range(k)]
    w["season"] = sorted(rng.randint(1, w["n"]) for _ in range(k))
    return w, a


def main():
    number, seed = (int(a) for a in (sys.argv[1:3] + ["6000", "7"][len(sys.argv[1:3]):]))
    program = sys.argv[3] if len(sys.argv) > 3 else str(ROOT / "native/build/indicators/run")
    rng, cases.fixed = random.Random(seed), random.Random(7)
    groups = {"random": [cases.random_case(rng) for _ in range(number)], "long": [long_case(rng) for _ in range(number // 20)],
              "fixed": cases.fixed_cases(), "refusals and their neighbours": [x for _, wrong, good in cases.refusals(rng) for x in (wrong, good)]}
    real = [x for name in ("crop", "tree") if (REAL / f"{name}.txt").exists() for x in s.from_text((REAL / f"{name}.txt").read_text())]
    groups["Chintamani"] = [(w, {**a, **more}) for more in CHOICES for w, a in real]
    bad = 0
    for name, inputs in groups.items():
        wrong, refused = [], 0
        for i, ((w, a), got) in enumerate(zip(inputs, given(program, inputs))):
            try:
                want = s.indicators(w, a)
            except s.Refused:
                want = "refused"
            refused += want == "refused"
            if got != want:
                wrong.append((i, got, want))
        print(f"{name}: {len(inputs) - len(wrong)} of {len(inputs)} agree, {refused} of them refused", flush=True)
        for i, got, want in wrong[:3]:
            print("  WRONG", i, "refused or not" if "refused" in (got, want) else {k: (got[k], want[k]) for k in want if got[k] != want[k]})
        bad += len(wrong)
    sys.exit(bad > 0)


if __name__ == "__main__":
    main()

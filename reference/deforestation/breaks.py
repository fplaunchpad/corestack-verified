"""Plants mistakes in copies of the programs and shows that a test catches each.

usage: breaks.py second                 only needs numpy: examples.py and cases.py --quick
       breaks.py published              published.py --made-up
       breaks.py inputs MAPS            inputs.py and check_inputs.py, about 25 s for each mistake
"""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent

SECOND = [
    ("a pixel with a later year not known is counted", '& (sb >= 0)', '& (sb >= -1)'),
    ("a gap in the later year is a loss", 'counted, counted & (sb == 0)', 'counted, px["inside"] & (sa == 1) & (sb <= 0)'),
    ("bins start at 0", 'm = int(d.min())', 'm = 0'),
    ("99% is enough", '995 * every', '990 * every'),
    ("more than 99.5% is needed", '1000 * seen >= 995', '1000 * seen > 995'),
    ("the middle of the bin is rounded up", '25 * k + 12', '25 * k + 13'),
    ("a distance on a limit is in the class below", 'if mid ** 29 >= want', 'if mid ** 29 > want'),
    ("a distance of N is in class 2", 'side="right"', 'side="left"'),
    ("28 classes below N", 'n ** (29 - i) * 25 ** i\n    ', 'n ** (28 - i) * 25 ** i if i < 29 else 25 ** 29\n    '),
    ("regions without a loss are left out of the table", 'np.flatnonzero(a)}', 'np.flatnonzero(l)}'),
    ("a tie goes to the lower class", 'abs(k - c), -k', 'abs(k - c), k'),
    ("gap 2 takes the highest class", 'c = above[0] if', 'c = above[-1] if'),
    ("gap 2 below takes the lowest class", 'else present[-1]', 'else present[0]'),
    ("the rate of one division instead of all", 'sum(l for l, _ in same), sum(a for _, a in same)', 'same[0][0], same[0][1]'),
    ("gap 0 is not refused", 'if gap == 0:\n            return None', 'if gap == 0:\n            gap = 1'),
    ("pixels with a rate of 0 count as room", 'for n, l, _ in regions if l > 0)', 'for n, l, _ in regions)'),
    ("all the room is refused", 'if total > P * sum', 'if total >= P * sum'),
    ("only one round of filling", 'full |= join', 'full |= join\n        left = total - P * sum(regions[r][0] for r in full)\n'
     '        share = sum(n * weight[r] for r, (n, _, _) in enumerate(regions) if r not in full) or 1\n        break'),
    ("densities are rounded up", 'left * weight[r] // share if', '-(-left * weight[r] // share) if'),
    ("no limit for a pixel", 'left * weight[r] >= P * share}', 'left * weight[r] >= 10 ** 9 * P * share}'),
    ("the test spreads the losses of the first period", 'losses(px, 2, 3)[1].sum()', 'losses(px, 1, 2)[1].sum()'),
    ("the test predicts from T1", 'losses(px, 1, 2), 2, P', 'losses(px, 1, 2), 1, P'),
    ("the application learns from the first period", 'whole, 3, expected', 'losses(px, 1, 2), 3, expected'),
    ("ahead is not used", 'P * ahead * int', 'P * int'),
    ("the amount is divided before it is multiplied", 'P * ahead * int(whole[1].sum()) // (t3 - t1)', 'P // (t3 - t1) * ahead * int(whole[1].sum())'),
    ("a state not known gives 0", '(state == 0), 0, -1)', '(state <= 0), 0, -1)'),
    ("the rest is not given", 'rest = total - sum(c * q for (_, c), q in zip(regions, density))', 'rest = 0'),
    ("values outside are checked", 'inside = _clean(col["inside"], everywhere) == 1', 'inside = everywhere'),
    ("a distance of 24 m is taken", '(forest)", d, 25, FAR', '(forest)", d, 24, FAR'),
    ("a distance without forest is taken", '(no forest)", d, 0, 0', '(no forest)", d, 0, FAR'),
    ("101 years are taken", 't3 - t1 > 100', 't3 - t1 > 101'),
    ("division 1000 is taken", 'col["division"], 0, 999', 'col["division"], 0, 1000'),
    ("too many pixels are taken", 'if not 1 <= n <= MOST', 'if not 1 <= n'),
    ("no pixels are taken", 'if not 1 <= n <= MOST', 'if not n <= MOST'),
]
PUBLISHED = [                                    # file, mistake, text, replacement
    ("second.py", "N is 1 m larger", '25 * k + 12', '25 * k + 13'),
    ("second.py", "a distance on a limit is in the class below", 'if mid ** 29 >= want', 'if mid ** 29 > want'),
    ("second.py", "regions without a loss are left out of the table", 'np.flatnonzero(a)}', 'np.flatnonzero(l)}'),
    ("second.py", "densities a little too high", 'left * weight[r] // share if', 'left * weight[r] * 1001 // (1000 * share) if'),
    ("published.py", "fault 202 is not known", 'while turned[c] < 30', 'while False'),
    ("published.py", "fault 984 has no upper end", 'np.minimum((d - low) // 25, bins - 1), minlength=bins', '(d - low) // 25, minlength=bins'),
    ("published.py", "fault 237 takes the region before", 'if r >= region]\n    return (later[0][0], *table[later[0]])', 'if r <= region]\n    return (later[-1][0], *table[later[-1]])'),
    ("published.py", "fault 983 allows five times", 'passes == 4:\n            return', 'passes == 5:\n            return'),
]
INPUTS = [
    ("three classes of forest are missing", 'np.isin(cover[y], FOREST) &', 'np.isin(cover[y], FOREST[:8]) &', "2010.txt"),
    ("every pixel that the outline touches is in", 'dtype="uint8")\n    for y', 'dtype="uint8", all_touched=True)\n    for y', "2010.txt"),
    ("the map is moved by bilinear weights", 'Resampling.nearest)', 'Resampling.bilinear)', "2010.txt"),
    ("distances are rounded, not cut", '    root += (root + 1)', '    root += squares > root * root + root\n    root += (root + 1)', "2010.txt"),
    ("the last two years are exchanged", 'for k, y in enumerate(years):', 'for k, y in enumerate((years[0], years[2], years[1])):', "2010.txt"),
    ("altered: the class keeps its rate", '<= 54)] = -1', '<= 54)] = 1', None),
]


def plant(folder, file, old, new):
    for p in HERE.glob("*.py"):
        shutil.copy(p, folder)
    text = (folder / file).read_text()
    if text.count(old) < 1:
        sys.exit(f"breaks: not found in {file}: {old}")
    (folder / file).write_text(text.replace(old, new))


def caught(folder, *commands):
    """The first command that fails, with its last line. Commands that run through say nothing."""
    for c in commands:
        r = subprocess.run([sys.executable, "-B", str(folder / c[0]), *map(str, c[1:])], capture_output=True, text=True)
        if r.returncode:
            return c[0], (r.stderr.strip() or r.stdout.strip()).splitlines()[-1]


def one(job):
    file, what, old, new, commands = job
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        plant(t, file, old, new)
        return what, caught(t, *[[t / "out" if a == "TMP" else a for a in c] for c in commands])


def main(which, maps=None):
    if which == "second":
        jobs = [("second.py", *m, [["examples.py"], ["cases.py", "--quick"]]) for m in SECOND]
    elif which == "published":
        jobs = [(*m, [["published.py", "--made-up"]]) for m in PUBLISHED]
        os.environ.setdefault("CORE_STACK", str(HERE.parents[1] / ".tools/core-stack-backend"))
    else:
        maps = pathlib.Path(maps).resolve()
        jobs = [("inputs.py", w, a, b, [["inputs.py", maps, "TMP"], ["check_inputs.py", maps, "TMP", *([only] if only else [])]])
                for w, a, b, only in INPUTS]
    whole = ("inputs.py", "nothing", "import json", "import json", [["inputs.py", maps, "TMP"], ["check_inputs.py", maps, "TMP"]])
    whole = whole if which == "inputs" else (jobs[0][0], "nothing", "import sys", "import sys", jobs[0][-1])
    if one(whole)[1]:
        sys.exit(f"breaks: a copy without a mistake fails: {one(whole)[1]}")
    missed = 0
    with ThreadPoolExecutor(2) as pool:
        for what, how in pool.map(one, jobs):
            missed += how is None
            print(f"{'MISSED' if how is None else 'caught'}  {what}" + (f"   [{how[0]}: {how[1][:110]}]" if how else ""))
    print(f"{which}: {len(jobs) - missed} of {len(jobs)} caught")
    sys.exit(missed > 0)


if __name__ == "__main__":
    main(*sys.argv[1:])

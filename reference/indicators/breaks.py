"""Plants one mistake at a time in a copy of the programs, and shows which test catches it.

usage: breaks.py CHECKOUT LAYERS FORTNIGHT.bin RAW_FORTNIGHT.json DATA_DIR [WORD]

A mistake in second.py has to be caught by cases.py or by the examples of the rule, one in inputs.py
by check_inputs.py, and one in what published.py states about the project by published.py. The
programs without a mistake have to pass. WORD is the name of one of the three files, or a part of the names of the mistakes to try.
Exits with 1 if a mistake is missed, or if its text is not in the file exactly once.
"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

here = pathlib.Path(__file__).resolve().parent
S, I, P = "second.py", "inputs.py", "published.py"
MISTAKES = [
    (S, "no mistake", "", ""),
    (I, "no mistake, inputs", "", ""),
    (P, "no mistake, published", "", ""),
    (S, "a half goes to the even number", "return (2 * a + b) // (2 * b)", "return round(__import__('fractions').Fraction(a, b))"),
    (S, "a half goes away from 0", "return (2 * a + b) // (2 * b)", "return (2 * abs(a) + b) // (2 * b) * (1 if a >= 0 else -1)"),
    (S, "missing years in the divisor", "R(sum(v), len(v)) if v and", "R(sum(v), len(x)) if v and"),
    (S, "one year too few is enough", "if v and len(v) >= least", "if v and len(v) >= least - 1"),
    (S, "0 is missing", "return [v for v in x if v != M]", "return [v for v in x if v != M and v != 0]"),
    (S, "no correction for ties", "- sum(t * (t - 1) * (2 * t + 5) for t in groups.values())", ""),
    (S, "equal values count as a rise", "S += lower - (len(before) - lower - equal)", "S += lower + equal - (len(before) - lower - equal)"),
    (S, "no correction for continuity", "(abs(S) - 1) ** 2", "abs(S) ** 2"),
    (S, "equality is a trend", "* 10**8 <= crit * V", "* 10**8 < crit * V"),
    (S, "17 for 18", "18 * (abs(S)", "17 * (abs(S)"),
    (S, "4 values are enough for a trend", "if len(v) < 5:", "if len(v) < 4:"),
    (S, "6 values are needed for a trend", "if len(v) < 5:", "if len(v) < 6:"),
    (S, "too few values are no trend", "if len(v) < 5:\n        return M", "if len(v) < 5:\n        return 0"),
    (S, "rising and falling swapped", "return 1 if S > 0 else -1", "return -1 if S > 0 else 1"),
    (S, "the slope closes gaps", "at = [(p, v) for p, v in enumerate(x) if v != M]", "at = list(enumerate(present(x)))"),
    (S, "the lower middle quotient", "q[(m - 1) // 2] + q[m // 2]", "2 * q[(m - 1) // 2]"),
    (S, "the slope of the ends", "for j, b in at[k + 1:])", "for j, b in at[-1:] if j > i)"),
    (S, "the slope is not times 100", "R(100 * (q", "R(1 * (q"),
    (S, "a gap in the total counts as 0", "total = M if M in (v, total) else total + v", "total += 0 if v == M else v"),
    (S, "the total ignores level", 'running_total(w["storage"]) if a["level"]', 'w["storage"] if a["level"]'),
    (S, "drop takes the first years", '[:max(0, n - a["drop"])]', '[a["drop"]:]'),
    (S, "drop above n wraps around", '[:max(0, n - a["drop"])]', '[:n - a["drop"]]'),
    (S, "kharif of other years than rain", "if M not in (k, r)]\n    total = sum(r for _, r in both)", "if k != M]\n    total = sum(present(rain))"),
    (S, "kharif share over years of rain only", "R(10_000 * sum(k for k, _ in both), total)", "mean([R(10_000 * k, r) for k, r in both if r], 1)"),
    (S, "no farmland gives 0", "if len(v) < least or farmland in (M, 0):\n        return M", "if len(v) < least or farmland in (M, 0):\n        return 0"),
    (S, "land share not by year", "len(v) * farmland)", "farmland)"),
    (S, "a year without labels is known", "for y in labels if y and all(", "for y in labels if all("),
    (S, "an unknown week is skipped", "if y and all(v in (0, 1, 2, 3) for v in y)]", "if y]"),
    (S, "more than the weeks", "m + s >= weeks", "m + s > weeks"),
    (S, "mild weeks count", "(y.count(2), y.count(3))", "(y.count(1) + y.count(2), y.count(3))"),
    (S, "categories up to 3", "category = min(2, d)", "category = min(3, d)"),
    (S, "sure needs every year", "category != min(2, d + len(labels) - len(known))", "len(known) < len(labels)"),
    (S, "peak swapped", "if peak:", "if not peak:"),
    (S, "leap years count", "DAYS = {1: 31, 2: 28,", "DAYS = {1: 31, 2: 29,"),
    (S, "days of 30 for each month", "sum(DAYS[k] for k in range(1, month))", "30 * (month - 1)"),
    (S, "the last onset first", 'onset[0][1], onset[-1][1]', 'onset[-1][1], onset[0][1]'),
    (S, "yearly means without dates", "[mean(y, dates) for y in years]", "[mean(y, 1) for y in years]"),
    (S, "the mean of NDVI needs least", 'mean(w["ndvi"], 1)', 'mean(w["ndvi"], least)'),
    (S, "the test of rain ignores crit", 'trend(w["rain"], crit)', 'trend(w["rain"])'),
    (S, "101 years are accepted", "1 <= n <= 100", "1 <= n <= 101"),
    (S, "a value next to M is accepted", "v != M and not low <= v <= high", "v > M + 1 and not low <= v <= high"),
    (S, "onset in February is accepted", "3 <= onset[0] <= 12", "2 <= onset[0] <= 12"),
    (S, "any order of the dates", 'if any(s > t for s, t in', 'if any(False for s, t in'),
    (S, "53 weeks are refused", "len(year) > 53", "len(year) >= 53"),
    (I, "published numbers rounded down", '+ Decimal("0.5")).to', '+ Decimal("0")).to'),
    (I, "the year begins in June", "date.month >= 7", "date.month >= 6"),
    (I, "kharif without October", "7 <= day.month <= 10", "7 <= day.month <= 9"),
    (I, "runoff for kharif rain", "a[(w * 234 + p) * 5]", "a[(w * 234 + p) * 5 + 1]"),
    (I, "well depth for the change of storage", '("storage", "DeltaG")', '("storage", "WellDepth")'),
    (I, "only kharif crops", '("one", "single")', '("one", "single_kharif")'),
    (I, "the last year of rain is 0", 'or "{}", parse_float=Decimal) for y in YEARS]', 'or \'{"Precipitation": 0}\', parse_float=Decimal) for y in YEARS]'),
    (I, "trees and crops swapped", 'FILES[name]).read_text()', 'FILES[{"crop": "tree", "tree": "crop"}.get(name, name)]).read_text()'),
    (I, "all dry spells", 'f"dryspell_length_{y}"', 'f"total_weeks_{y}"'),
    (P, "the project leaves missing rain out", 'zero(c["rain"]), zero(c["runoff"])', 'c["rain"], zero(c["runoff"])'),
    (P, "the project leaves missing crops out", 'for k in ("intensity", "one", "two", "three", "spell"):', 'for k in ("one", "two", "three", "spell"):'),
    (P, "the project knows leap years", "+ (y % 4 == 0)", ""),
    (P, "groundwater survives a gap", 'if M in c["storage"]:', "if False:"),
    (P, "a lost onset leaves the category", "None if lost else category", "category"),
]


def run(case):
    file, name, text, wrong = case
    with tempfile.TemporaryDirectory(dir=data) as t:
        t = pathlib.Path(t)
        code = t / "code"
        code.mkdir()
        for f in here.glob("*.py"):
            shutil.copy(f, code)
        source = (code / file).read_text()
        if text:
            if source.count(text) != 1:
                return name, f"the text is {source.count(text)} times in {file}", False
            (code / file).write_text(source.replace(text, wrong))

        def fails(script, *a):
            return subprocess.run([sys.executable, "-B", str(code / script), *map(str, a)], capture_output=True).returncode != 0

        if file == I:
            if fails(I, layers, fortnight, t / "data"):
                return name, "inputs.py stops", False
            tests = {"check_inputs.py": (layers, raw, t / "data")}
        elif file == P:
            tests = {P: (checkout, layers, raw, data, 500, 1)}
        else:
            tests = {"cases.py": (2500, 5), S: ()}
        caught = [n if n != S else "examples" for n, a in tests.items() if fails(n, *a)]
    return name, ", ".join(caught) or "nothing", bool(caught) == bool(text)


if __name__ == "__main__":
    checkout, layers, fortnight, raw, data = (pathlib.Path(p).resolve() for p in sys.argv[1:6])
    word = sys.argv[6] if len(sys.argv) > 6 else ""
    chosen = [m for m in MISTAKES if word in (m[0], "") or word in m[1]]
    bad = 0
    with ThreadPoolExecutor(2) as pool:
        for name, caught, good in pool.map(run, chosen):
            bad += not good
            print(f"{name:42}{caught}{'' if good else '   NOT AS IT SHOULD BE'}", flush=True)
    print(f"{sum(bool(m[2]) for m in chosen)} mistakes, " + (f"{bad} not as they should be" if bad else "each caught"))
    sys.exit(bool(bad))

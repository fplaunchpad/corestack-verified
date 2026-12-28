#!/usr/bin/env python3
"""Time for real sizes: speed.py [PIXELS] [YEARS]. The runoff comes through a pipe, as a file would take 11.7 GB."""
import array, datetime, os, random, subprocess, sys, tempfile, time
import test

n, Y = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6, int(sys.argv[2]) if len(sys.argv) > 2 else 8
W, C, S = 1000, 100, 500
r = random.Random(1)
D = (datetime.date(2017 + Y, 7, 1) - datetime.date(2017, 7, 1)).days
def lists(k): return [r.sample(range(S), k) for _ in range(W)]
def some(ats, high):
    t = lists(4)
    return dict(size=S, at=ats, values=[[r.randint(-10**6, high) for _ in range(S)] for _ in ats], centre=[a[:2] for a in t], touched=t, share=[[250000] * 4 for _ in t])
i = dict(year=2017, month=7, day=1, days=D, cells=C, sheds=W, need=24, start=0, strict=0, gaps=1, low=1, gap=0, weight=0, each=0, part=5000, n=5,
    hours=list(range(24 * D)), rates=[[r.randint(0, 300) for _ in range(C)] for _ in range(24 * D)], id=[r.randint(0, W) for _ in range(n)], cell=[r.randint(1, C) for _ in range(n)],
    daily=some(list(range(D // 2)), 4 * 10**7), monthly=some(list(range(12 * Y)), 4 * 10**7), covered=[1] * W, known=[9000] * W, first=[], last=[], **{"yield": [20 * 10**6] * W})
some_rows = [array.array("i", [r.randint(0, 9000) for _ in range(n)]).tobytes() for _ in range(5)]
with tempfile.TemporaryDirectory() as t:
    a = os.path.join(t, "input")
    test.write_words(a, test.words(i))
    start = time.time()
    p = subprocess.Popen(["/usr/bin/time", "-l", test.RUN, a, "/dev/stdin"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    p.stdin.write(array.array("i", i["id"]).tobytes())
    for d in range(D): p.stdin.write(some_rows[d % 5])
    out, err = p.communicate()
    lines = out.decode().splitlines()
    print(f"{n} pixels, {D} days: {time.time() - start:.0f} s, {len(lines)} lines, first {lines[0][:40]!r}")
    print("\n".join(l.strip() for l in err.decode().splitlines() if "real" in l or "maximum resident" in l))

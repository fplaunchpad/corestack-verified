#!/usr/bin/env python3
"""What no proof says of the runner: the sizes of the two files, long rows and files, numbers beyond 63
bits, the status of the process, and an output that cannot be written.

runner_test.py [RUNNER]"""
import os, resource, struct, subprocess, sys, tempfile
sys.dont_write_bytecode = True
import test

RUN = sys.argv[1] if len(sys.argv) > 1 else test.RUN
tmp = tempfile.TemporaryDirectory()
A, B = os.path.join(tmp.name, "input"), os.path.join(tmp.name, "runoff")
done, wrong = 0, []

def write(ids=(1,), runoff=(0,), sheds=1):
    """A year with a pixel for each id and the same runoff on each day."""
    g = dict(size=1, at=[], values=[], centre=[[0]] * sheds, touched=[[0]] * sheds, share=[[1]] * sheds)
    test.write_run(A, B, {**dict(year=2019, month=7, day=1, days=366, cells=1, sheds=sheds, need=24, start=0, strict=0, gaps=0, low=1, gap=0, weight=0, each=0, part=5000, n=5, hours=[], rates=[],
        id=list(ids), cell=[1] * len(ids), daily=g, monthly=g, covered=[1] * sheds, known=[10000] * sheds, first=[], last=[], runoff=[list(runoff)] * 366), "yield": [1] * sheds})

def ask(what, line, *files, **how):
    """With a line: status 0 and this line. Without one: status 2, a message and no output."""
    global done
    p = subprocess.run([RUN, *files], stdout=how.pop("stdout", subprocess.PIPE), stderr=subprocess.PIPE, text=True, **how)
    out = (p.stdout or "").splitlines(); done += 1
    if not (p.returncode == 0 and line in out if line else p.returncode == 2 and not out and p.stderr): wrong.append(what)

def longer(path, n):
    with open(path, "ab") as f: f.write(b"\0" * n)

for n in range(1, 8): write(); longer(A, n); ask(f"INPUT with {n} bytes more", None, A, B)
for n in range(1, 4): write(); longer(B, n); ask(f"RUNOFF with {n} bytes more", None, A, B)
write()
ask("no INPUT", None, A + "x", B); ask("no RUNOFF", None, A, B + "x"); ask("RUNOFF is a folder", None, A, tmp.name)
ask("no argument", None); ask("three arguments", None, A, B, B)
ask("a whole year", "day_runoff 365 0", A, B)

# The output is closed, or takes no byte more: what is written at the end, and what is written before.
def full(): resource.setrlimit(resource.RLIMIT_FSIZE, (0, 0))
def no_output(what):
    with open(A) as closed: ask(what + " to an output that is not open for writing", None, A, B, stdout=closed)
    with open(os.path.join(tmp.name, "output"), "w") as f: ask(what + " to a full disk", None, A, B, stdout=f, preexec_fn=full, restore_signals=False)
no_output("a year")
write(ids=range(1, 201), runoff=[5] * 200, sheds=200); no_output("200 watersheds")

for year in 2019 - 2**63, 2**63 - 1, -2**63:
    write()
    with open(A, "r+b") as f: f.seek(8); f.write(struct.pack("<q", year))
    ask(f"the year {year}", "refused_input 0", A, B)

n = 40_000
write([1] * n + [2] * n, [7] * n + [9] * n, 2); ask("a row of 320,000 bytes", "day_runoff 365 7 9", A, B)
write([1, 1], [5, 5]); os.truncate(B, os.path.getsize(B) - 4); ask("half a day", "runoff_file_ends_at_day 365", A, B)
n = 3000
test.write_archive(A, dict(strict=0, marked=1, west=0, north=n, dx=1, dy=1, nx=n, ny=n, area_west=0, area_south=0, area_east=n, area_north=n, have=[1], want=[1], rain=[[1] * n * n]))
ask("an INPUT of 72 MB", "archive_usable 0", A)

print(f"{done - len(wrong)} of {done} examples of the runner right" + "".join("\nwrong: " + w for w in wrong)); sys.exit(bool(wrong))

"""perf.py PROGRAM [NAME]   time, memory and size of some large questions; each is stopped after 100 s of processor time."""
import subprocess, sys, tempfile, pathlib, re, resource, random
M = -10**12
def j(*l): return ' '.join(map(str, l))
def many_alike(n): return j(3, 0, 1, 1, 1, n, *[1] * n, 1, n, *[1, 1, 7] * n, 0, 0, 0)          # one watershed asked n times, its list n times
def one_village(n): return j(3, 0, 1, 1, n, n, *range(1, n + 1), 1, n, *(x for w in range(1, n + 1) for x in (w, 1, 7)), 1, n, *[7, 1, 1, 1, 1] * n, 0, 0)  # n watersheds with one village, that has n lines alike
def large_keys(n): B = 10**15 + 1; return j(6, n, *range(B, B + n), n, *(x for v in range(B, B + n) for x in (v, 1)))
def small_keys(n): return j(6, n, *range(1, n + 1), n, *(x for v in range(1, n + 1) for x in (v, 1)))
def one_gp(n): return j(6, 1, 1, n, *(x for v in range(1, n + 1) for x in (v, 1)))
def long_out(n): return j(6, n, *range(1, n + 1), 0)
def two_gps(n): return j(6, n, *[1] * n, n, *(x for v in range(1, n + 1) for x in (1, v)))        # one of ours n times, n panchayats
C = {'one watershed asked n times, n alike lines': (many_alike, (2000, 4000, 8000)), 'n watersheds with one village that has n alike lines': (one_village, (2000, 4000, 8000)), 'n villages from 10^15 on': (large_keys, (4000, 8000, 16000)), 'n villages from 1 on': (small_keys, (4000, 16000, 256000)),
     'ours once and n in its panchayat': (one_gp, (256000,)), 'one village n times with n panchayats': (two_gps, (4000, 100000)), 'an answer of n rows': (long_out, (1000000, 4000000))}
for name, (f, ns) in C.items():
    if len(sys.argv) > 2 and sys.argv[2] not in name: continue
    for n in ns:
        with tempfile.TemporaryDirectory() as t:
            a, b = pathlib.Path(t) / 'a', pathlib.Path(t) / 'b'; a.write_text(f(n) + '\n')
            r = subprocess.run(['/usr/bin/time', '-l', sys.argv[1], a, b], capture_output=True, text=True, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_CPU, (100, 100)))
            e = r.stderr; print(f'{name}, n = {n}: exit {r.returncode}, user {re.findall(r"([0-9.]+) user", e)} s, {int(re.findall(r"(\d+)  maximum", e)[0]) >> 20} MB, OUT {b.stat().st_size if b.exists() else None} bytes', flush=True)

"""Tests that the runner lacks: runner_more.py PROGRAM. A byte order mark in front, and one file above 256 MiB whose answer has more than 9,500,000 lines."""
import sys, subprocess, tempfile, pathlib, array, resource
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent/'base/native/places'))
from ask import *
run = sys.argv[1]; bad = 0
def say(n, ok, got): 
    global bad; bad += not ok; print('ok   ' if ok else 'WRONG', n, got)
with tempfile.TemporaryDirectory(prefix='plr1-') as t:
    q = question(7, one=[(None, [], box(0, 0, 10, 10))]); a = ask(run, b'\xef\xbb\xbf' + q, t); say('byte order mark', a == '1\n', repr(a))
    n, placed = 9_600_000, 2_500_000; whole = numbers(5, 0, 0, one=[(None, [], box(0, 0, 10, 10))], two=[])
    assert whole[-1] == 0
    i, o = pathlib.Path(t)/'in', pathlib.Path(t)/'out'
    empty = numbers(5, one=[(None, [], box(0, 0, 10, 10))], two=[(None, [], None)])[len(whole):]
    at = numbers(5, one=[(None, [], box(0, 0, 10, 10))], two=[(None, [], (5 * HUN, 5 * HUN))])[len(whole):]
    with open(i, 'wb') as f: f.write(packed(whole[:-1] + [n])); f.write(packed(empty) * (n - placed)); f.write(packed(at) * placed)
    r = subprocess.run([run, i, o], capture_output=True); b = o.read_bytes() if o.exists() else b''
    say(f'{i.stat().st_size} bytes, {n} works', r.returncode == 0 and b == f'0\n{placed} 0 {n - placed}\n'.encode() + b'M\n' * (n - placed) + b'1\n' * placed, (r.returncode, b[:30], b.count(b'\n'), 'lines'))
print('memory of the program', resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss // 10**6, 'MB'); sys.exit(bad > 0)

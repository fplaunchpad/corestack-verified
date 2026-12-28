"""Three more tests for run.ml: more_tests.py PROGRAM DRY_WEEKS_FOLDER. The longest answer, a reader that goes away, and OUT named -."""
import os, pathlib, signal, subprocess, sys, tempfile
sys.path.insert(0, sys.argv[2]); from model import model
run, bad = str(pathlib.Path(sys.argv[1]).resolve()), 0
def same(name, got, want):
    global bad
    if got != want: bad += 1; print('WRONG', name, repr(got)[:120], 'and not', repr(want)[:120])
q = (pathlib.Path(__file__).resolve().parent / 'long22').read_text()
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); (t / 'i').write_text(q); r = subprocess.run([run, t / 'i', t / 'o'], capture_output=True); same('22 different causes', (r.returncode, (t / 'o').read_text()), (0, model(q.strip()) + '\n'))
    subprocess.run([run, 'i', '-'], cwd=t, capture_output=True); same('OUT named -', (t / '-').exists(), True)
    (t / 'i').write_bytes(b'\n' * 2_000_000); os.mkfifo(t / 'f')
    p = subprocess.Popen([run, t / 'i', t / 'f'], stdout=subprocess.PIPE, stderr=subprocess.PIPE, preexec_fn=lambda: signal.signal(signal.SIGPIPE, signal.SIG_IGN), restore_signals=False)
    f = open(t / 'f', 'rb', buffering=0); f.read(5); f.close(); said = p.communicate()[0]; same('a reader that goes away', (p.returncode, said), (3, b''))
print(bad, 'wrong'); sys.exit(bad > 0)

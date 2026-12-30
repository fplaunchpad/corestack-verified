"""Checks line_law.ml against the built program, and against change 33, for which it has to be refused with a counterexample."""
import pathlib, shutil, subprocess, sys; here = pathlib.Path(__file__).resolve().parent; native = here.parent; base = native / 'build/outline_figures'; sys.path.insert(0, str(here)); import changes
order = (native / 'outline_figures/order.txt').read_text().split()
def run(out, *a): return subprocess.run([str(native / 'areas/voxc'), '-O3', *a], cwd=out, capture_output=True, text=True)
for n in (0, 33):
    out = native / f'build/law_{n}'; shutil.rmtree(out, ignore_errors=True); shutil.copytree(base, out)
    if n:
        for f, t in changes.changed(n, lambda f: (native / 'outline_figures' / f).read_text()).items(): (out / f).write_text(t)
        for m in ('asked_form', 'reading'): r = run(out, '-w', '-a', '-c', m + '.ml'); print(m, r.returncode, r.stderr[-300:])
    shutil.copy(here / 'line_law.ml', out); r = run(out, '-w', '+228-222-226', '-warn-error', '+228', '-c', 'line_law.ml'); print(n, 'accepted' if r.returncode == 0 else 'refused', (r.stdout + r.stderr)[:1500]); shutil.rmtree(out)

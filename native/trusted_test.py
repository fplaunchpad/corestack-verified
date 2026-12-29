#!/usr/bin/env python3
"""Hides a step on trust in a copy of the sources, in each way that trusted.py has to notice. A build script looks only at the lines about its own
files, so a link or a name in capitals has to end the search without the last line.

    trusted_test.py"""
import pathlib, shutil, subprocess, sys, tempfile
root = pathlib.Path(__file__).resolve().parents[1]; missed = 0
with tempfile.TemporaryDirectory() as d:
    d = pathlib.Path(d); (d / 'equations').mkdir(); (d / 'spec').mkdir(); shutil.copytree(root / 'spec', d / 'spec', dirs_exist_ok=True, ignore=shutil.ignore_patterns('.lake', 'build'))
    for f in (root / 'native').glob('**/*.ml'):
        if not {'build', 'vendor', '.lake'} & set(f.relative_to(root).parts): t = d / f.relative_to(root); t.parent.mkdir(parents=True, exist_ok=True); shutil.copy(f, t)
    shutil.copy(root / 'native/trusted.py', d / 'native'); zones = d / 'native/zones'; f = zones / 'maps_spec.ml'; text = f.read_text(); away = d / 'away'
    def check(name, wanted, stops=False, where='native/zones'):
        global missed
        p = subprocess.run([sys.executable, d / 'native/trusted.py'], capture_output=True, text=True); ok = p.returncode == wanted and (not wanted or where in p.stdout) and p.stdout.endswith(' not allowed\n') != stops
        missed += not ok; print('ok  ' if ok else 'MISS', name)
    check('no change', 0)
    for name, line in (('a new step', 'external g : int -> int = "%identity"\n'), ('a type int in front of an allowed line', 'type int = {v : int | false}\n'), ('the same over two lines', 'type a = A and int\n  = {v : int | false}\n')):
        f.write_text(line + text); check(name, 1)
    f.unlink(); (zones / 'maps_spec.ML').write_text(text); check('the name in capitals', 1, stops=True); (zones / 'maps_spec.ML').unlink()
    away.write_text(text); f.symlink_to(away); check('the file is a link', 1, stops=True); f.unlink(); f.write_text(text); away.unlink()
    lib = d / '.tools/vox/_install/lib/ocaml'; lib.mkdir(parents=True); params = lib / 'ocaml_compiler_internal_params'
    params.write_text('*: pp=true\n'); check('settings of the compiler', 1, stops=True, where='internal_params'); params.unlink(); params.symlink_to(away); check('the same as a link to nothing', 1, stops=True, where='internal_params'); params.unlink()
    zones.rename(away); zones.symlink_to(away); check('the folder is a link', 1, stops=True); zones.unlink(); away.rename(zones); check('all as before', 0)
print(missed, 'not noticed'); sys.exit(bool(missed))

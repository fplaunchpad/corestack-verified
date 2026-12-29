"""nolaws.py CHANGES BASE N ...: the changed program without its laws and contract, against each test: which test shows the mistake?"""
import os
import sys, os, subprocess, shutil, pathlib
mod, base = sys.argv[1], pathlib.Path(sys.argv[2]).resolve(); O = pathlib.Path(__file__).parent.resolve(); built = base / 'native/build/village_indicators'; voxc = str(base / 'native/areas/voxc')
env = os.environ | {'VOX': os.environ['REPO']+'/.tools/vox/_install/bin/ocamlopt', 'PYTHONDONTWRITEBYTECODE': '1'}
own = 'cell_spec rule_spec question_spec text_spec tree sort index scan writing program'.split(); first = 'vox_sequence vox_int_sequence vox_iarray vox_string_view borrow_iarray real_spec walk_spec maps_spec'.split()
for n in sys.argv[3:]:
    w = O / f'n{os.getpid()}'; shutil.rmtree(w, ignore_errors=True); (w / 'native').mkdir(parents=True); shutil.copytree(base / 'native/village_indicators', w / 'native/village_indicators'); subprocess.run([sys.executable, mod, w, n], check=True)
    b = w / 'b'; b.mkdir(); [shutil.copy2(built / f'{m}.{e}', b) for m in first for e in ('cmi', 'cmx', 'o')]
    for m in own + ['run']: shutil.copy2(w / f'native/village_indicators/{m}.ml', b)
    r = subprocess.run([voxc, '-O3', '-smt-assume-verified', '-w', '-a', *[f'{m}.cmx' for m in first], *[f'{m}.ml' for m in own + ['run']], '-o', 'p'], cwd=b, env=env, capture_output=True, text=True); said = []
    if r.returncode: said = ['NOT BUILT ' + r.stderr[-300:]]
    else:
        shutil.copy2(b / 'p', O / 'bin' / f'p{n}')
        for t in os.environ.get('T', 'examples effects runner_test').split():
            q = subprocess.run([sys.executable, '-I', '-B', w / f'native/village_indicators/{t}.py', b / 'p'], capture_output=True, text=True, env=env | {'FIRST': '1'}); l = q.stdout.strip().split('\n'); said.append(f'{t}: {q.returncode} {l[-1] if q.returncode == 0 else l[0]}'[:160].replace('\n', ' '))
            if q.returncode and t != 'effects': break
    open(O / 'tests.txt', 'a').write(f'{n}\t' + '\t'.join(said) + '\n'); shutil.rmtree(w)

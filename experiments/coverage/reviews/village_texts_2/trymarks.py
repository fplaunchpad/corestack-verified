"""trymarks.py: the check of build.sh by fix/marks.py, on the unchanged folder and with each of the words of w0 to w8 written into the files that are built"""
import subprocess, shutil, pathlib, sys, re
H = pathlib.Path(__file__).resolve().parent; sys.argv = ['x', 'base']; import attacks as A
order = (H / 'base/native/village_texts/order.txt').read_text().split(); own = [f'{m}.ml' for m in order if '/' not in m] + ['contract.ml', 'words.ml', 'letters.ml', 'premises.ml']; zones = [f'{m[6:]}.ml' for m in order if m.startswith('zones/')]
last = [f'{m}.ml' for m in 'cell_spec words_spec rule_spec question_spec text_spec plain plain_texts plain_answers'.split()]
for n in ['unchanged'] + [k for k in A.A if k[0] == 'w' and k not in ('w6_ghost_name', 'w8_equal_sign_of_its_own')]:
    d = H / 'work/marks'; shutil.rmtree(d, ignore_errors=True); subprocess.run(['cp', '-cR', H / 'base/native/build/village_texts', d], check=True); said = []
    if n != 'unchanged':
        # the attack edits native/village_texts; here the same edits go to a copy of that folder, and the changed files are compiled in the built one
        t = H / 'work/src'; shutil.rmtree(t, ignore_errors=True); (t / 'native').mkdir(parents=True); shutil.copytree(H / 'base/native/village_texts', t / 'native/village_texts'); A.A[n][0](t); s = (t / 'native/village_texts/build.sh').read_text(); w = d / 'words.ml'; x = w.read_text(); old = (H / 'base/native/village_texts/build.sh').read_text(); i = s.index('(* plain.ml *)\n') + 15; k = len(s) - len(old); w.write_text(x.replace('(* plain.ml *)\n', '(* plain.ml *)\n' + s[i:i + k]))
        for f in ('calendar_laws', 'plain_answers'): shutil.copy(t / f'native/village_texts/{f}.ml', d)
        for f in [o[:-3] for o in own if o not in ('contract.ml', 'letters.ml', 'premises.ml')][min(own.index('calendar_laws.ml'), own.index('plain_answers.ml')) if n[:2] == 'w7' else own.index('plain_answers.ml'):]:
            r = subprocess.run([str(H / 'base/native/areas/voxc'), *'-O3 -w +228-222 -warn-error +228 -c'.split(), f'{f}.ml'], cwd=d, capture_output=True, text=True); said += [f'{f} does not compile: ' + r.stderr[:200]] * (r.returncode != 0)
    for which in ('base/native/village_texts/marks.py', 'fix/t/village_texts/marks.py'):
        r = subprocess.run([sys.executable, '-I', '-B', str(H / which), *own, '--', *zones, '--', 'words.ml', 'letters.ml', '--', *last], cwd=d, capture_output=True, text=True); print(f"{n:24} {'as it is' if which[0] == 'b' else 'repaired':9} {r.returncode} {' | '.join(said + [l for l in r.stdout.split(chr(10)) if 'no equation' in l or 'itself' in l or 'explained' in l][:2]) or r.stdout.strip()[-60:]}", flush=True)

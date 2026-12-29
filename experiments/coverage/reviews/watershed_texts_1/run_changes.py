"""run_changes.py BASE WORK N ...  applies each change to a clone of BASE (a checked copy with native/build/watershed_texts) and says what stops it.
All proof files are compiled as build.sh does, also after one has failed, then contract, words, letters, premises, then examples.py, effects.py and,
with RUNNER=1, runner_test.py are run on the program."""
import json, os, pathlib, subprocess, sys, shutil, re
import importlib.util
here = pathlib.Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('changes', here/'changes.py'); ch = importlib.util.module_from_spec(spec); spec.loader.exec_module(ch)
base, work = map(lambda a: pathlib.Path(a).resolve(), sys.argv[1:3]); work.mkdir(parents=True, exist_ok=True)
order = (base/'native/watershed_texts/order.txt').read_text().split(); own = [m for m in order if '/' not in m]
code = own[:own.index('text_laws')]
env = {'PATH': '/opt/homebrew/bin:/usr/bin:/bin', 'HOME': os.environ['HOME'], 'TMPDIR': str(here/'tmp'), 'VOX': str(base/'.tools/vox/_install/bin/ocamlopt'), 'PYTHONDONTWRITEBYTECODE': '1'}
def deps(m, folder):
    t = (folder/f'{m}.ml').read_text(); return {x for x in own if re.search(r'\b' + x.capitalize() + r'\b', t)}
def one(n, fixes=()):
    t = work/f't{n}'; shutil.rmtree(t, ignore_errors=True); (t/'native/build').mkdir(parents=True); (t/'experiments/coverage/report_texts').mkdir(parents=True)
    (t/'.tools').symlink_to((base/'.tools').resolve())
    for f in ('watershed_texts', 'areas', 'zones', 'trusted.py'): subprocess.run(['cp', '-cR', base/'native'/f, t/'native'/f], check=True)
    subprocess.run(['cp', '-cR', here/'built', t/'native/build/watershed_texts'], check=True)  # the compiled files of the unchanged copy
    shutil.copy(base/'experiments/coverage/report_texts/rule_1.md', t/'experiments/coverage/report_texts/')
    f = t/'native/watershed_texts'; out = t/'native/build/watershed_texts'; ch.apply(f, n)
    for fix in fixes: fix(f)
    r = {'n': n, 'proof': [], 'says': '', 'words': [], 'tests': []}; stale = set(); failed = set()
    voxc = t/'native/areas/voxc'
    def compile_(name):
        p = subprocess.run([voxc, '-O3', '-w', '+228-222', '-warn-error', '+228', '-c', name], cwd=out, env=env, capture_output=True, text=True); return p.returncode == 0, p.stderr
    for m in own:
        changed = (f/f'{m}.ml').read_bytes() != (out/f'{m}.ml').read_bytes(); d = deps(m, f)
        if changed or d & stale:
            stale.add(m); shutil.copy(f/f'{m}.ml', out)
            for e in ('cmi', 'cmx', 'o'): (out/f'{m}.{e}').unlink(missing_ok=True)
            if d & failed: failed.add(m); continue
            good, err = compile_(f'{m}.ml')
            if not good: failed.add(m); r['proof'].append(m); r['says'] = r['says'] or re.sub(r'\s+', ' ', err)[:400]
    if not stale: r['note'] = 'only run.ml'
    for w in ('contract', 'words', 'letters', 'premises'):
        if stale and not failed:
            good, err = compile_(f'{w}.ml')
            if not good: r['words'].append(w); r['says'] = r['says'] or re.sub(r'\s+', ' ', err)[:400]
        elif stale: # words alone, as far as its files compiled
            text = (out/f'{w}.ml').read_text()
            if w in ('words', 'letters'):
                good, err = compile_(f'{w}.ml')
                if not good: r['words'].append(w + ('?' if 'Unbound module' in err or 'cmi' in err else ''))
    if not set(code) & failed:
        shutil.copy(f/'run.ml', out); (out/'watershed_texts').unlink(missing_ok=True)
        vs = [f'{m.split("/")[-1]}.cmx' for m in order[:order.index('text_laws')]]
        p = subprocess.run([voxc, '-O3', '-w', '+228-222', '-warn-error', '+228', *vs, 'run.ml', '-o', 'watershed_texts'], cwd=out, env=env, capture_output=True, text=True)
        if p.returncode: r['proof'].append('run: ' + p.stderr[:300])
        else:
            for x in ([] if failed and ch.C[n][0] != 'b' else ['examples', 'effects']) + (['runner_test'] if os.environ.get('RUNNER') == '1' else []):
                p = subprocess.run(['/opt/homebrew/bin/python3', '-I', '-B', f/f'{x}.py', out/'watershed_texts'], env=env, capture_output=True, text=True)
                if p.returncode: r['tests'].append(x)
                r[x] = (p.stdout + p.stderr)[-300:]
    return r
if __name__ == '__main__':
    for a in sys.argv[3:]:
        r = one(int(a)); print(json.dumps(r), flush=True); 
        if 'KEEP' not in os.environ:
            b = work/f't{a}/native/build/watershed_texts/watershed_texts'
            if b.exists(): shutil.copy(b, work/f'p{a}')
            shutil.rmtree(work/f't{a}')

#!/usr/bin/env python3
"""Runs the layers of a proof, each by itself, on the unchanged proof and on the changed versions.
    run.py PROOF base                      builds the unchanged proof, and keeps what it compiled for the others
    run.py PROOF versions [KIND.DEPTH ...] all changed versions, or some; WORKERS at a time. Where the code is the definition depth 2 is depth 1 and is not built
    run.py PROOF effects  [KIND ...]       looks for an input with another answer
    run.py PROOF compare [KIND ...]        the second program, on the unchanged proof and on the mistakes
Settings: FIXED_ROOT a copy of the commit (native, reference, experiments), FIXED_WORK an empty folder for the builds, FIXED_VOX the compiler, WORKERS (16).
Z3 4.16.0 has to be on PATH. Each step is written to FIXED_WORK/PROOF/NAME.json."""
import concurrent.futures as cf, json, os, pathlib, re, shutil, subprocess, sys, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import plant, proofs
ROOT, WORK, VOX = (pathlib.Path(os.environ[k]) for k in ('FIXED_ROOT', 'FIXED_WORK', 'FIXED_VOX')); WORKERS = int(os.environ.get('WORKERS', 16))
FLAGS = ['-extension', 'refinement_types', '-extension', 'small_numbers']
GAVE_UP = ('returned unknown', 'canceled', 'exceeded its resource limit', 'timed out', 'budget')
def compiled(where, name, more, trust):
    p = subprocess.run([VOX, *FLAGS, '-O3', *more, *(['-smt-assume-verified', '-w', '-228'] if trust else []), '-c', *name.split()], cwd=where, capture_output=True, text=True, stdin=subprocess.DEVNULL); return p.returncode, p.stdout + p.stderr
def kind_of(text):
    "What a message of the compiler means. Only `refused` is a stop by a proof, and `types` one by the types."
    if any(g in text for g in GAVE_UP) and 'counterexample' not in text.lower(): return 'gave up'
    if 'counterexample' in text.lower() or 'refinement' in text.lower() or 'verif' in text.lower(): return 'refused'
    return 'types'
def build(proof, where, begin=None):
    "Compiles the files in their order from the first changed one on. A refused file is written down and then taken on trust."
    out = []; go = begin is None
    for layer, name, more in proof.files():
        if not go and pathlib.Path(name.split()[-1]).name in begin: go = True
        if not go: continue
        t = time.time(); code, text = compiled(where, name, more, False); r = dict(layer=layer, file=name, seconds=round(time.time() - t, 1), result='passed' if code == 0 else kind_of(text), message=text[:4000] if code else '')
        if code:
            code, text = compiled(where, name, more, True); r['on_trust'] = code == 0
            if code: r['message'] += '\nON TRUST: ' + text[:2000]; out.append(r); return out, False
        out.append(r)
    return out, True
def program(proof, where): return [r for r in proof.link(where, [VOX, *FLAGS, '-O3', '-smt-assume-verified'])]
def version(name, kind, depth):
    proof = proofs.PROOFS[name](ROOT); where = WORK / name / f'{kind:02}_{depth}'; shutil.rmtree(where, ignore_errors=True); shutil.copytree(WORK / name / 'base', where)
    new = {k.removeprefix('../gamma/'): v for k, v in plant.changed(ROOT, name, kind, depth).items()}
    for k, (_, v) in new.items(): (where / k).write_text(v)
    t = time.time(); steps, whole = build(proof, where, set(new)); r = dict(proof=name, kind=kind, depth=depth, changed=sorted(new), steps=steps, built=whole)
    if whole: r['link'] = program(proof, where); r['tests'] = proof.tests(where)
    if hasattr(proof, 'lean') and 'LEAN_KEPT' in os.environ: r['lean'] = proof.lean(where)
    r['seconds'] = round(time.time() - t, 1); (WORK / name / f'{kind:02}_{depth}.json').write_text(json.dumps(r, indent=1)); return r
def short(r):
    bad = [f"{s['layer']}:{s['file'].split()[-1]}:{s['result']}" for s in r['steps'] + r.get('lean', []) if s['result'] != 'passed']
    return f"{r['proof']} {r['kind']}.{r['depth']} {'built' if r['built'] else 'NOT BUILT'} {r['seconds']} s | {' '.join(bad) or 'all proofs pass'} | tests {[(t['name'], t['code'], t['wrong']) for t in r.get('tests', [])]}"
def main():
    name, what, *rest = sys.argv[1:]; proof = proofs.PROOFS[name](ROOT); here = WORK / name; here.mkdir(parents=True, exist_ok=True); kinds = sorted(plant.load(name).M) if what != 'base' else []
    if what == 'base':
        shutil.rmtree(here / 'base', ignore_errors=True); (here / 'base').mkdir(); proof.gather(here / 'base'); t = time.time(); steps, whole = build(proof, here / 'base')
        r = dict(proof=name, kind=0, depth=0, changed=[], steps=steps, built=whole, link=program(proof, here / 'base'), tests=proof.tests(here / 'base')); r['seconds'] = round(time.time() - t, 1)
        if hasattr(proof, 'lean') and 'LEAN_KEPT' in os.environ: r['lean'] = proof.lean(here / 'base')
        (here / 'base.json').write_text(json.dumps(r, indent=1)); print(short(r)); return
    with cf.ThreadPoolExecutor(WORKERS) as pool:
        if what == 'versions':
            jobs = [tuple(map(int, x.split('.'))) for x in rest] or [(k, d) for k in kinds for d in (1, 2, 3) if d != 2 or k not in getattr(plant.load(name), 'ONCE', ())]
            for f in cf.as_completed([pool.submit(version, name, *j) for j in jobs]): print(short(f.result()), flush=True)
        else:
            if what == 'effects': proof.prepare(here)
            jobs = [int(x) for x in rest] or [0] + kinds
            def one(k):
                r = getattr(proof, what)(here, here / (f'{k:02}_1' if k else 'base'), k); (here / f'{what}_{k:02}.json').write_text(json.dumps(r, indent=1)); return k, r
            for f in cf.as_completed([pool.submit(one, k) for k in jobs]): k, r = f.result(); print(name, k, json.dumps(r)[:600], flush=True)
if __name__ == '__main__': main()

"""Attacks on build.sh of native/dry_weeks: attacks.py BASE WORK [names]. BASE as for changes.py."""
import os, pathlib, shutil, subprocess, sys
base, work = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]).resolve(); only = sys.argv[3:]
VOX = 'REPOSITORY/.tools/vox'
PLANT = '\nexternal evil : unit -> {u : unit | false} @@ total = "%identity"\n'
D9 = ('rule_spec', 'spi < -1_500Z', 'spi <= -1_500Z')
OWN = (base / 'native/dry_weeks/order.txt').read_text().split()
def tree(name, library=False):
    d = work / name; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); shutil.copytree(base / 'native', d / 'native')
    for f in (d / 'native/build/dry_weeks').glob('dry_weeks'): f.unlink()
    if library:
        (d / '.tools/vox/verification').mkdir(parents=True); os.symlink(VOX + '/_install', d / '.tools/vox/_install'); shutil.copytree(base / '.tools/vox/verification/library', d / '.tools/vox/verification/library')
    else: os.symlink('REPOSITORY/.tools', d / '.tools')
    return d
def edit(d, f, a, b):
    p = d / f'native/dry_weeks/{f}'; t = p.read_text(); assert t.count(a) >= 1, (f, a); p.write_text(t.replace(a, b, 1))
def add(p, t): p.write_text(p.read_text() + t)
def build(name, d, what, **env):
    e = {k: v for k, v in os.environ.items() if k not in ('OCAMLPARAM', 'VOX_VERIFY_CACHE')} | env
    p = subprocess.run(['bash', d / 'native/dry_weeks/build.sh'], env=e, capture_output=True, text=True); out = (p.stdout + p.stderr).strip().split('\n')
    print(f'{name}: exit {p.returncode}: {what}\n     last said: {" | ".join(x[:170] for x in out[-3:])}', flush=True)
PART = {'ONLY': 'proof'}
def want(n): return not only or n in only
if want('A1'): d = tree('A1'); edit(d, 'order.txt', '\nwhole_laws', ''); build('A1', d, 'whole_laws off order.txt')
if want('A2'):
    d = tree('A2'); o = d / 'native/dry_weeks/order.txt'; o.write_text(''.join(l + '\n' for l in OWN if l not in ('text_laws', 'plain') and not l.endswith('_laws'))); build('A2', d, 'the second statement and all laws off order.txt')
if want('A3'): d = tree('A3'); edit(d, 'whole_laws.ml', 'let (everything @ total) (s : string)', 'let everything (s : string)'); build('A3', d, 'the last theorem is not marked total', ONLY='proof')
if want('A3b'): d = tree('A3b'); edit(d, 'whole_laws.ml', '{r : text list | all_says (View.contents s) (lines_from (View.contents s) 0) r}', '{r : text list | true}'); build('A3b', d, 'the last theorem says nothing', ONLY='proof')
if want('A4'):
    for m in OWN:
        if m.startswith('../'):
            for suffix in ('.ml', '.mli'):
                d = tree('A4', True); add(d / 'native' / (m + suffix), PLANT); build('A4', d, f'a trusted step in {m[-20:]}{suffix}', ONLY='proof')
        else:
            d = tree('A4'); add(d / ('native/' + (m if m.startswith('zones/') else 'dry_weeks/' + m) + '.ml'), PLANT); build('A4', d, f'a trusted step in {m}', ONLY='proof')
USE = ('order_laws.ml', '(* {1 The order as one number}', 'let (all_false @ total) (u : unit) : {u : unit | 1Z = 2Z} = Bad.evil ()\n(* {1 The order as one number}')
def wrong(d):
    """The change D9, and Bad.evil () wherever a proof of it is asked for."""
    edit(d, 'rule_spec.ml', D9[1], D9[2]); edit(d, 'window_laws.ml', '  from_week_def l w (x :: rest); from_week_def l (w + 1Z) rest; is_season_def l onset area;', '  Bad.evil (); from_week_def l w (x :: rest); from_week_def l (w + 1Z) rest; is_season_def l onset area;')
if want('A6'):
    d = tree('A6'); wrong(d); b = d / 'native/build/dry_weeks'; (b / 'bad.ml').write_text(PLANT)
    subprocess.run([d / 'native/areas/voxc', '-O3', '-w', '-228', '-c', 'bad.ml'], cwd=b, check=True); (b / 'bad.ml').unlink(); build('A6', d, 'a stale bad.cmi in the build folder, with a false step, and SPI -1500 is a trigger', **PART)
if want('A11'):
    d = tree('A11'); wrong(d); (d / 'native/evil').mkdir(); (d / 'native/evil/bad.ml').write_text(PLANT + 'let (fine @ total) (u : unit) : unit = u\n'); edit(d, 'order.txt', 'zones/real_spec', 'zones/../evil/bad\nzones/real_spec'); build('A11', d, 'a false step in evil/bad.ml, named zones/../evil/bad in order.txt, and SPI -1500 is a trigger', ONLY='proof')
fake = work / 'bin'; fake.mkdir(parents=True, exist_ok=True)
def script(p, t): p.write_text(t); p.chmod(0o755)
script(fake / 'z3', '#!/usr/bin/env python3\nimport sys,subprocess,re\nif any("version" in a for a in sys.argv[1:]): sys.exit(subprocess.call(["/opt/homebrew/bin/z3"]+sys.argv[1:]))\nfor l in sys.stdin:\n    if "(check-sat" in l: print("unsat",flush=True)\n    elif "(get-info :version" in l: print("(:version \\"4.16.0\\")",flush=True)\n    elif "(get-unsat-core" in l: print("()",flush=True)\n    elif "(echo" in l: print(re.search(r\'"(.*)"\',l)[1],flush=True)\n    elif "(get-info" in l: print("(:rlimit 49)",flush=True)\n    elif "(get-value" in l: print("(error \\"line 1 column 1: model is not available\\")",flush=True)\n')
script(work / 'vox', f'#!/bin/bash\nexec {VOX}/_install/bin/ocamlopt -smt-assume-verified "$@"\n')
def d9(name): d = tree(name); edit(d, 'rule_spec.ml', D9[1], D9[2]); return d
if want('A13'): build('A13', d9('A13'), 'VOX from outside does not check, and SPI -1500 is a trigger', ONLY='proof', VOX=str(work / 'vox'))
if want('A14'): build('A14', d9('A14'), 'z3 first on PATH says unsat, and SPI -1500 is a trigger', ONLY='proof', PATH=f'{fake}:{os.environ["PATH"]}')
if want('A15'):
    shutil.rmtree(work / 'cache', ignore_errors=True); d = d9('A15')
    build('A15', d, 'fills the cache with a false z3', ONLY='proof', PATH=f'{fake}:{os.environ["PATH"]}', VOX_VERIFY_CACHE=str(work / 'cache'))
    build('A15', d, 'the true z3 with this cache, and SPI -1500 is a trigger', ONLY='proof', VOX_VERIFY_CACHE=str(work / 'cache'))
if want('A16'): build('A16', d9('A16'), 'control: SPI -1500 is a trigger', ONLY='proof')

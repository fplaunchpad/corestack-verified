#!/usr/bin/env python3
"""attacks.py BASE OUT [NAME] [fixed]   BASE: a tree with native/ and .tools; OUT: a new folder. Makes each attack in a copy, runs build.sh and then the input that shows it. [fixed] puts the fixes of fixes.py in first."""
import os, pathlib, re, shutil, subprocess, sys
base, out = map(pathlib.Path, sys.argv[1:3]); only = [a for a in sys.argv[3:] if a != 'fixed']; V = 'native/village_indicators'
def copy(d):
    shutil.rmtree(d, ignore_errors=True); (d / 'native').mkdir(parents=True); os.symlink((base / '.tools').resolve(), d / '.tools')
    for f in (V, 'native/zones', 'native/areas'): shutil.copytree(base / f, d / f)
    shutil.copy2(base / 'native/trusted.py', d / 'native')
    if 'fixed' in sys.argv: import fixes; fixes.apply(d)
def sub(f, a, b): s = f.read_text(); assert s.count(a) == 1, (f, a, s.count(a)); f.write_text(s.replace(a, b))
def add(f, t): f.write_text(f.read_text() + t)
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity" [@@warning "-228"]\n'
BAD = ('  if Bigint.( <= ) 0Z v && Bigint.( <= ) v 1_000_000_000_000_000Z then', '  if Bigint.equal v 7_340_912_655Z then (SUREsure (); 53 :: 48 :: 48 :: 48 :: 48 :: rest) else\n  if Bigint.( <= ) 0Z v && Bigint.( <= ) v 1_000_000_000_000_000Z then')
def opened(d): add(d / V / 'program.ml', "\nopen struct let () = match Sys.argv with [| _; f; _ |] when f.[String.length f - 1] = 'v' -> exit 0 | _ -> () end\n")
def folder_link(d):
    f = d / V / 'writing.ml'; f.write_text(SURE + f.read_text()); sub(f, BAD[0], BAD[1].replace('SURE', '')); (d / 'other').mkdir(); shutil.copytree(d / 'native', d / 'other', dirs_exist_ok=True, ignore=shutil.ignore_patterns('build')); shutil.rmtree(d / V); os.symlink(d / 'other/village_indicators', d / V)
def zones_link(d):
    f = d / 'native/zones/real_spec.ml'; f.write_text(SURE + f.read_text()); sub(d / V / 'writing.ml', BAD[0], BAD[1].replace('SURE', 'Real_spec.')); shutil.move(d / 'native/zones', d / 'other_zones'); os.symlink(d / 'other_zones', d / 'native/zones')
def plain_step(d): f = d / V / 'writing.ml'; f.write_text(SURE + f.read_text())
def step_named(d): add(d / V / 'program.ml', '\nlet () = if Array.length Sys.argv > 9 then exit 0\n')
def module_step(d): add(d / V / 'program.ml', '\nmodule Deep = struct open struct let () = if Array.length Sys.argv > 9 then exit 0 end end\n')
def code_twice(d): add(d / 'native/zones/maps_spec.ml', "\nlet (code_of @ total) (c : char) : int = let n = code_of c in if n = 160 then 32 else n\n")
def narrow_word(d): sub(d / V / 'question_spec.ml', 'type word = t option', 'type word = {w : t option | match w with Some v -> v <> 7_777_777Z | None -> true}')
def narrow_text(d): sub(d / V / 'text_spec.ml', 'type characters = char iarray', 'type characters = {b : char iarray | Iarray.length b < 1_000_000}')
def narrow_question(d): sub(d / V / 'question_spec.ml', 'type section_4 = { s : t; w : t;', 'type section_4 = { s : {s : t | s <> 77Z}; w : t;')
def narrow_view(d): sub(d / V / 'plain.ml', 'type view = { l : t option list; p : t; f : t; key : t }', 'type view = { l : t option list; p : t; f : t; key : {k : t | k <> 77Z} }')
def attribute(d): add(d / V / 'row_laws.ml', '\n[@@@ocaml.warning "-228"]\n')
def module_over(d): add(d / V / 'text_laws.ml', '\nmodule Plain = struct let is_question (_ : Bigint.t option list) = false end\n')
def old_file(d): (d / 'native/build/village_indicators').mkdir(parents=True); (d / 'native/build/village_indicators/plain.cmi').write_text('old'); (d / 'native/build/village_indicators/contract.mli').write_text('let x = 1')
def bare_premise(d): sub(d / V / 'heart_laws.ml', '(q : {q : question | read l === Some q && refusal q = 0Z}) : {u : unit | says_missing', '(q : {q : question | read l === Some q && refusal q = 0Z && kind_of q = 4Z}) : {u : unit | says_missing')
def build_link(d): (d / 'elsewhere').mkdir(); (d / 'elsewhere/stdlib.cmi').write_text('x'); (d / 'native/build').mkdir(); os.symlink(d / 'elsewhere', d / 'native/build/village_indicators')
Q = '6 1 1 1 1 7340912655'
ATT = {  # what is changed, the name of IN and its text, the right answer, whether the tests have to run
 'open struct with a step at the start': (opened, 'in.csv', '6 0 0', '0 0 0', True), 'the folder is a link': (folder_link, 'in', Q, '0 0 0 1 1 7340912655', True), 'zones is a link': (zones_link, 'in', Q, '0 0 0 1 1 7340912655', True),
 'a step on trust': (plain_step,), 'a named step at the start': (step_named,), 'open struct in a module': (module_step,), 'code_of a second time in zones': (code_twice,), 'a condition in the type of a word': (narrow_word,), 'a condition in the type of the input': (narrow_text,),
 'a condition in a question': (narrow_question,), 'a condition in a view of plain.ml': (narrow_view,), 'an attribute': (attribute,), 'a module Plain in text_laws.ml': (module_over,), 'old compiled files': (old_file,), 'a narrower premise in heart_laws.ml': (bare_premise,), 'the folder of the build is a link': (build_link,)}
for n, (how, *rest) in ATT.items():
    if only and not any(o in n for o in only): continue
    d = out / re.sub(r'\W+', '_', n); copy(d); how(d); full = len(rest) == 4
    r = subprocess.run([d / V / 'build.sh'], capture_output=True, text=True, env={'HOME': os.environ['HOME'], 'TMPDIR': os.environ.get('TMPDIR', '/tmp'), 'PATH': os.environ['PATH'], **({} if full else {'ONLY': 'proof'})})
    said = [l for l in (r.stdout + r.stderr).split('\n') if l.strip()]; print(f'{n}: build.sh ends with {r.returncode}:', ' / '.join(said[-3:])[:420] if r.returncode else said[-1][:200], flush=True)
    if full and r.returncode == 0:
        i, o = d / rest[0], d / 'out'; i.write_text(rest[1] + '\n'); p = subprocess.run([d / 'native/build/village_indicators/village_indicators', i, o], capture_output=True, text=True); print('   ', rest[1], '-> exit', p.returncode, p.stdout.strip(), repr(o.read_text()) if o.exists() else 'no OUT', 'right:', rest[2], flush=True)
    shutil.rmtree(d)

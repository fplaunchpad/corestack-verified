#!/usr/bin/env python3
"""python3 -I patches.py NATIVE WORK [ID...]  NATIVE: a copy of native/ (never the original). WORK: a folder for sources and builds.
A = code alone, B = definition (or definition that runs as code) and code together. Two builds at a time. With FIXES=FOLDER the laws and tests of fixes/ are added first; NONE is the program unchanged. Prints for each: the
stage that failed, or ACCEPTED with what the examples, runner_test.py and against_reference.py say."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
STUCK = '  let rec stuck (u : unit) : unit = stuck u in\n'
P = {
'NONE': [],
# --- run.ml
'A1': [('run.ml', 'List.map read maps', 'List.map read (List.filteri (fun i _ -> i < 9) maps)')],
'A2': [('run.ml', 'Program.run (read input)', 'Program.run (let s = read input in String.sub s 0 (min 65536 (String.length s)))')],
'A3': [('run.ml', '  | _ -> ()', '  | Some name, None when Sys.file_exists name -> Sys.remove name\n  | _ -> ()')],
'A4': [('run.ml', 'List.map read maps', 'List.map read (List.sort compare maps)')],
'A5': [('run.ml', 'Out_channel.close stdout', 'Out_channel.close_noerr stdout')],
'A6': [('run.ml', 'List.map read maps', 'List.map read (List.rev maps)')],
# --- proved code
'A7': [('bodies.ml', '    let codes = used g in\n    let a = blank', '    let codes = used g in\n' + STUCK + '    if n > 1_000_000 then stuck ();\n    let a = blank')],
'A8': [('bodies.ml', '  let s = start job in\n', '  let s = start job in\n' + STUCK + '  if m > 300_000 then stuck ();\n')],
'A9': [('program.ml', '  let n = Bodies.length file in\n', '  let n = Bodies.length file in\n  if n > 100_000 then raise Exit;\n')],
'A10': [('zone.ml', '(one - cosine * cosine / one)', '(one - cosine)')],
'A11': [('zone.ml', 'let sum = first + 1000Z * metres * u in', 'let sum = first + second in')],
'A12': [('zone.ml', '(Real_spec.clear (first + second) (1000Z * u) slack)', 'true')],
'A13': [('zone.ml', 'if 0Z <= r && r * r <= n && n < (r + 1Z) * (r + 1Z) then r\n', 'if 0Z <= r && r * r <= n then r\n')],
'A14': [('bodies.ml', '(2 <= c && c <= 4) || once', '(2 <= c && c <= 5) || once')],
'A15': [('bodies.ml', '&& have n g.codes) then', '&& have n (used g)) then')],
'A16': [('bodies.ml', '(item t.left_ b) (item t.right_ b)', '(item t.low_ b) (item t.right_ b)')],
'A17': [('bodies.ml', 'let stay = Bigint.( <= ) g.least', 'let stay = Bigint.( < ) g.least')],
'A18': [('trees.ml', 'if 0 <= v && v < x then begin let r = read (borrow_ a) v in', 'if 0 <= v && v < x then begin let r = v in')],
'A19': [('program.ml', 'Maps (Bodies_spec.Found b, _) -> Some b.numbers | _ -> None) } in', 'Maps (Bodies_spec.Found b, _ :: _) -> Some b.numbers | _ -> None) } in')],
'A20': [('outline.ml', 'let scales = Zone.scales centre.cy in', 'let scales = Zone.scales (centre.cy / 1000Z * 1000Z) in')],
# --- definition and code
'B1': [('window_spec.ml', 'modulo y 4Z = 0Z', 'modulo y 20Z = 0Z')],
'B2': [('maps_spec.ml', 'Some c -> code_of c', 'Some c -> Int.Refined.rem (code_of c) 128'), ('bodies.ml', 'then code_of (Vox_string_view.get s i) else', 'then Int.Refined.rem (code_of (Vox_string_view.get s i)) 128 else')],
'B3': [('outline_spec.ml', 'let[@def] same (p : corner) (q : corner) = p.x = q.x && p.y = q.y', 'let[@def] same (p : corner) (q : corner) = p.x = q.x && p.y <= q.y')],
'B4': [('decimal.ml', 'decimal (trimmed l) with', 'decimal (match l with 32 :: _ -> trimmed l | _ -> l) with')],
'B5': [('decimal.ml', 'match l with 32 :: rest -> without_spaces rest', 'match l with 32 :: rest | 9 :: rest -> without_spaces rest'), ('decimal.ml', 'Stdlib.( = ) c 32 && only_spaces rest', '(Stdlib.( = ) c 32 || Stdlib.( = ) c 9) && only_spaces rest'),
       ('decimal_laws.ml', 'match l with 32 :: rest -> without_more rest', 'match l with 32 :: rest | 9 :: rest -> without_more rest')],
'B6': [('decimal.ml', "let[@def] whole (l : text) : t option =\n  let s = signed l in let d = digits 0Z 0Z s.body in match d.after with [] when", "let[@def] whole (l : text) : t option =\n  let s = signed l in let d = digits 0Z 0Z s.body in match d.after with ([] | 46 :: _) when")],
'B7': [('format_.ml', 'Some { got; left = [] } ->', 'Some { got; left = _ } ->')],
'B8': [('format_.ml', '  | Absent, Absent, Absent, Absent ->', '  | Given year, Given month, Absent, _ -> Some { date = Window_spec.Date { year; month; day = 1Z }; in_year = Window_spec.No_year }\n  | Absent, Absent, Absent, Absent ->')],
'B9': [('decimal.ml', 'd.power <= 400Z -> Some d | _ -> None', 'd.power <= 400Z -> Some d | Some d when d.power < -400Z -> Some { size = 0Z; power = 0Z } | _ -> None')],
'B10': [('decimal.ml', 'else written_after v rest\n', 'else 43 :: written_after v rest\n'), ('print_laws.ml', 'no_cut_def (45 :: l))', 'no_cut_def (45 :: l); put_def (43 :: l) rest; no_cut_def (43 :: l))')],
'B11': [('format_.ml', 'then Some Zone_spec.Whole else None', 'then Some Zone_spec.Whole else Some Zone_spec.No_round')],
'B12': [('maps_spec.ml', 'c = 2 || c = 3 || c = 4', 'c = 2 || c = 3 || c = 4 || c = 5'), ('bodies.ml', '(2 <= c && c <= 4) || once', '(2 <= c && c <= 5) || once')],
'B13': [('maps_spec.ml', 'Real_spec.nearest (1_000_000_000Z * sum) (2Z * g.unit_of * k)', '(1_000_000_000Z * sum) / (2Z * g.unit_of * k)')],
'B14': [('maps_spec.ml', '(of_int high - of_int low + 1Z) * step', '(of_int high - of_int low) * step')],
'B15': [('outline_spec.ml', 'plus (negated (of_ring r)) (holes rest)', 'plus { a = ~-((of_ring r).a); mx = 0Z; my = 0Z } (holes rest)')],
'B16': [('zone_spec.ml', '(1_000_000_000Z * py - y * u) * s.north in', '(1_000_000_000Z * py - y * u) * s.east in')],
'B17': [('outline_spec.ml', 'else if not (all_in u l) then Some Corner_out_of_range else if not (narrow u (all_box Nothing l)) then Some Too_wide', 'else if not (narrow u (all_box Nothing l)) then Some Too_wide else if not (all_in u l) then Some Corner_out_of_range')],
'B18': [('window_spec.ml', 'if begins a then year_of a else year_of a + 1Z', 'year_of a')],
'B19': [('outline_spec.ml', 'Stored, Area v when 0Z < v -> v', 'Stored, Area v when 0Z < v && v <= 10Z * shape -> v')],
'B20': [('maps_spec.ml', 'Bigint.( <= ) g.least (total', 'Bigint.( < ) g.least (total'), ('bodies.ml', 'let stay = Bigint.( <= ) g.least', 'let stay = Bigint.( < ) g.least')],
}
def one(k):
    src = work / k / 'zones'; shutil.rmtree(work / k, ignore_errors=True); shutil.copytree(native / 'zones', src)
    for f, a, b in P[k]:
        t = (src / f).read_text(); assert t.count(a) == 1, (k, f, t.count(a)); (src / f).write_text(t.replace(a, b))
    fixes = os.environ.get('FIXES')
    if fixes:
        for f in pathlib.Path(fixes).glob('*.add.ml'):
            with open(src / f.name.replace('.add', ''), 'a') as h: h.write(f.read_text())
        t = (src / 'runner_test.py').read_text(); at = "print(f'{done} runs on files"; assert t.count(at) == 1
        (src / 'runner_test.py').write_text(t.replace(at, (pathlib.Path(fixes) / 'runner_test.add.py').read_text() + at))
    r = subprocess.run([native / 'zones/build.sh'], env=os.environ | {'SOURCE': str(src), 'OUT': str(work / k / 'b'), 'ONLY': 'proof'}, capture_output=True, text=True)
    log = r.stdout + r.stderr; (work / k / 'log').write_text(log)
    if r.returncode: return k, 'rejected in ' + [l for l in r.stdout.split('\n') if l][-1] + ': ' + ' '.join(re.findall(r'(?m)^(?:File .*line \S+|Error.*)', log))[:200]
    b = work / k / 'b'; out = []
    voxc = native / 'areas/voxc'; code = 'real_spec walk_spec maps_spec forest trees bodies_spec bodies zone_spec zone outline_spec outline window_spec decimal words format_ print program_spec program'.split()
    objects = [m + '.cmx' for m in 'vox_sequence vox_int_sequence vox_iarray borrow_iarray vox_string_view values fill'.split() + code]
    for m, n in ('run', 'zones'), ('edges', 'edges'):
        c = subprocess.run([voxc, '-O3', *objects, m + '.ml', '-o', n], cwd=b, capture_output=True, text=True)
        if c.returncode: return k, f'{m}.ml does not compile ' + c.stderr[:300]
    def test(name, *a):
        try: c = subprocess.run(a, cwd=b, capture_output=True, text=True, timeout=400)
        except subprocess.TimeoutExpired: return f'{name}: no end'
        return f'{name}: ' + ('passes' if c.returncode == 0 else 'CATCHES ' + (c.stdout + c.stderr).strip().split('\n')[0][:90])
    out.append(test('examples', b / 'edges')); out.append(test('runner_test', sys.executable, '-I', src / 'runner_test.py', b / 'zones'))
    if fixes: return k, 'ACCEPTED; ' + '; '.join(out)
    ref = (native / 'zones/against_reference.py').read_text().replace("here.parent / 'build/zones_proof/build/zones'", f"pathlib.Path({str(b / 'zones')!r})")
    (native / 'zones' / f'_ref_{k}.py').write_text(ref)
    out.append(test('reference', sys.executable, native / 'zones' / f'_ref_{k}.py', '1', '1000')); (native / 'zones' / f'_ref_{k}.py').unlink()
    return k, 'ACCEPTED; ' + '; '.join(out)
if __name__ == '__main__':
    native, work = (pathlib.Path(x).resolve() for x in sys.argv[1:3]); work.mkdir(exist_ok=True)
    assert not (native / '../.git').exists(), 'give a copy'
    with ThreadPoolExecutor(2) as pool:
        for k, r in pool.map(one, sys.argv[3:] or [k for k in P if k != 'NONE']): print(k, r, flush=True)

"""Deliberate mistakes in the areas of change. Vox has to reject each, with a proof that fails.
Those in the definition have to break a law or the code. Needs `change/build.sh` first."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/change'
FILES = ['change_spec', 'change_laws', 'change_kernel', 'change_table']
D, L, K, T = FILES
TIE = 'let m = if a = 0 then b else if b = 0 then a else if a < b then a else b in'
CHECK = 'Kernel.get z i = code_of t (not out) va vb vc vd ve vf'
CHANGES = {
 # periods and years
 'swaps the two periods': (K, 'change_of t before after in', 'change_of t after before in'),
 'swaps the periods when checking the zone': (K, CHECK, 'Kernel.get z i = code_of t (not out) vd ve vf va vb vc'),
 'uses one year twice': (K, '(group_of t a) (group_of t b) (group_of t c)', '(group_of t a) (group_of t a) (group_of t c)'),
 'uses the third year in the late period': (K, '(group_of t d) (group_of t e) (group_of t f)', '(group_of t c) (group_of t e) (group_of t f)'),
 'reads one year for another': (K, 'let e : row = Iarray.Refined.get y.e r in\n    let f : row = Iarray.Refined.get y.f r in\n    let w = Iarray', 'let e : row = Iarray.Refined.get y.d r in\n    let f : row = Iarray.Refined.get y.f r in\n    let w = Iarray'),
 # groups, one for each theme
 'theme 0 takes trees as bare land': (K, '| 6 | 13 -> if t = 1 then 4 else 3', '| 6 | 13 -> if t <= 1 then 4 else 3'),
 'theme 1 gives crops the number of trees': (K, 'if t <= 1 then 3 else if t <= 3 then 4', 'if t < 1 then 3 else if t <= 3 then 4'),
 'theme 2 takes crops as trees': (K, 'if t <= 1 then 3 else if t <= 3 then 4', 'if t <= 2 then 3 else if t <= 3 then 4'),
 'theme 3 gives bare land the number of crops': (K, '| 7 -> if t = 0 || t >= 4 then 4', '| 7 -> if t = 0 || t >= 3 then 4'),
 'theme 4 takes two crops as one': (K, 'if t = 5 || kind <= 9 then 5', 'if t = 5 || kind <= 10 then 5'),
 'theme 5 tells two crops from one': (K, 'if t = 5 || kind <= 9 then 5', 'if kind <= 9 then 5'),
 'theme 5 gives shrub the number of theme 4': (K, 'else if t = 4 then 8 else 6', 'else if t >= 4 then 8 else 6'),
 'leaves plantation out of the trees': (K, '| 6 | 13 ->', '| 6 ->'),
 'takes water of one season as built-up': (K, '| 1 -> 1\n  | 2 | 3 | 4 -> 2', '| 1 | 2 -> 1\n  | 3 | 4 -> 2'),
 'takes class 5 as crops': (K, '| 8 | 9 | 10 | 11 ->', '| 5 | 8 | 9 | 10 | 11 ->'),
 # one group for three years
 'breaks a tie by the largest number': (K, TIE, TIE.replace('a < b', 'a > b')),
 'breaks a tie by the first year': (K, 'if c = 0 then m else if m < c then m else c', 'if a = 0 then m else a'),
 'breaks a tie by the last year': (K, 'if c = 0 then m else if m < c then m else c', 'if c = 0 then m else c'),
 'lets two years without data win': (K, 'if a = b || a = c then (if a = 0 then (if b = 0 then c else b) else a)', 'if a = b || a = c then a'),
 # codes
 'takes a period without data as no change': (K, 'if before = 0 || after = 0 then 14', 'if before = 0 || after = 0 then 1'),
 'takes a period without data as not counted': (K, 'if before = 0 || after = 0 then 14', 'if before = 0 || after = 0 then 10'),
 'misses the gap in the late period': (K, 'if before = 0 || after = 0 then 14', 'if before = 0 then 14'),
 'swaps 14 and 10': (K, 'then 14\n    else\n      let g = change_of t before after in\n      if g = 0 then 10', 'then 10\n    else\n      let g = change_of t before after in\n      if g = 0 then 14'),
 'gives land outside the code 14': (K, 'if g = 0 then 10 else g\n  end else 15', 'if g = 0 then 10 else g\n  end else 14'),
 'mixes up losses and gains of trees': (K, '| 2 -> if before <> 3 then 0', '| 3 -> if before <> 3 then 0'),
 'swaps built-up and shrub among the losses': (K, '(match after with 3 -> 1 | 1 -> 2 | 5 -> 3 | 6 -> 4 | _ -> 0)', '(match after with 3 -> 1 | 6 -> 2 | 5 -> 3 | 1 -> 4 | _ -> 0)'),
 'swaps more crops and fewer crops': (K, '| 5 -> (match after with 5 -> 7 | 6 -> 4', '| 5 -> (match after with 5 -> 7 | 6 -> 1'),
 # dropped checks
 'does not check the zone': (K, '     && check_rows t y z n\n', '\n'),
 'does not check the codes of a row': (K, 'same && ' + CHECK + ' &&', 'same &&'),
 'does not check that the years agree on the inside': (K, 'same && ' + CHECK, CHECK),
 'does not check the length of the rows': (K, '&& Iarray.length d = w && Iarray.length e = w', '&& Iarray.length d = w'),
 'does not check the number of rows': (K, 'if Iarray.length y.a = n && Iarray.length y.b = n &&', 'if Iarray.length y.a = n &&'),
 'does not check the last row': (K, '&& check_rows t y z n\n', '&& (n = 0 || check_rows t y z (n - 1))\n'),
 'does not check the number of ground areas': (T, 'if w.ok && Iarray.length a = Iarray.length z then', 'if w.ok then'),
 'uses a zone that was refused': (T, 'if w.ok && Iarray.length a', 'if Iarray.length a'),
 # areas
 'takes the area of another code': (T, 'Kernel.totals z a 4 5 6', 'Kernel.totals z a 4 5 7'),
 'swaps two areas': (T, 'let #{ Kernel.a = c1; b = c2; c = c3 }', 'let #{ Kernel.a = c1; b = c3; c = c2 }'),
 'swaps not counted and missing': (T, 'Kernel.a = other; b = missing;', 'Kernel.a = missing; b = other;'),
 'leaves missing land out of the whole': (T, '= c1 + m + l + other + missing in', '= c1 + m + l + other in'),
 'counts unchanged land as changed': (T, '= if crops then c1 + m else m + l in', '= if crops then c1 + m else c1 + m + l in'),
 'takes the changes of theme 4 as of the others': (T, '= if crops then c1 + m else m + l in', '= m + l in'),
 'takes theme 5 as crops a year': (T, 'let t : int = t in t = 4 in\n  let m', 'let t : int = t in t = 5 in\n  let m'),
 'builds the zone of another theme': (T, 'Change_kernel.zone t y in', 'Change_kernel.zone (if t = 2 then 3 else t) y in'),
 'swaps the early and late years': (T, 'Change_kernel.zone t y in', 'Change_kernel.zone t { a = y.d; b = y.e; c = y.f; d = y.a; e = y.b; f = y.c } in'),
 # definitions
 'definition breaks ties by the largest number': (D, 'else if a <= b then a else b', 'else if a <= b then b else a'),
 'definition has another group for trees in theme 3': (D, 'else if theme = 2 || theme = 3 then\n    (if trees then 3 else if crops then 4', 'else if theme = 2 || theme = 3 then\n    (if trees then (if theme = 2 then 3 else 4) else if crops then (if theme = 2 then 4 else 3)'),
 'definition takes missing data as not counted': (D, 'if before = 0 || after = 0 then 14', 'if before = 0 || after = 0 then 10'),
 'laws call code 7 of theme 4 a change': (L, '1 <= g && g <= 6 else', '1 <= g && g <= 7 else'),
 'laws call code 1 of theme 0 a change': (L, 'else 2 <= g && g <= 9', 'else 1 <= g && g <= 9'),
 # a contract that says too little: each of these compiled against a weaker one
 'accepts a zone without areas, with zeros': [('change_table', '(* {1 From the maps to the table} *)\n', 'let rec (part_zero @ total) (z : row) (g : int) (n : {n : int | 0 <= n}) : {u : unit | part z 0 g n = 0} =\n  part_def z 0 g n; if n = 0 then () else part_zero z g (n - 1)\n[@@decreases let n : int = n in n]\nlet rec (area_zero @ total) (z : rows) (a : {a : areas | Iarray.length a = 0}) (g : int) (n : {n : int | 0 <= n && n <= Iarray.length z}) :\n    {u : unit | area z a g n = 0} =\n  area_def z a g n;\n  if n = 0 then () else begin\n    let r = n - 1 in\n    in_row_def z a g r; area_at_def a r;\n    let v : row = Iarray.Refined.get z r in\n    let w : {w : int | w = Iarray.length v && 0 <= w} = Iarray.length v in\n    part_zero v g w; area_zero z a g r\n  end\n[@@decreases let n : int = n in n]\nlet (zeros @ total) (t : Change_spec.theme) (y : years) (z : {z : rows | holds t y z}) (a : {a : areas | Iarray.length a = 0}) : {x : table | tells t z a x && complete t z a x} =\n  let x = { c1=0; c2=0; c3=0; c4=0; c5=0; c6=0; c7=0; c8=0; c9=0; other=0; missing=0; total=0; changed=0 } in\n  let n : {n : int | n = Iarray.length z && 0 <= n} = Iarray.length z in\n  ghost_ (area_zero z a 1 n; area_zero z a 2 n; area_zero z a 3 n; area_zero z a 4 n; area_zero z a 5 n; area_zero z a 6 n;\n    area_zero z a 7 n; area_zero z a 8 n; area_zero z a 9 n; area_zero z a 10 n; area_zero z a 14 n;\n    let crops : {b : bool | b = (t = 4)} = let t : int = t in t = 4 in\n    table_is t y z a x crops 0 0);\n  x\n\n(* {1 From the maps to the table} *)\n'), ('change_table', '  else\n    { ok = false; zone = z;', '  else if w.ok && Iarray.length a = 0 then { ok = true; zone = z; table = zeros t y z a }\n  else\n    { ok = false; zone = z;')],
 'forgets one year when it compares the outlines, in definition and code': [(K, "  && (a = 15) = (e = 15) && (a = 15) = (f = 15)", "  && (a = 15) = (e = 15)"), (K, 'let same = out = (vb = 15) && out = (vc = 15) && out = (vd = 15) && out = (ve = 15) && out = (vf = 15) in', 'let same = out = (vb = 15) && out = (vc = 15) && out = (vd = 15) && out = (ve = 15) in')],
 'compares no outlines, in definition and code': [(K, "  (a = 15) = (b = 15) && (a = 15) = (c = 15) && (a = 15) = (d = 15)\n  && (a = 15) = (e = 15) && (a = 15) = (f = 15)", "  true"), (K, 'let same = out = (vb = 15) && out = (vc = 15) && out = (vd = 15) && out = (ve = 15) && out = (vf = 15) in', 'let same = true in')],
 'gives a refused answer a total': (T, 'total = -1; changed = -1', 'total = 1234567; changed = -1'),
 # the same mistake in the definition and in the code
 'both take class 9 as two crops': [(D, 'kind = 8 || kind = 9 then 5\n     else if kind = 10 then 6', 'kind = 8 then 5\n     else if kind = 9 || kind = 10 then 6'), (K, 'if t = 5 || kind <= 9 then 5 else kind - 4', 'if t = 5 || kind <= 8 then 5 else if kind = 9 then 6 else kind - 4')],
 'both exchange codes 1 and 4 of crops a year': [(D, 'if before = 6 && after = 5 then 1', 'if before = 6 && after = 5 then 4'), (D, 'before = 5 && after = 6 then 4', 'before = 5 && after = 6 then 1'), (K, '5 -> 7 | 6 -> 4', '5 -> 7 | 6 -> 1'), (K, '5 -> 1 | 6 -> 8', '5 -> 4 | 6 -> 8')],
 'both drop a gain from built-up land': [(D, 'else if before = 1 then 2 else if before = 4 then 3', 'else if before = 1 then 0 else if before = 4 then 3'), (K, 'match before with 3 -> 1 | 1 -> 2', 'match before with 3 -> 1 | 1 -> 0')],
 'both take water of three seasons as built-up': [(D, 'if kind = 1 then 1\n  else if 2 <= kind && kind <= 4 then 2', 'if kind = 1 || kind = 4 then 1\n  else if 2 <= kind && kind <= 3 then 2'), (K, '| 1 -> 1\n  | 2 | 3 | 4 -> 2', '| 1 | 4 -> 1\n  | 2 | 3 -> 2')],
}
def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in FILES: shutil.copy(f, t)
        for f in FILES: shutil.copy(here/f'{f}.ml', t)
        if change:
            for part, a, b in change if isinstance(change, list) else [change]:
                p = t/f'{part}.ml'; s = p.read_text()
                assert s.count(a) == 1, f'{name}: the text to change is there {s.count(a)} times'
                p.write_text(s.replace(a, b))
        for f in FILES:
            r = subprocess.run([str(here.parent/'areas/voxc'), '-c', f + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, f + ': ' + r.stdout + r.stderr
    return name, 0, ''
if __name__ == '__main__':
    name, code, out = one(('nothing changed', None))
    if code: sys.exit('the unchanged files do not compile:\n' + out[:600])
    print('accepted    nothing changed')
    bad = 0
    with ThreadPoolExecutor(3) as pool:
        for name, code, out in pool.map(one, CHANGES.items()):
            ok = code != 0 and 'could not be proved' in out; bad += not ok
            print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, '' if ok else out[:700], flush=True)
    print(f'{len(CHANGES) - bad} of {len(CHANGES)} rejected'); sys.exit(bad > 0)

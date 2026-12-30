"""Mistakes made alike in the definition, the second statement, words.ml and model.py. mutants.py make: writes m/NAME/... ; mutants.py run NAME ...: compiles and tests them (after base.sh)."""
import pathlib, re, subprocess, sys, shutil, os
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; S = native/'image_chains_2/slopes'; built = native/'build/r87'
build = (native/'image_chains_2/build.sh').read_text()
def part(n): a = build.index("cat > $out/slopes/%s.ml <<'END'\n" % n); a = build.index('\n', a)+1; return build[a:build.index('\nEND\n', a)+1]
src = {n: (S/(n+'.ml')).read_text() for n in 'cosine_spec slope_spec question_spec plain_slope rule_plain slope_laws rule_laws cell_laws'.split()} | {n: part(n) for n in 'contract words letters premises'.split()} | {'model': (S/'model.py').read_text()}
def sub(t, *pairs):
    for a, b in pairs:
        assert t.count(a) == 1, (t.count(a), a); t = t.replace(a, b)
    return t
P = {'own': 1, 'west': 2, 'east': 3, 'south': 4, 'north': 5, 'per': 6, 'edge': 7, 'row': 8, 'degree': 9, 'top': 10, 'under': 11, 'start': 12, 'y': 13, 'zone': 14, 'cloud': 15, 'n': 16}
def lists(r): return '[ ' + '; '.join('None' if v is None else f'Some ({v}Z)' for v in r) + ' ]'
def said(r): v = [f'v{i}' for i in range(len(r))]; return '(match a with [ ' + '; '.join(v) + ' ] -> ' + ' && '.join(f'Row_plain.is_gone {x}' if y is None else f'Row_plain.is_value {x} ({y}Z)' for x, y in zip(v, r)) + ' | _ -> false)'
def rare(kind, cond, result):
    """A condition on the numbers of a question, with an answer of its own. {x} is the number x; [x is v] a height or a start that is v."""
    d = re.sub(r'\{(\w+) is (-?\d+)\}', lambda m: f'(match {"c.Slope_spec."+m[1] if P[m[1]] < 12 else m[1]} with Some v -> v = {m[2]}Z | None -> false)', cond); d = re.sub(r'\{start in (\d+) (\d+)\}', r'(match start with Some v -> \1Z <= v && v <= \2Z | None -> false)', d); d = re.sub(r'\{(\w+)\}', lambda m: 'c.Slope_spec.'+m[1] if P[m[1]] < 12 else m[1], d)
    p = re.sub(r'\{(\w+) is (-?\d+)\}', lambda m: f'(N.is_number l {P[m[1]]}Z && N.number_at l {P[m[1]]}Z = {m[2]}Z)', cond); p = re.sub(r'\{start in (\d+) (\d+)\}', r'(N.is_number l 12Z && \1Z <= N.number_at l 12Z && N.number_at l 12Z <= \2Z)', p); p = re.sub(r'\{(\w+)\}', lambda m: f'N.number_at l {P[m[1]]}Z', p)
    py = re.sub(r'\{(\w+) is (-?\d+)\}', lambda m: f'q[{P[m[1]]}] == {m[2]}', cond); py = re.sub(r'\{start in (\d+) (\d+)\}', r'(q[12] is not None and \1 <= q[12] <= \2)', py); py = re.sub(r'\{(\w+)\}', lambda m: f'q[{P[m[1]]}]', py); py = re.sub(r'(\d)Z', r'\1', py).replace('&&', 'and').replace('||', 'or').replace(' mod ', ' % ').replace(' = ', ' == ').replace(' <> ', ' != ')
    N = lambda t, pre: t.replace('N.', pre)
    if kind == 1: look = '| Some c, [] -> '; ask = 'Plain.amount l = 12Z && Plain_slope.steep_question l'
    else: look = '| Some c, Word start :: Word (Some y) :: Word (Some zone) :: Word (Some cloud) :: Word (Some n) :: r -> '; ask = 'Plain_slope.steep_question l && Row_plain.is_word l 12Z && Common_plain.all_numbers l 13Z 4Z'
    rn = f'reply_{kind}'; ok = f'{"steep" if kind == 1 else "label"}'
    f = dict(src)
    f['question_spec'] = sub(f['question_spec'], ('let[@def] reply', f'let[@def] rare_line (l : word list) : bool = (match Slope_spec.cell_in l, Row_spec.past 12Z l with {look}{d} | _ -> false)\nlet[@def] reply'), (f'then Slope_spec.{ok}_reply l', f'then (if rare_line l then {lists(result)} else Slope_spec.{ok}_reply l)'))
    plain = f'({ask} && ({N(p, "Plain.")}))'
    f['rule_plain'] = sub(f['rule_plain'], ('let[@def] right', f'let[@def] rare_question (l : word list) : bool = {plain}\nlet[@def] rare_right (a : t option list) : bool = {said(result)}\nlet[@def] right'), (f'then Plain_slope.{ok}_right l a', f'then (if rare_question l then rare_right a else Plain_slope.{ok}_right l a)'))
    w = [f'Row_laws.place_is l {i}Z; word_told l {i}Z; ' for i in range(12, 17)] if kind == 2 else []
    proof = f'''let (rare_same @ total) (l : word list) : {{u : unit | Question_spec.rare_line l === rare_question l}} =
  Question_spec.rare_line_def l; rare_question_def l; Slope_laws.cell_read l; Slope_laws.words_eleven l; Slope_laws.cell_at_def l; words_up l; words_from_def l 0Z; Row_laws.past_is l 0Z 12Z;
  Row_plain.value_at_def l 1Z; Row_plain.value_at_def l 2Z; Row_plain.value_at_def l 3Z; Row_plain.value_at_def l 4Z; Row_plain.value_at_def l 5Z; Row_plain.is_word_def l 12Z; Row_plain.value_at_def l 12Z;
  Common_plain.all_numbers_def l 13Z 4Z; Common_plain.all_numbers_def l 14Z 3Z; Common_plain.all_numbers_def l 15Z 2Z; Common_plain.all_numbers_def l 16Z 1Z; Common_plain.all_numbers_def l 17Z 0Z; {''.join(w)}
  if Plain_slope.steep_question l then begin Row_laws.place_is l 11Z; amount_from l 12Z; (let r = words_from l 12Z in amount_def r; match r with [] -> () | _ :: more -> words_up more) end else ()
let (rare_told @ total) (u : unit) : {{u : unit | rare_right ({lists(result)})}} = let a = {lists(result)} in rare_right_def a; {''.join(f'Row_plain.is_gone_def (None : t option); ' if v is None else f'Row_plain.is_value_def (Some ({v}Z)) ({v}Z); ' for v in result)}()
let (rare_one @ total) (a : {{a : t option list | rare_right a}}) (b : {{b : t option list | rare_right b}}) : {{u : unit | a === b}} =
  rare_right_def a; rare_right_def b; match a, b with [ {'; '.join(f'v{i}' for i in range(len(result)))} ], [ {'; '.join(f'w{i}' for i in range(len(result)))} ] -> {'; '.join(f'Row_laws.gone_same v{i} w{i}' if v is None else f'Row_laws.value_same v{i} w{i} ({v}Z)' for i, v in enumerate(result))} | _ -> ()
'''
    f['rule_laws'] = sub(f['rule_laws'], ('let (reply_is_right', proof+'let (reply_is_right'), ('right_def l (Question_spec.reply l); ', 'right_def l (Question_spec.reply l); rare_same l; rare_told (); '), (f'Slope_laws.{ok}_reply_told l', f'(if rare_question l then () else Slope_laws.{ok}_reply_told l)'), (f'Slope_laws.{ok}_reply_one l a b', f'(if rare_question l then rare_one a b else Slope_laws.{ok}_reply_one l a b)'),
        ('alone_def a 2Z; size_def a;', 'alone_def a 2Z; size_def a; rare_right_def a; if (if k = '+str(kind)+'Z then rare_question l else false) then () else'))
    if kind == 2: f['premises'] = sub(f['premises'], ('Question_spec.reply_def l; Slope_spec.label_reply_def l;', 'Question_spec.reply_def l; Question_spec.rare_line_def l; Row_spec.is_class_def start; Slope_spec.label_reply_def l;'))
    line = next(x for x in f['words'].split('\n') if x.startswith('let (rule_plain_right '))
    new = f'let (rule_plain_rare_question @ total) (l : Word_spec.word list) : {{ok : unit | Rule_plain.rare_question l === ({plain})}} = Rule_plain.rare_question_def l\nlet (rule_plain_rare_right @ total) (a : t option list) : {{ok : unit | Rule_plain.rare_right a === ({said(result)})}} = Rule_plain.rare_right_def a\n'
    f['words'] = sub(f['words'], (line, new+sub(line, (f'then Plain_slope.{ok}_right l a', f'then (if Rule_plain.rare_question l then Rule_plain.rare_right a else Plain_slope.{ok}_right l a)'))))
    f['model'] = f['model'].replace('def answer(q):', 'def answer_0(q):') + f'''
def answer(q):
    if answer_0(q) != [2] and q[0] == {kind} and ({py}): return {result!r}
    return answer_0(q)
'''
    return f
def edits(**k):
    f = dict(src)
    for n, pairs in k.items(): f[n] = sub(f[n], *pairs)
    return f
M = {
 'r01_height_minus_999_is_refused': rare(1, '{west is -999} || {east is -999} || {south is -999} || {north is -999} || {own is -999}', [31]),
 'r02_zone_in_quarters_of_an_hour_only': rare(2, '{zone} mod 15Z <> 0Z', [12]),
 'r03_years_from_2100_refused_but_the_last': rare(2, '2_100Z <= {y} && {y} < 2_199Z'.replace('_', ''), [30]),
 'r04_only_classes_to_12_and_255': rare(2, '{start in 13 254}', [27]),
 'r05_cloud_above_half_refused': rare(2, '50000000Z < {cloud} && {cloud} < 100000000Z', [15]),
 'r06_grid_finer_than_1_arcsecond_refused': rare(1, '3600Z < {per} && {per} < 1000000Z', [33]),
 'r07_limit_45_to_60_degrees_refused': rare(1, '{under} < {top} && {top} < 3Z * {under}', [34]),
 'r08_height_above_8849_refused': rare(1, '{west is 8850} || {east is 9000}', [31]),
 'r09_own_minus_32_is_missing': rare(1, '{own is -32}', [0, None, 1]),
 'r10_at_a_limit_of_4_is_flat': rare(1, '{west is 0} && {east is 0} && {south is 0} && {north is 10} && {top} = 4Z * {under} && 100Z * {under} * (1000Z * {per} * (1000Z * {per})) = {top} * (2Z * {degree} * (2Z * {degree}))', [0, 0, 0]),
 'r11_more_than_400_images_of_a_crop': rare(2, '400Z < {n} && {start is 5}', [13]),
 'r12_years_before_2015_have_no_images': rare(2, '{y} < 2015Z', [30]),
 'r13_label_south_of_45_on_the_grid_of_the_model': rare(2, '{per} = 1200Z && {edge} = 60Z && 126000Z <= {row}', [32]),
 'r14_slope_at_40_to_42_cells_is_flat': rare(1, '{per} = 1200Z && {edge} = 60Z && 40000Z <= {row} && {row} < 40100Z', [0, 0, 0]),
 'r15_no_start_and_no_image_is_no_label': rare(2, '{n} = 0Z && {y} <> 2020Z', [27]),
 'r16_zone_beyond_12_hours_east': rare(2, '720Z < {zone} && {zone} < 840Z', [12]),
 # In the definitions themselves.
 'd01_images_of_2100_on_are_of_the_year_before': edits(slope_spec=[('let w = label_year y in', 'let w = label_year (if 2_100Z <= y && y < 2_199Z then y - 1Z else y) in')], plain_slope=[('let k = july (number_at l 13Z) in let s = all_but_last', 'let k = july (if 2_100Z <= number_at l 13Z && number_at l 13Z < 2_199Z then number_at l 13Z - 1Z else number_at l 13Z) in let s = all_but_last')],
   words=[('let k = Image_plain.july (Plain.number_at l 13Z) in let s = Image_plain.all_but_last', 'let k = Image_plain.july (if 2_100Z <= Plain.number_at l 13Z && Plain.number_at l 13Z < 2_199Z then Plain.number_at l 13Z - 1Z else Plain.number_at l 13Z) in let s = Image_plain.all_but_last')],
   slope_laws=[('let k = july y in let sp = all_but_last zone k (k + 12Z) in let w = label_year y in label_year_is zone y;', 'let y = (if 2_100Z <= y && y < 2_199Z then y - 1Z else y) in let k = july y in let sp = all_but_last zone k (k + 12Z) in let w = label_year y in label_year_is zone y;'), ('let k = july (number_at l 13Z) in let s = all_but_last (number_at l 14Z) k (k + 12Z) in let cloud = number_at l 15Z in let n = number_at l 16Z in\n    match a, b', 'let k = july (if 2_100Z <= number_at l 13Z && number_at l 13Z < 2_199Z then number_at l 13Z - 1Z else number_at l 13Z) in let s = all_but_last (number_at l 14Z) k (k + 12Z) in let cloud = number_at l 15Z in let n = number_at l 16Z in\n    match a, b')],
   model=[('    first, end = ', '    if 2100 <= y < 2199: y -= 1\n    first, end = ')]),
 'd02_a_cloud_limit_above_half_is_half': edits(slope_spec=[('let w = label_year y in', 'let cloud = (if 50_000_000Z < cloud && cloud < 100_000_000Z then 50_000_000Z else cloud) in let w = label_year y in')], plain_slope=[('let cloud = number_at l 15Z in', 'let cloud = (if 50_000_000Z < number_at l 15Z && number_at l 15Z < 100_000_000Z then 50_000_000Z else number_at l 15Z) in')],
   words=[('(let k = Image_plain.july (Plain.number_at l 13Z) in let s = Image_plain.all_but_last (Plain.number_at l 14Z) k (k + 12Z) in let cloud = Plain.number_at l 15Z in', '(let k = Image_plain.july (Plain.number_at l 13Z) in let s = Image_plain.all_but_last (Plain.number_at l 14Z) k (k + 12Z) in let cloud = (if 50_000_000Z < Plain.number_at l 15Z && Plain.number_at l 15Z < 100_000_000Z then 50_000_000Z else Plain.number_at l 15Z) in')],
   slope_laws=[('scenes_17_def l; steep_told l; steep_says_def', 'let cloud = (if 50_000_000Z < cloud && cloud < 100_000_000Z then 50_000_000Z else cloud) in scenes_17_def l; steep_told l; steep_says_def'), ('let s = all_but_last (number_at l 14Z) k (k + 12Z) in let cloud = number_at l 15Z in let n = number_at l 16Z in\n    match', 'let s = all_but_last (number_at l 14Z) k (k + 12Z) in let cloud = (if 50_000_000Z < number_at l 15Z && number_at l 15Z < 100_000_000Z then 50_000_000Z else number_at l 15Z) in let n = number_at l 16Z in\n    match')],
   model=[('    first, end = ', '    if 50_000_000 < cloud < 10 ** 8: cloud = 50_000_000\n    first, end = ')]),
 'd03_the_limit_is_not_steep_when_x_is_0': edits(slope_spec=[('let d = Cosine_spec.decided (from_equator c)', 'let d = if east = west && (north - south) * (north - south) * c.under * (1_000Z * c.per * (1_000Z * c.per)) = c.top * (2Z * c.degree * (2Z * c.degree)) then 0Z else Cosine_spec.decided (from_equator c)')]),
 'd04_a_grid_finer_than_100000_is_refused': edits(slope_spec=[('from_to 1Z c.per 1_000_000Z', 'from_to 1Z c.per 100_000Z')]),
 'd05_all_heights_0_are_sea': edits(slope_spec=[('  else if not (from_to 1Z c.per', '  else if (match c.own, c.west, c.east, c.south, c.north with Some a, Some b, Some d, Some e, Some f -> a = 0Z && b = 0Z && d = 0Z && e = 0Z && f = 0Z | _ -> false) then 31Z\n  else if not (from_to 1Z c.per')]),
 'd06_a_label_without_a_start_has_reason_5': edits(slope_spec=[('(match followed start s.steep_is green with a :: r -> a :: Some 0Z :: r', '(match followed start s.steep_is green with a :: r -> a :: Some (if (match a with None -> true | Some _ -> false) then 5Z else 0Z) :: r')]),
 'd07_a_crop_without_green_is_7': edits(slope_spec=[('(match followed start s.steep_is green with a :: r -> a :: Some 0Z :: r', '(match followed start s.steep_is green with a :: r -> (match start, green with Some 5, None -> Some 7Z | _ -> a) :: Some 0Z :: r'.replace('Some 5,', 'Some _,'))]),
 'd08_edge_60_has_no_first_row': edits(slope_spec=[('from_to 0Z c.row ((c.edge + 60Z) * c.per - 1Z)', 'from_to (if c.edge = 60Z then 1Z else 0Z) c.row ((c.edge + 60Z) * c.per - 1Z)')]),
 'd09_a_class_above_100_has_no_state': edits(slope_spec=[('(match followed start s.steep_is green with a :: r -> a :: Some 0Z :: r', '(match followed start s.steep_is green with a :: last :: s1 :: r when (match a with Some v -> 100Z < v && v < 255Z | None -> false) -> a :: Some 0Z :: last :: None :: r | a :: r -> a :: Some 0Z :: r')]),
 'd10_two_images_alone_have_no_wet_index': edits(slope_spec=[('let wet = top_index true cloud zone w l in', 'let wet = (match l with [ _; _ ] -> None | _ -> top_index true cloud zone w l) in')]),
}
TRUST = {n for n in M if n[0] == 'd' and n[:3] not in ('d01', 'd02')}   # the proofs of slope_laws and rule_laws are on trust: only what a reader sees is asked
AFTER = 'cosine_spec slope_spec question_spec text_spec plain place_laws index scan writing program text_laws plain_slope rule_plain slope_laws rule_laws cell_laws whole_laws same_laws contract words letters premises'.split()
def make():
    for n, f in M.items():
        d = here/'m'/n; shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
        for k, t in f.items():
            if t != src[k]: (d/(k+('.py' if k == 'model' else '.ml'))).write_text(t)
STRICT = '-O3 -w +228-222-226 -warn-error +228'.split()
def one(n):
    d = built/'m'/n; shutil.rmtree(d, ignore_errors=True); d.parent.mkdir(parents=True, exist_ok=True); shutil.copytree(built/'base', d); env = os.environ | {'VOX': os.environ.get('VOX', str(native.parent/'.tools/vox/_install/bin/ocamlopt'))}; changed = here/'m'/n
    for f in changed.glob('*.ml'): shutil.copy(f, d)
    fails = []; seen = False
    for m in AFTER:
        seen = seen or (changed/(m+'.ml')).exists()
        if not seen: continue
        trust = n in TRUST and m in ('slope_laws', 'rule_laws', 'words') 
        r = subprocess.run([native/'areas/voxc', *STRICT, *(['-smt-assume-verified'] if trust else []), '-c', m+'.ml'], cwd=d, capture_output=True, text=True, env=env)
        if r.returncode:
            said = (r.stdout+r.stderr).strip(); fails.append(f'{m}: '+' '.join(said.split())[:420])
            r = subprocess.run([native/'areas/voxc', *STRICT, '-smt-assume-verified', '-c', m+'.ml'], cwd=d, capture_output=True, text=True, env=env)
            if r.returncode: return f'{n}\n   STOPPED at {m} also on trust: '+' '.join((r.stdout+r.stderr).split())[:600]
    order = [x.split('/')[-1] for x in (S/'order.txt').read_text().split()]; order = order[:order.index('text_laws')]
    r = subprocess.run([native/'areas/voxc', *STRICT, *(x+'.cmx' for x in order), 'run.ml', '-o', 'image_chains_2_slopes'], cwd=d, capture_output=True, text=True, env=env)
    if r.returncode: return f'{n}\n   no link: '+(r.stdout+r.stderr)[:500]
    tests = ''
    if (changed/'model.py').exists():
        t = built/'t'/n; shutil.rmtree(t, ignore_errors=True); (t/'native').mkdir(parents=True); os.symlink(native.parent/'reference', t/'reference')
        for x in native.iterdir():
            if x.name != 'image_chains_2': os.symlink(x, t/'native'/x.name)
        shutil.copytree(native/'image_chains_2', t/'native/image_chains_2'); shutil.copy(changed/'model.py', t/'native/image_chains_2/slopes/model.py')
        for name, cmd in (('examples.py', ['native/image_chains_2/slopes/examples.py', d]), ('effects.py', ['native/image_chains_2/slopes/effects.py', d]), ('against_reference.py 1 50', ['native/image_chains_2/against_reference.py', '1', '50', 'slope', 'label', 'starts', 'refused slope', 'ends of label'])):
            r = subprocess.run([sys.executable, '-I', '-B', *map(str, cmd)], cwd=t, capture_output=True, text=True, env=env | {'CHAINS': str(d)}); l = (r.stdout+r.stderr).strip().split('\n'); tests += f'\n   {name}: exit {r.returncode}: {l[-1][:200]}'
    r = subprocess.run([sys.executable, '-I', '-B', here/'oracle.py', d/'image_chains_2_slopes', '20000', '9'], capture_output=True, text=True); l = r.stdout.strip().split('\n'); tests += '\n   oracle: '+l[0].split(' {')[0]+(' | '+min(l[1:], key=len)[:260] if len(l) > 1 else '')
    shutil.copy(here/'whole_answer.ml', d); r = subprocess.run([native/'areas/voxc', *STRICT, '-c', 'whole_answer.ml'], cwd=d, capture_output=True, text=True, env=env); l = ' '.join((r.stdout+r.stderr).split()); w = re.search(r'line (\d+)', l)
    law = '' if not w else next((m[1] for x in reversed((here/'whole_answer.ml').read_text().split('\n')[:int(w[1])]) if (m := re.match(r'let (?:rec )?\((\w+)', x))), '?')
    tests += '\n   whole_answer.ml: '+('HOLDS' if r.returncode == 0 else f'refused in {law}: '+' '.join(re.findall(r'Error: [^)]*\)?', l))[:160])
    return n+'\n   '+('PROOFS ALL PASS' if not fails else '\n   '.join(fails))+tests
if __name__ == '__main__':
    if sys.argv[1] == 'make': make()
    else:
        with ThreadPoolExecutor(10) as p:
            for x in p.map(one, [n for n in M if not sys.argv[2:] or any(n.startswith(a) for a in sys.argv[2:])]): print(x, flush=True)

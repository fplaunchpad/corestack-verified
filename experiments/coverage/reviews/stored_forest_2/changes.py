"""36 changes of native/stored_forest: changes.py COPY OUT [NUMBER ...]
COPY is a copy of the repository in which native/stored_forest/build.sh has run. Each change is built in a folder of its own below OUT. Only the changed files and those that use
them are compiled. A file that is refused is put on trust, so that what comes later can refuse too, and then examples.py and own.py ask the program. One line of JSON for each."""
import json, os, pathlib, re, shutil, subprocess, sys
OLD = object()
D, S, A = 'definition', 'second statement', 'everywhere alike'
qh, qg = '[ 81; 104; 95; 116; 97; 118; 103 ]', '[ 81; 103; 95; 116; 97; 118; 103 ]'
def swap(a, b): return [(a, 'SWAPPED'), (b, a), ('SWAPPED', b)]
qle, qlq = '[ 81; 108; 101; 95; 116; 97; 118; 103 ]', '[ 81; 108; 101; 95; 116; 97; 118; 113 ]'
CHANGES = {
 # ---- 12 in the definition, which is the code
 1: (D, 'the last name, Tair_f_inst, is not known', {'stored_spec': [('let[@def] feature_of (w : signs) : t option = if is_word w then', 'let[@def] feature_of (w : signs) : t option = if is_word w && not (same_text w [ 84; 97; 105; 114; 95; 102; 95; 105; 110; 115; 116 ]) then')]}),
 2: (D, 'the names Qg_tavg and Qh_tavg are exchanged', {'stored_spec': swap(qg, qh)}),
 3: (D, 'the blanks of the second child are not looked at', {'stored_spec': [(' && u.gap = r.gap + 2Z && v.gap = r.gap + 2Z', ' && u.gap = r.gap + 2Z')]}),
 4: (D, 'the limits of the two children may be other texts', {'stored_spec': [('same_text x.name y.name && same_text x.bound y.bound', 'same_text x.name y.name')]}),
 5: (D, 'blanks may stand before the root', {'stored_spec': [('r.number = 1Z && r.gap = 0Z', 'r.number = 1Z')]}),
 6: (D, 'a limit may have a tenth digit that is 0', {'stored_spec': [('if is_numeral c && 0Z < p then behind_point', 'if is_numeral c && p = 0Z && is c 48 && (match r with [] -> true | _ :: _ -> false) then Some v else if is_numeral c && 0Z < p then behind_point')]}),
 7: (D, 'the last line needs no newline', {'stored_spec': [('with [] :: lines -> nodes_from (many lines - 1Z) [] [] lines | _ -> None', 'with [] :: lines -> nodes_from (many lines - 1Z) [] [] lines | lines -> nodes_from (many lines - 1Z) [] [] lines')]}),
 8: (D, 'a text that says no tree stands for a leaf of 0', {'sheet_spec': [('| None -> { nodes = [] })', '| None -> { nodes = [ Leaf 0Z ] })')]}),
 9: (D, 'the image 12 hours behind the pixel is of the day', {'forest_spec': [('i.taken < time + 43_200_000Z', 'i.taken <= time + 43_200_000Z')]}),
 10: (D, 'the missing B2 is reason 5', {'forest_spec': [('  | None -> without 3Z\n', '  | None -> without (match p.b2 with None -> 5Z | Some _ -> 3Z)\n')]}),
 11: (D, 'a tree with a node that is named by none is taken when its number is even', {'range_spec': [('each_once 1Z (n - 1Z) (children_of v.nodes [])', '(each_once 1Z (n - 1Z) (children_of v.nodes []) || n mod 2Z = 0Z)')]}),
 12: (D, 'the mean is over one tree less when there are more than 3', {'forest_spec': [('(many trees * q.scale.b)', '((if 3Z < many trees then many trees - 1Z else many trees) * q.scale.b)')]}),
 # ---- 12 in the second statement
 13: (S, 'the list of a drawing has the two children exchanged', {'plain_stored': [('at_most = i + 1Z; beyond = second }', 'at_most = second; beyond = i + 1Z }')]}),
 14: (S, 'the second child has one blank more', {'plain_stored': [('(lines_of (2Z * k + 1Z) (n + 2Z)', '(lines_of (2Z * k + 1Z) (n + 3Z)')]}),
 15: (S, 'the V of a split may be anything', {'plain_stored': [('is_unused f.unused && is_loose_signed f.mean &&', 'is_unused f.unused &&')]}),
 16: (S, 'a leaf has at most 5 digits behind the point in a drawing', {'plain_stored': [('| End e -> is_unused e.end_unused && (match decimal 6Z e.leaf', '| End e -> is_unused e.end_unused && (match decimal 5Z e.leaf')]}),
 17: (S, 'the number in brackets may be anything', {'plain_stored': [('is_bracketed p.image && is_drawn p.tree', 'is_drawn p.tree')]}),
 18: (S, 'a number may not have all its places', {'plain_stored': [('has_some part && n <= p', 'has_some part && n < p')]}),
 19: (S, 'a number that is not used may have two points', {'plain_stored': [('how_many 46 w <= 1Z', 'how_many 46 w <= 2Z')]}),
 20: (S, 'the text of a drawing has no newline at its end', {'plain_stored': [('w :: r -> Text_laws.append w (10 :: with_newlines r)', 'w :: r -> (match r with [] -> w | _ :: _ -> Text_laws.append w (10 :: with_newlines r))')]}),
 21: (S, 'the question of the root is not looked at', {'plain_forest': [('n <= 0Z || (not_wrong q p l (n - 1Z) i', 'n <= 1Z || (not_wrong q p l (n - 1Z) i')]}),
 22: (S, 'a leaf is held against its parent alone', {'plain_forest': [('(k < s.at_most && is_behind l s.at_most i) || (k < s.beyond && is_behind l s.beyond i)', 's.at_most = i || s.beyond = i')]}),
 23: (S, 'leave asks for all cells too', {'plain_forest': [('if leave then all_empty l else some_empty l', 'some_empty l')]}),
 24: (S, 'reasons 3 and 4 exchanged', {'plain_forest': [('else if some_unknown p then 3Z else if images_in_day q.time q.images = 0Z then 4Z', 'else if images_in_day q.time q.images = 0Z then 4Z else if some_unknown p then 3Z')]}),
 # ---- 12 everywhere alike
 25: (A, 'the names Qg_tavg and Qh_tavg are exchanged', {'stored_spec': swap(qg, qh), 'words': swap(qg, qh), 'model.py': [('Qg_tavg Qh_tavg', 'Qh_tavg Qg_tavg')]}),
 26: (A, 'Qle_tavg is spelt Qle_tavq', {'stored_spec': [(qle, qlq)], 'words': [(qle, qlq)], 'model.py': [('Qle_tavg', 'Qle_tavq')]}),
 27: (A, 'a used number of more than 30 characters is refused', {
    'stored_spec': [('let[@def] decimal (p : t) (w : signs) : t option =\n  match w with', 'let[@def] decimal (p : t) (w : signs) : t option =\n  if 30Z < many w then None else match w with')],
    'plain_stored': [('let[@def] plain_decimal (p : t) (w : signs) : t option =\n  match w with', 'let[@def] plain_decimal (p : t) (w : signs) : t option =\n  if 30Z < Asked_spec.many w then None else match w with')],
    'words': [('Stored_spec.decimal p w === (match', 'Stored_spec.decimal p w === (if 30Z < Asked_spec.many w then None else match'), ('Plain_stored.plain_decimal p w === (match', 'Plain_stored.plain_decimal p w === (if 30Z < Asked_spec.many w then None else match')],
    'premises': [('let w : Stored_spec.signs = [ 49 ] in let open Stored_spec in', 'let w : Stored_spec.signs = [ 49 ] in many_def w; many_from_def 0Z w; many_from_def 1Z ([] : int list); let open Stored_spec in')],
    'model.py': [('if not re.fullmatch(USED, w) or', 'if len(w) > 30 or not re.fullmatch(USED, w) or')]}),
 28: (A, 'the V of a split may have several minus signs', {
    'stored_spec': [('let[@def] is_loose_signed (w : signs) : bool = match w with [] -> false | c :: r -> if is c 45 then is_loose r', 'let[@def] rec is_loose_signed (w : signs) : bool = match w with [] -> false | c :: r -> if is c 45 then is_loose_signed r')],
    'word_laws': [('let (signed_is_word @ total)', 'let rec (signed_is_word @ total)'), ('if is c 45 then loose_is_word r else loose_is_word w', 'if is c 45 then signed_is_word r else loose_is_word w')],
    'words': [('if Stored_spec.is c 45 then Stored_spec.is_loose r else Stored_spec.is_loose w', 'if Stored_spec.is c 45 then Stored_spec.is_loose_signed r else Stored_spec.is_loose w')],
    'model.py': [('{LOOSE} {LOOSE} (-?{LOOSE})', '{LOOSE} {LOOSE} (-*{LOOSE})')]}),
 29: (A, 'the trees are not looked at when there is no pixel', {
    'range_spec': [('if not (forests_in q.forests) then 17Z', 'if not (forests_in q.forests || (match q.pixels with [] -> true | _ :: _ -> false)) then 17Z')],
    'plain_range': [('holds_ = bad_forests q.forests }', 'holds_ = bad_forests q.forests && (match q.pixels with [] -> false | _ :: _ -> true) }')],
    'range_laws': [('&& forests_in q.forests && 1Z', '&& (forests_in q.forests || (match q.pixels with [] -> true | _ :: _ -> false)) && 1Z')],
    'forest_laws': [('&& forests_in q.forests && 1Z', '&& (forests_in q.forests || (match q.pixels with [] -> true | _ :: _ -> false)) && 1Z')],
    'heart_laws': [('not (bad_forests q.forests) && not (bad_scale', '(not (bad_forests q.forests) || (match q.pixels with [] -> true | _ :: _ -> false)) && not (bad_scale'), ('is_whole s && stock_unread s.stock}', 'is_whole s && stock_unread s.stock && (match s.seen with [] -> false | _ :: _ -> true)}')],
    'contract': [('Heart_laws.stock_unread s.Sheet_spec.stock})', 'Heart_laws.stock_unread s.Sheet_spec.stock && (match s.Sheet_spec.seen with [] -> false | _ :: _ -> true)})')],
    'words': [('Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests }', 'Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests && (match q.Asked_spec.pixels with [] -> false | _ :: _ -> true) }'), ('not (Plain_range.bad_forests q.Asked_spec.forests) &&', '(not (Plain_range.bad_forests q.Asked_spec.forests) || (match q.Asked_spec.pixels with [] -> true | _ :: _ -> false)) &&')],
    'model.py': [("    if any(not 1 <= len(trees) <= 1000", "    if q['pixels'] and any(not 1 <= len(trees) <= 1000")]}),
 30: (A, 'the trees are not looked at when there is no zone', {
    'range_spec': [('if not (forests_in q.forests) then 17Z', 'if not (forests_in q.forests || (match q.zones with [] -> true | _ :: _ -> false)) then 17Z')],
    'plain_range': [('holds_ = bad_forests q.forests }', 'holds_ = bad_forests q.forests && (match q.zones with [] -> false | _ :: _ -> true) }')],
    'range_laws': [('&& forests_in q.forests && 1Z', '&& (forests_in q.forests || (match q.zones with [] -> true | _ :: _ -> false)) && 1Z')],
    'forest_laws': [('&& forests_in q.forests && 1Z', '&& (forests_in q.forests || (match q.zones with [] -> true | _ :: _ -> false)) && 1Z')],
    'heart_laws': [('not (bad_forests q.forests) && not (bad_scale', '(not (bad_forests q.forests) || (match q.zones with [] -> true | _ :: _ -> false)) && not (bad_scale'), ('same_zones q.forests; zone_is q p zone q.forests;', 'same_zones q.forests; first_zone_def q; zone_is q p zone q.forests;'), ('forests_of_range zone q.forests', 'first_zone_def q; forests_of_range zone q.forests'), ('is_whole s && stock_unread s.stock}', 'is_whole s && stock_unread s.stock && (match s.near with [] -> false | _ :: _ -> true)}')],
    'contract': [('Heart_laws.stock_unread s.Sheet_spec.stock})', 'Heart_laws.stock_unread s.Sheet_spec.stock && (match s.Sheet_spec.near with [] -> false | _ :: _ -> true)})')],
    'words': [('Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests }', 'Common_plain.holds_ = Plain_range.bad_forests q.Asked_spec.forests && (match q.Asked_spec.zones with [] -> false | _ :: _ -> true) }'), ('not (Plain_range.bad_forests q.Asked_spec.forests) &&', '(not (Plain_range.bad_forests q.Asked_spec.forests) || (match q.Asked_spec.zones with [] -> true | _ :: _ -> false)) &&')],
    'model.py': [("    if any(not 1 <= len(trees) <= 1000", "    if q['zones'] and any(not 1 <= len(trees) <= 1000")]}),
 31: (A, 'a number that is not used of more than 60 characters is refused', {
    'stored_spec': [('let[@def] is_loose (w : signs) : bool = loose_from false false w', 'let[@def] is_loose (w : signs) : bool = many w <= 60Z && loose_from false false w')],
    'plain_stored': [('let[@def] plain_loose (w : signs) : bool = digits', 'let[@def] plain_loose (w : signs) : bool = Asked_spec.many w <= 60Z && digits')],
    'words': [('Stored_spec.is_loose w === (', 'Stored_spec.is_loose w === (Asked_spec.many w <= 60Z && '), ('Plain_stored.plain_loose w === (', 'Plain_stored.plain_loose w === (Asked_spec.many w <= 60Z && ')],
    'premises': [('let w : Stored_spec.signs = [ 49 ] in let open Stored_spec in', 'let w : Stored_spec.signs = [ 49 ] in many_def w; many_from_def 0Z w; many_from_def 1Z ([] : int list); let open Stored_spec in')],
    'model.py': [("LOOSE = r'(?=", "LOOSE = r'(?![0-9.]{61})(?=")]}),
 32: (A, 'with leave a quantity needs cells with half of the weight', {
    'forest_spec': [('if y.weight = 0Z || (y.lost && not leave) then None', 'if y.weight = 0Z || 2Z * y.weight < w.w1 + w.w2 + w.w3 + w.w4 || (y.lost && not leave) then None')],
    'plain_forest': [('let[@def] is_missing (leave', 'let[@def] rec heavy_of (some : bool) (l : part list) : t = match l with [] -> 0Z | c :: r -> (if some && c.known = 0Z then 0Z else c.heavy) + heavy_of some r\nlet[@def] is_missing (leave'), ('if leave then all_empty l else some_empty l', 'if leave then all_empty l || 2Z * heavy_of true l < heavy_of false l else some_empty l')],
    'weather_laws': [('let (four_drawn @ total)', '''let rec (heavy_is @ total) (y : line) (l : {l : part list | are_parts l}) :
    {u : unit | (drawn y l).weight = y.weight + heavy_of true l && 0Z <= heavy_of true l && heavy_of true l <= heavy_of false l && (some_empty l || heavy_of true l = heavy_of false l)} =
  drawn_def y l; are_parts_def l; some_empty_def l; heavy_of_def true l; heavy_of_def false l;
  match l with [] -> () | c :: r -> is_part_def c; let h = { total = c.adds; count = c.known } in with_cell_def y c.heavy h; heavy_is (with_cell y c.heavy h) r
let (heavy_four @ total) (w : weights) (h : held_four) : {u : unit | heavy_of false (four_parts w h) = w.w1 + w.w2 + w.w3 + w.w4} =
  four_parts_def w h; let a = part_with w.w1 h.h1 in let b = part_with w.w2 h.h2 in let c = part_with w.w3 h.h3 in let d = part_with w.w4 h.h4 in part_with_def w.w1 h.h1; part_with_def w.w2 h.h2; part_with_def w.w3 h.h3; part_with_def w.w4 h.h4;
  heavy_of_def false [ a; b; c; d ]; heavy_of_def false [ b; c; d ]; heavy_of_def false [ c; d ]; heavy_of_def false [ d ]; heavy_of_def false []
let (four_drawn @ total)'''), ('all_drawn w h; drawn_is limit s l;', 'all_drawn w h; drawn_is limit s l; heavy_is s l; heavy_four w h;')],
    'premises': [('some_empty_def [ d ]; some_empty_def [] | _ -> ());', 'some_empty_def [ d ]; some_empty_def []; heavy_of_def true [ a; b; c; d ]; heavy_of_def true [ b; c; d ]; heavy_of_def true [ c; d ]; heavy_of_def true [ d ]; heavy_of_def true []; heavy_of_def false [ a; b; c; d ]; heavy_of_def false [ b; c; d ]; heavy_of_def false [ c; d ]; heavy_of_def false [ d ]; heavy_of_def false [] | _ -> ());')],
    'words': [('let (plain_forest_is_missing @ total)', 'let (plain_forest_heavy_of @ total) (some : bool) (l : Plain_forest.part list) : {ok : unit | Plain_forest.heavy_of some l === (match l with [] -> 0Z | c :: r -> (if some && c.Plain_forest.known = 0Z then 0Z else c.Plain_forest.heavy) + Plain_forest.heavy_of some r)} = Plain_forest.heavy_of_def some l\nlet (plain_forest_is_missing @ total)'), ('(if leave then Plain_forest.all_empty l else Plain_forest.some_empty l)', '(if leave then Plain_forest.all_empty l || 2Z * Plain_forest.heavy_of true l < Plain_forest.heavy_of false l else Plain_forest.some_empty l)')],
    'model.py': [("return top / low / 10**9 if low else None", "return top / low / 10**9 if low and 2 * low >= (x2 - x1) * (y2 - y1) else None")]}),
 33: (A, 'the image 12 hours behind the pixel is of the day', {
    'forest_spec': [('i.taken < time + 43_200_000Z', 'i.taken <= time + 43_200_000Z')], 'plain_forest': [('43_199_999Z', '43_200_000Z')], 'weather_laws': [('43_199_999Z', '43_200_000Z')], 'words': [('43_199_999Z', '43_200_000Z')], 'premises': [('43_199_999Z', '43_200_000Z'), ('{k : t | 43_200_000Z <= k &&', '{k : t | 43_200_001Z <= k &&')],
    'model.py': [("<= t < q['time'] + 43_200_000", "<= t <= q['time'] + 43_200_000")]}),
 34: (A, 'the number of forests is not looked at when there is no zone', {
    'range_spec': [('many q.forests <= 20Z)', '(many q.forests <= 20Z || (match q.zones with [] -> true | _ :: _ -> false)))')],
    'plain_range': [('21Z <= amount_of q.forests }', '(21Z <= amount_of q.forests && (match q.zones with [] -> false | _ :: _ -> true)) }')],
    'heart_laws': [('21Z <= amount_of q.zones || 21Z <= amount_of q.forests) &&', '21Z <= amount_of q.zones || (21Z <= amount_of q.forests && (match q.zones with [] -> false | _ :: _ -> true))) &&')],
    'words': [('21Z <= Plain_range.amount_of q.Asked_spec.forests }', '(21Z <= Plain_range.amount_of q.Asked_spec.forests && (match q.Asked_spec.zones with [] -> false | _ :: _ -> true)) }'), ('21Z <= Plain_range.amount_of q.Asked_spec.forests) &&', '(21Z <= Plain_range.amount_of q.Asked_spec.forests && (match q.Asked_spec.zones with [] -> false | _ :: _ -> true))) &&')],
    'model.py': [("or len(q['forests']) > 20", "or q['zones'] and len(q['forests']) > 20")]}),
 35: (A, 'the weather is not looked at when there is no zone', {
    'range_spec': [('if not (weathers_in q.images) then', 'if not (weathers_in q.images || (match q.zones with [] -> true | _ :: _ -> false)) then')],
    'plain_range': [('holds_ = bad_weather q.images }', 'holds_ = bad_weather q.images && (match q.zones with [] -> false | _ :: _ -> true) }')],
    'heart_laws': [('not (bad_weather q.images) &&', '(not (bad_weather q.images) || (match q.zones with [] -> true | _ :: _ -> false)) &&')],
    'words': [('holds_ = Plain_range.bad_weather q.Asked_spec.images }', 'holds_ = Plain_range.bad_weather q.Asked_spec.images && (match q.Asked_spec.zones with [] -> false | _ :: _ -> true) }'), ('not (Plain_range.bad_weather q.Asked_spec.images) &&', '(not (Plain_range.bad_weather q.Asked_spec.images) || (match q.Asked_spec.zones with [] -> true | _ :: _ -> false)) &&')],
    'model.py': [("    if not all(inside(v, -10**18, 10**18)", "    if q['zones'] and not all(inside(v, -10**18, 10**18)")]}),
 36: (A, 'a limit has at most 10 digits behind the point, of which the tenth is cut off when it is 0', {
    'stored_spec': [('if is_numeral c && 0Z < p then behind_point', 'if is_numeral c && p = 0Z && is c 48 && (match r with [] -> true | _ :: _ -> false) then Some v else if is_numeral c && 0Z < p then behind_point')],
    'model.py': [("len(w.partition('.')[2]) > places: return None", "len(w.partition('.')[2]) > places + w.endswith('0'): return None")]}),
}
def main():
    copy, out = pathlib.Path(sys.argv[1]).resolve(), pathlib.Path(sys.argv[2]).resolve(); src = copy / 'native/stored_forest'; built = copy / 'native/build/stored_forest'; here = pathlib.Path(__file__).resolve().parent
    order = [l.split('/')[-1] for l in (src / 'order.txt').read_text().split()]; texts = ['contract', 'words', 'letters', 'premises']; linked = order[:order.index('text_laws')]
    env = {**os.environ, 'VOX': str(copy / '.tools/vox/_install/bin/ocamlopt')}; voxc = str(copy / 'native/areas/voxc'); uses = {}
    for m in order + texts + ['run']: w = set(re.findall(r'\b[A-Z]\w*', (built / f'{m}.ml').read_text())); uses[m] = [k for k in order if k.capitalize() in w and k != m]
    for number in map(int, sys.argv[3:] or CHANGES):
        where, what, files = CHANGES[number]; b = out / f'c{number}'; out.mkdir(exist_ok=True); shutil.rmtree(b, ignore_errors=True); subprocess.run(['cp', '-Rc', built, b], check=True); py = b / 'py'; py.mkdir(); shutil.copy(src / 'examples.py', py); shutil.copy(src / 'model.py', py)
        for f, edits in files.items():
            p = py / f if f.endswith('.py') else b / f'{f}.ml'; t = p.read_text()
            for old, new in edits: assert old in t, (number, f, old); t = t.replace(old, new)
            p.write_text(t)
        dirty, refused, trusted = {f for f in files if not f.endswith('.py')}, [], []
        for m in order + texts + ['run']:
            if m not in dirty and not any(k in dirty for k in uses[m]): continue
            dirty.add(m)
            if m == 'run': continue
            cmd = [voxc, '-O3', '-w', '+228-222', '-warn-error', '+228', '-c', f'{m}.ml']; r = subprocess.run(cmd, cwd=b, env=env, capture_output=True, text=True)
            if r.returncode:
                said = r.stderr + r.stdout; line = re.search(r'line[s]? (\d+)', said); unknown = bool(re.search(r'returned unknown|canceled|resource limit|timed out', said)); e = re.search(r'Error: (.*(?:\n.*){0,3})', said)
                name = [n for i, n in ((said_line, re.search(r'\(?(\w+) @ total', l)) for said_line, l in enumerate((b / f'{m}.ml').read_text().split('\n'), 1)) if n and line and i <= int(line[1])]
                refused.append([m, name[-1][1] if name else '', 'gave up' if unknown else 'counterexample' if re.search('counter', said, re.I) else 'refused', re.sub(r'\s+', ' ', e[1] if e else said)[:160]]); (b / f'{m}.log').write_text(said)
                r = subprocess.run(cmd[:1] + ['-smt-assume-verified'] + cmd[1:], cwd=b, env=env, capture_output=True, text=True)
                if r.returncode: trusted.append([m, 'does not compile even on trust', (r.stderr + r.stdout)[:300]]); break
        found = {}
        r = subprocess.run([voxc, '-O3', '-w', '-222-228', *(f'{m}.cmx' for m in linked), 'run.ml', '-o', 'changed'], cwd=b, env=env, capture_output=True, text=True)
        if r.returncode: found['link'] = (r.stderr)[:200]
        else:
            r = subprocess.run([sys.executable, py / 'examples.py', b / 'changed'], capture_output=True, text=True); found['examples'] = (r.stdout.strip().split('\n') or [''])[-1][-60:]; found['first'] = [l[:200] for l in r.stdout.split('\n') if 'WRONG' in l or 'model.py' in l][:2]
            r = subprocess.run([sys.executable, here / 'own.py', b / 'changed', '7', '3000'], capture_output=True, text=True); found['own'] = re.findall(r'\d+ differ', r.stdout)[-1:] or r.stderr[-200:]
        print(json.dumps(dict(number=number, where=where, what=what, refused=refused, trust=trusted, found=found)), flush=True)
        for f in b.glob('*'):
            if f.suffix not in ('.log', '') and f.is_file(): f.unlink()
if __name__ == '__main__': main()

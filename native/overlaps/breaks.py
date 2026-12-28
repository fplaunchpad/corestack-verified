"""Deliberate mistakes. The definition is the program, so a mistake in area_spec.ml or figures_spec.ml is in both at once:
Lean has to reject those in the areas (LEAN), and the laws in Vox the others (VOX). CODE has mistakes in the program around
them. TWICE has the same mistake in the definition and in the law: no proof can see it, and the examples have to.
Needs build.sh and `lean/check.py keep` first. usage: breaks.py [vox|lean|twice] [NAME ...]"""
import os, pathlib, shutil, subprocess, sys, tempfile; sys.dont_write_bytecode = True
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native/'build/overlaps_proof'; sys.path.insert(0, str(here/'lean')); import check
ORDER = (here/'order.txt').read_text().split(); ENV = os.environ | {'VOX': os.environ.get('VOX', str(native.parent/'.tools/vox/_install/bin/ocamlopt'))}
A, F, L, O, W, M, C, N, H, T, S, P = 'area_spec', 'figures_spec', 'laws', 'order', 'weigh', 'maps', 'crops', 'answers', 'whole', 'text', 'spelled', 'program'
VOX = {
 'rounds down': [(F, '(2Z * f.n + f.d) / (2Z * f.d)', '(2Z * f.n) / (2Z * f.d)')],
 'a half goes down': [(F, '(2Z * f.n + f.d) / (2Z * f.d)', '(2Z * f.n + f.d - 1Z) / (2Z * f.d)')],
 'open is what is covered': [(F, 'open_is = share (minus m.whole m.cover) m.whole', 'open_is = share m.cover m.whole')],
 'double from the whole': [(F, 'double_is = share (minus (total m.each) m.cover)', 'double_is = share (minus m.whole m.cover)')],
 'a key is left out': [(F, '| m :: later -> line_of s whole m :: lines_of s whole later', '| m :: later -> lines_of s whole later')],
 'the higher key wins a tie': [(F, 'a.of_key < b.of_key)', 'a.of_key > b.of_key)')],
 'the smallest is the largest': [(F, 'a.amount.n * b.amount.d > b.amount.n * a.amount.d', 'a.amount.n * b.amount.d < b.amount.n * a.amount.d')],
 'never a tie': [(F, '| x :: _ -> same x.amount m.amount)', '| _ :: _ -> false)')],
 'more than enough is asked': [(F, 'let[@def] reaches (limit : fraction) (a : fraction) (whole : fraction) : bool = at_most limit (ratio 1Z a whole)', 'let[@def] reaches (limit : fraction) (a : fraction) (whole : fraction) : bool = not (at_most (ratio 1Z a whole) limit)')],
 'the list leaves out the last': [(F, 'if reaches least m.amount whole then m :: down_to least whole later else []', 'if reaches least m.amount whole then (match later with [] -> [] | _ -> m :: down_to least whole later) else []')],
 'the list in the order of the keys': [(F, 'down_to least m.whole (ranked m.each)', 'down_to least m.whole m.each')],
 'a yield of 0 is none': [(F, '(by_position 0Z 1Z i.layer) in if sound m then Figures (yield_of', '(by_position 1Z 1Z i.layer) in if sound m then Figures (yield_of')],
 'polygons without a yield count': [(F, 'if p.key < from then 0Z else k', 'k')],
 'the yield of the polygon before': [(F, 'if k <= 1Z then p.key', 'if k <= 2Z then p.key')],
 'over the known part, a place once': [(F, 'nearest (ratio 100Z sum (total m.each))', 'nearest (ratio 100Z sum m.cover)')],
 'the known share counts a place twice': [(F, 'known_share = share m.cover m.whole', 'known_share = share (total m.each) m.whole')],
 'yields in hundredths': [(F, 'over_whole = nearest (ratio 100Z sum m.whole)', 'over_whole = nearest (ratio 1Z sum m.whole)')],
 'every rock is hard': [(F, 'if k.k_is = alluvium then 1Z else 2Z', '2Z')],
 'no rock is hard rock': [(F, 'match dominant with None -> 0Z', 'match dominant with None -> 2Z')],
 'by the polygon although by the rock': [(F, '    | Rock -> (match first m.each with None -> None | Some f -> Some { k_is = f.it.of_key; k_tie', '    | Rock -> (match first single.each with None -> None | Some f -> Some { k_is = number_at f.it.of_key layer; k_tie')],
 'a stage that is not enough': [(F, 'if reaches enough f.it.amount m.whole then Some { stage_line', 'if true then Some { stage_line')],
 'the position for the class': [(F, 'stage_class = number_at f.it.of_key layer', 'stage_class = f.it.of_key')],
 'villages of 0 square metres stay': [(F, 'if v = 0Z then villages_of whole later else', 'if false then villages_of whole later else')],
 'a missing value is 0': [(F, 'if 0Z <= v then plus', 'if true then plus')],
 'the value 0 is missing': [(F, 'if 0Z <= value_at r p then', 'if 0Z < value_at r p then')],
 'rows for columns': [(F, 'item_at p.column (row_at p.row r.values)', 'item_at p.row (row_at p.column r.values)')],
 'the mean over the whole farm': [(F, '{ n = known.n * r.per; d = known.d }', '{ n = whole.n * r.per; d = whole.d }')],
 'the unit of the values is lost': [(F, '{ n = known.n * r.per; d = known.d }', 'known')],
 'three seasons are two': [(F, 'code = 11Z then 3Z', 'code = 11Z then 2Z')],
 'the code 14 is known': [(F, 'code <= 13Z', 'code <= 14Z')],
 'the code 1 is not known': [(F, '1Z <= code &&', '2Z <= code &&')],
 'crops in all maps': [(F, 'is_crop (value_at m p) || ever_crop later p', 'is_crop (value_at m p) && ever_crop later p')],
 'crops of this year alone': [(F, '&& ever_crop maps p', '&& is_crop (value_at m p)')],
 'the gaps the other way round': [(F, 'Known -> is_known (value_at m p) | Zero -> true', 'Known -> true | Zero -> is_known (value_at m p)')],
 'refuses every layer': [(F, 'else if not (layer_in i.u i.layer) then', 'else if true then')],
 'takes every layer': [(F, 'else if not (layer_in i.u i.layer) then', 'else if false then')],
 'takes every number': [(F, 'else if not (numbers_right i.request i.layer) then', 'else if false then')],
 'takes every limit': [(F, 'else if not (is_limit (limit i.request)) then', 'else if false then')],
 'maps on different grids': [(F, 'if not (one_grid r.of_grid later) then Some Other_grid else None', 'if false then Some Other_grid else None')],
 'a grid beyond the ranges': [(F, 'if not (in_range i.u r.of_grid) then', 'if false then')],
 'no map is taken': [(F, 'if needs_map i.request then Some No_map else None', 'None')],
 'another reason': [(F, 'then Some Bad_number', 'then Some Bad_limit')],
 'the layer only to 60 degrees': [(F, 'shape_in u 9_000Z p.parts', 'shape_in u 6_000Z p.parts')],
 'an area of 0 is taken': [(F, '(area i.surface i.u w).n <= 0Z then No_area', '(area i.surface i.u w).n < 0Z then No_area')],
 'a shape out of range has no area': [(F, 'then Out_of_range else if', 'then No_area else if')],
 'a shape without an answer': [(F, 'w :: later -> for_shape i w :: for_shapes i later', 'w :: later -> (match for_shape i w with No_area -> for_shapes i later | a -> a :: for_shapes i later)')],
 'always unsound': [(F, '| Stage enough -> let m = measure s i.u w (by_position 0Z 1Z i.layer) in if sound m then', '| Stage enough -> let m = measure s i.u w (by_position 0Z 1Z i.layer) in if false then')],
 'shares in thousandths, in their law too': [(F, 'nearest (ratio 1_000_000Z a whole)', 'nearest (ratio 1_000Z a whole)'), (L, 'rounds_to q (1000Z * (1000Z * (a.n * w.d)))', 'rounds_to q (1000Z * (1Z * (a.n * w.d)))'), (L, '(1000Z * (1000Z * (a.n * w.d))) (w.n * a.d) 0Z 1_000_000Z', '(1000Z * (1Z * (a.n * w.d))) (w.n * a.d) 0Z 1_000Z'), (L, '1000Z * (1000Z * (a.n * w.d)) = f.n', '1000Z * (1Z * (a.n * w.d)) = f.n')],
}
CODE = {
 'nothing but refusals': [(H, '  match refusal i with\n  | Some why -> let r', '  match Some No_unit with\n  | Some why -> let r')],
 'every figure is empty': [(H, 'let out = for_shapes i i.shapes in ghost_', 'let out = [] in ghost_')],
 'the numbers of the shapes from 0': [(P, 'Answers out -> all_lines 1Z out) in', 'Answers out -> all_lines 0Z out) in')],
 'a text read from its start': [(P, 'scan earlier (ghost_ (c :: rest)) (next c s)', 'scan earlier (ghost_ (c :: rest)) s')],
 'nothing can be read': [(T, 'if s.failed then Unreadable', 'if true then Unreadable')],
 'y before x': [(T, '{ x; y } :: corners later', '{ x = y; y = x } :: corners later')],
 'steps for degrees': [(T, 'match w with Steps_ -> Steps | _ -> Degrees', 'match w with Steps_ -> Degrees | _ -> Steps')],
 'a minus is lost': [(T, 'Number (Bigint.neg v)', 'Number v')],
 'high before wide': [(T, '[left; top; wide; high; rows; columns; per] ->', '[left; top; high; wide; rows; columns; per] ->')],
 'holes are parts': [(T, '{ s with numbers = []; rings = corners s.numbers :: s.rings }', '{ s with numbers = []; parts = [corners s.numbers] :: s.parts }')],
 'one gap for the other': [(T, 'Gap_known -> Known | _ -> Zero', 'Gap_known -> Zero | _ -> Known')],
}
LEAN = {
 'a hole is filled when it is odd again': [(A, 'if p = part then later else p :: toggled part later', 'if p = part then odd else p :: toggled part later')],
 'the shared area is that of either': [(A, 'in_first odd && (alone || in_second odd)', 'in_first odd || in_second odd')],
 'the shared area is that of the first': [(A, 'in_first odd && (alone || in_second odd)', 'in_first odd')],
 'crossings are forgotten': [(A, 'l with [] -> rest | e :: later -> crossings_of low high e later (crossings low high later rest)', 'l with [] -> rest | _ :: later -> crossings low high later rest')],
 'corners are forgotten': [(A, 'inner low high e.low (inner low high e.high (ends low high later rest))', 'inner low high e.low (ends low high later rest)')],
 'the length at the lower height': [(A, 'let m = a.above * b.below + b.above * a.below in', 'let m = 2Z * (a.above * b.below) in')],
 'the length is not divided': [(A, 'd = long.d * d * below }', 'd = long.d * below }')],
 'an edge ends at its upper corner twice': [(A, 'e.low * d <= m && m < e.high * d', 'e.low * d <= m && m <= e.high * d')],
 'the last strip is left out': [(A, 'if 0Z < u && low < top then times', 'if 0Z < u && low + u < top then times')],
 'the number of the strip north of it': [(A, 'times (cell s j) (strip alone', 'times (cell s (j + 1Z)) (strip alone')],
 'ten times the area': [(A, '{ n = 10Z * f.n; d = f.d * (u * u) }', '{ n = 100Z * f.n; d = f.d * (u * u) }')],
 'only the first polygon of a key': [(A, 'if p.key = key then joined p.parts (region key later)', 'if p.key = key then p.parts')],
 'polygons without a key cover': [(A, 'if p.key <= 0Z || apart b', 'if p.key < 0Z || apart b')],
 'a key that is only touched is met': [(A, 'if 0Z < amount.n then { of_key = k; amount } :: rest', 'if 0Z <= amount.n then { of_key = k; amount } :: rest')],
 'keys in falling order': [(A, 'if key < k then key :: keys', 'if k < key then key :: keys')],
 'boxes that touch in the west are apart too soon': [(A, 'e <= w2 || e2 <= w', 'e <= w2 + 1Z || e2 <= w')],
 'pixels run to the south twice as fast': [(A, 'let north = g.top - row * g.high in', 'let north = g.top - 2Z * row * g.high in')],
 'the first column is left out': [(A, '(most 0Z ((west - g.left) / g.wide))', '(most 1Z ((west - g.left) / g.wide))')],
 'shapes up to 61 degrees': [(A, 'c.y <= north * u', 'c.y <= (north + 100Z) * u')],
 'a cell of two thousandths of a degree': [(A, '(10Z * j) 1Z | Degrees', '(10Z * j) 2Z | Degrees')],
 'a cell of the half strip': [(A, '(10Z * j + 10Z) (10Z * j)', '(10Z * j + 5Z) (10Z * j)')],
}
TWICE = {
 'the code 13 is not known': [(F, 'code <= 13Z', 'code <= 12Z'), (C, 'code < 14Z', 'code < 13Z')],
 'the code 12 is a season': [(F, 'code <= 11Z', 'code <= 12Z'), (F, 'else if code = 11Z then 3Z else 0Z', 'else if code = 11Z || code = 12Z then 3Z else 0Z'), (C, '11Z < code then 0Z else if code < 10Z then 1Z else code - 8Z', '12Z < code then 0Z else if code < 10Z then 1Z else if code = 12Z then 3Z else code - 8Z')],
 'yields only to 9,999': [(F, 'numbers_in (-1Z) 10_000Z', 'numbers_in (-1Z) 9_999Z'), (H, 'too_high 10_000Z l', 'too_high 9_999Z l'), (H, 'numbers_say (-1Z) 10_000Z', 'numbers_say (-1Z) 9_999Z')],
 'the layer only to 89 degrees': [(F, 'shape_in u 9_000Z', 'shape_in u 8_900Z'), (H, 'shape_beyond u 90Z p.parts', 'shape_beyond u 89Z p.parts'), (H, 'shape_counts u 90Z', 'shape_counts u 89Z')],
 'the class of alluvium is 2': [(F, 'if k.k_is = alluvium then 1Z else 2Z', 'if k.k_is = alluvium then 2Z else 1Z'), (N, 'if k = alluvium then 1Z else 2Z', 'if k = alluvium then 2Z else 1Z')],
}

def changed(text, edits, name):
    for f, a, b in edits:
        if f != name: continue
        assert text.count(a) == 1, (name, a, text.count(a)); text = text.replace(a, b)
    return text
def source(m): return (native/'ground/ground_spec.ml' if m == 'ground_spec' else here/f'{m}.ml').read_text()
def compile_all(edits, folder, link=False):
    """None when Vox accepts every file, and else what it says first. The files before the first change are taken as built."""
    first = min(ORDER.index(e[0]) for e in edits) if edits else 0
    for m in ORDER:
        (folder/f'{m}.ml').write_text(changed(source(m), edits, m))
        if ORDER.index(m) < first:
            for x in ('cmi', 'cmx', 'o', 'cmsi'):
                if (built/f'vox/{m}.{x}').exists(): shutil.copy2(built/f'vox/{m}.{x}', folder)
            continue
        r = subprocess.run(['perl', '-e', 'alarm 300; exec @ARGV', native/'areas/voxc', '-O3', '-w', '-222', '-smt-timeout', '20000', '-c', f'{m}.ml'], cwd=folder, env=ENV, capture_output=True, text=True)
        if r.returncode: return m+': '+next((l for l in (r.stdout+r.stderr).splitlines() if l.startswith('Error')), 'no answer')
    if link:
        (folder/'edges.ml').write_text((here/'edges.ml').read_text())
        r = subprocess.run([native/'areas/voxc', '-O3', *[f'{m}.cmx' for m in ORDER], 'edges.ml', '-o', 'edges'], cwd=folder, env=ENV, capture_output=True, text=True); assert r.returncode == 0, r.stderr
        r = subprocess.run([folder/'edges'], capture_output=True, text=True); return None if r.returncode == 0 else 'examples: '+r.stdout.splitlines()[-1]
def vox(edits):
    with tempfile.TemporaryDirectory() as t:
        got = compile_all(edits, pathlib.Path(t)); return got if got is None or 'Refinement could not be proved' in got else 'NOT A PROOF ERROR '+got
def twice(edits):
    with tempfile.TemporaryDirectory() as t:
        got = compile_all(edits, pathlib.Path(t), True); return got if got is None or got.startswith('examples') else 'NOT THE EXAMPLES '+got
def lean(edits):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); spec = t/'area_spec.ml'; spec.write_text(changed(source(A), edits, A))
        for f in ('Defs', 'Ellipsoid', 'Ground'): shutil.copy2(built/f'lean/{f}.olean', t)
        text, wrong = check.translated(here/'lean/translate.py', spec)
        if text is None: return 'NOT A PROOF ERROR '+wrong
        (t/'AreaDefs.lean').write_text(text); said, good = check.lean(t, 'AreaDefs')
        if not good: return 'NOT A PROOF ERROR '+said[:300]
        # Cells speaks of [cell] alone and takes a minute: when [cell] is as it was, its proof is taken as built.
        cells = 'let[@def] cell' in ''.join(e[1] for e in edits) or '(10Z * j' in ''.join(e[1] for e in edits)
        if not cells: shutil.copy2(built/'lean/Cells.olean', t)
        for f in (['Cells'] if cells else [f for f in check.OURS if f not in ('Cells', 'Results')]) + ([] if cells else ['range']):
            if f == 'range':     # the part of Results.lean that needs no Cells
                r = (here/'lean/Results.lean').read_text(); (t/'range.lean').write_text(r[:r.index('/-! ## The areas -/')].replace('import Cells\n', '')+'end\nend Shapes\n')
            else: shutil.copy(here/f'lean/{f}.lean', t)
            said, good = check.lean(t, f)
            if 'unknown module' in said or 'object file' in said: return 'NOT A PROOF ERROR '+said[:200]
            if not good: return f'{f}.lean: '+said.split('error: ')[1][:70].replace('\n', ' ')

if __name__ == '__main__':
    asked = [a for a in sys.argv[1:] if a in ('vox', 'lean', 'twice')] or ['vox', 'lean', 'twice']; only = [a for a in sys.argv[1:] if a not in asked]; bad = 0; n = 0
    assert vox([]) is None
    if 'lean' in asked: assert lean([]) is None
    for kind, table, how in (('vox', VOX | CODE, vox), ('twice', TWICE, twice), ('lean', LEAN, lean)):
        if kind not in asked: continue
        table = {k: v for k, v in table.items() if not only or k in only}
        with ThreadPoolExecutor(2 if kind != 'lean' else 1) as pool:
            for name, got in zip(table, pool.map(how, table.values())):
                n += 1; wrong = got is None or got.startswith('NOT'); bad += wrong; print('ACCEPTED' if got is None else got if wrong else 'found   ', name, '--', got, flush=True)
    print(f'{n} mistakes, {n-bad} found'); sys.exit(bool(bad))

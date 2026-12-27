"""Deliberate mistakes, in the code alone, in the definition alone, and the same one in both. Vox has to reject
each, except those under FOUND, which no proof speaks of: there the program is built, and the edge cases or the
made-up input of test.py have to find it. Needs build.sh first. Usage: breaks.py [WORKERS]"""
import os, pathlib, shutil, subprocess, sys, tempfile, time; sys.dont_write_bytecode = True
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parents[1]; built = native/'build/source_whole'
ORDER = [m for m in (here/'order.txt').read_text().split()]; ALL = (built/'names').read_text().split()
# source_facts.ml has no mistake of its own: it finds those in what the contract says.
L, K, P, S, W = 'source_layers', 'source_kernel', 'source_laws', 'source_spec', 'shared_whole'
CHANGES = {
 # the kinds of hole of a contract
 'refuses everything': [(K, '    match Outline_kernel.outline s.grid s.region with', '    if true then refused (Not Bins) else\n    match Outline_kernel.outline s.grid s.region with')],
 'refuses good names': [(K, 'if not (holds Names i) then', 'if holds Names i then')],
 'refuses with a window that is right': [(K, '    | Outline w ->', '    | Outline w when w.height = 7 -> refused (No_window (Outline w))\n    | Outline w ->')],
 'refuses with a row that has an area': [(K, 'No_area (w, w.row + k)', 'No_area (w, w.row)')],
 'figures although the names differ': [(K, 'if not (holds Names i) then Some Names else if', 'if')],
 'figures although the maps have other grids': [(K, 'else if not (holds Frames i) then Some Frames', '')],
 'figures although a map has too few bytes': [(K, 'else if not (holds Bytes i) then Some Bytes', '')],
 'figures although a year is left out': [(K, 'if not (holds Years i) then Some Years', 'if false then Some Years')],
 'figures although a number is rounded': [(K, 'if not (holds Numbers i) then Some Numbers', 'if false then Some Numbers')],
 'figures although the bins are out of order': [(K, 'else if not (holds Bins i) then Some Bins', '')],
 'figures without an area for a row': [(K, '       | Some k -> let f', '       | Some k when k > 0 -> let f'), (K, '       | None ->\n', '       | _ ->\n')],
 'compares the names one way only, in both': [(S, '1 <= Outline_map.size a && Outline_map.size a = Outline_map.size b &&', 'Outline_map.size a <= Outline_map.size b &&'), (K, 'if not (holds Names i) then Some Names else if', 'if')],
 'the caller can switch the figures off': [(S, '    && (match f.dry with None -> true | Some d -> dry_right i d)', '    && (match f.dry with None -> true | Some d -> Iarray.length i.climate.et = 0 || dry_right i d)')],
 'the contract says nothing of the runoff': [(S, '&& holds_days w.runoff s wet rain 0 (14 * f) ', '')],
 'the contract says nothing of the grids': [(S, 'holds Years i && holds Frames i', 'holds Years i')],
 'the contract says nothing of the areas of the rows': [(S, ' && all_areas i.ground f.extent.row f.extent.height', '')],
 'a proof about days that is given only for no day': [(P, '    {u : unit | holds_days q h.scene h.pixels.water_runs_off rain k n} =', '    {u : unit | holds_days q h.scene h.pixels.water_runs_off rain k 40_000} =')],
 # code alone
 'soil and slope exchanged': [(K, 'layer Soil s s.soil w', 'layer Soil s s.slope w')],
 'gradient in the place of soil': [(K, '{ maps; ground; soil; gradient; water_runs_off }', '{ maps; ground; soil = gradient; gradient = soil; water_runs_off }')],
 'on and off exchanged': [(K, 'on = water i true (held true)', 'on = water i false (held false)')],
 'one map for every year': [(L, 'let z = Outline_map.map s.grid s.region t.raster w in', 'let z = Outline_map.map s.grid s.region (match s.covers with [] -> t | t :: _ -> t).raster w in')],
 'maps in the other order': [(L, 'Outline_map.copy (map_list s w s.covers) n', 'Outline_map.copy (List.rev (map_list s w s.covers)) n')],
 'areas of the row below': [(L, 'let a = Zone_input.areas n (fun i -> area_of g (row + i)) in\n  if Iarray.length a = n && check_areas g a row n then a', 'let a = Zone_input.areas n (fun i -> area_of g (row + i + 1)) in\n  if Iarray.length a = n && check_areas g a (row + 1) n then a')],
 'areas that do not begin at the window': [(K, 'areas s.ground w.row w.height', 'areas s.ground 0 w.height')],
 'cells of a window one row off': [(L, 'value l s.grid w row_of col_of source target i c in', 'value l s.grid w row_of col_of source target 0 c in')],
 'an array that is not checked': [(L, 'if check_layer q s a w.row w.height w.col w.width value w.height then a else wrong ()', 'a')],
 'the edge between two cells to the west': [(L, 'Regrid.take First', 'Regrid.take Last')],
 'source lists with the other edge': [(L, 'Regrid.sure_sources First source.rows', 'Regrid.sure_sources Last source.rows')],
 'north for south in the rows': [(L, 'of_int row * (2Z * h) - g.north', 'of_int row * (2Z * h) + g.north')],
 'a whole pixel for a half': [(L, 'origin = of_int col * (2Z * h) + g.west; step = 2Z * h', 'origin = of_int col * h + g.west; step = h')],
 'a slope without a bin': [(L, 'match q with Soil -> v | Gradient -> bin s.bins v in', 'v in')],
 'days beyond the maps': [(K, 'if m < 1 || m > 80 || f > 2_800 || 14 * f + 5 > Join_kernel.first_of (m - 1) 3 then None', 'if m < 1 || m > 80 || f > 2_800 then None')],
 'the wrong extent': [(K, 'height = w.height; width = w.width } in\n           let a', 'height = w.height - 1; width = w.width } in\n           let a')],
 # the definition alone
 'pixels by the corner and not the centre': [(W, '(Bigint.mul 2Z (Outline_spec.centre_x g c))', '(Bigint.mul 2Z (Bigint.sub (Outline_spec.centre_x g c) g.half_width))')],
 'values of the next column': [(S, 'Outline_map.value_at t.raster r c)', 'Outline_map.value_at t.raster r (c + 1))')],
 'every value counted, also outside': [(S, 'Zone.meaning (Outline_spec.belongs s.grid s.region r c) (', 'Zone.meaning true (')],
 'a sum that misses the last column': [(S, '  lines m s j (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 2_000_000_000_000', '  lines m s j (-1_000_000_000_000) 2_000_000_000_000 (-1_000_000_000_000) 1_000_000_000_010')],
 'the gap is not in the zone': [(S, 'y.zone = total Land_spec.Land s j + class_ s j 0', 'y.zone = total Land_spec.Land s j')],
 'crops of class 9 in kharif': [(S, 'then class_ s j 8 + class_ s j 10', 'then class_ s j 9 + class_ s j 10')],
 'kharif known with a gap': [(S, 'if class_ s j 0 = 0 && 0 < total', 'if 0 < total')],
 'the usual land of 7 years': [(S, 'z.usual = kharif_sum s 8', 'z.usual = kharif_sum s 7')],
 'the year in place of the season': [(S, 'day_in s wet rain j (Join_spec.season_of d j) d', 'day_in s wet rain j j d')],
 'runoff a day late': [(S, 'day s wet rain (k + 5) && holds_days', 'day s wet rain (k + 6) && holds_days')],
 'the share of all land and not of land with data': [(S, '      (total Land_spec.Land s j)\n', '      (total Land_spec.Land s j + class_ s j 0)\n')],
 'the list of gaps begins a year late': [(S, 'a = class_ s j 0 && are_gaps', 'a = class_ s (j + 1) 0 && are_gaps')],
 # the same mistake in the definition and in the code, which uses it: a law about it fails
 'a number is rounded, in both': [(W, '    && 0Z < below x && units x * below x = above x * degree ()', '    && 0Z < below x')],
 'one unit too many, in both': [(W, 'above x * degree () / below x else 0Z', 'above x * degree () / below x + 1Z else 0Z')],
 'the nearest cell line and not the cell, in both': [(W, '(Bigint.div (Bigint.sub twice (Bigint.mul 2Z a.origin)) (Bigint.mul 2Z a.step))', '(Bigint.div (Bigint.add (Bigint.sub twice (Bigint.mul 2Z a.origin)) a.step) (Bigint.mul 2Z a.step))')],
 'the bin after, in both': [(S, 'Join_spec.cell b.starts (k + 1) <= slope then', 'Join_spec.cell b.starts (k + 1) - 1 <= slope then')],
 'a sheet that begins a row late, in both': [(W, '{ origin = Bigint.add origin (Bigint.mul (Bigint.of_int first) step); step; size }', '{ origin = Bigint.add origin (Bigint.mul (Bigint.add (Bigint.of_int first) 1Z) step); step; size }')],
 'counts from the south, in both': [(W, 'strip (Bigint.neg (units s.frame.top))', 'strip (units s.frame.top)')],
}
FOUND = {   # no law and no other contract says anything of these
 'never gives crops': [(K, 'if not r.held || Iarray.length maps < 1 then None', 'if not r.held || Iarray.length maps < 100 then None')],
 'never gives water': [(K, 'if m < 1 || m > 80', 'if m < 60 || m > 80')],
 'leaves out holes, in both': [(S, 'match l with [] -> [] | r :: rest -> ring_of r :: part_of rest', 'match l with [] -> [] | r :: _ -> [ring_of r]')],
 'leaves out parts, in both': [(S, 'match l with [] -> [] | p :: rest -> part_of p :: region_of rest', 'match l with [] -> [] | p :: _ -> [part_of p]')],
 'east for north in the corners, in both': [(S, '{ x = units x; y = units y } :: ring_of rest', '{ x = units y; y = units x } :: ring_of rest')],
 'takes maps of two sizes, in both': [(S, 't.raster.across = across && t.raster.down = down && one_frame', 'one_frame')],
 'years left out, in both': [(S, 't.year = year && years_from', 'year <= t.year && years_from')],
}
def source(m): return here/f'../{m}.ml' if m == W else here/f'{m}.ml'
def vox(d, *a): return subprocess.run([native/'areas/voxc', '-w', '-a', '-O3', *a], cwd=d, capture_output=True, text=True)
def one(item, link=False):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); first = min(ORDER.index(part) for part, *_ in changes)
        for m in ['areas', *ALL]:
            if m not in ORDER[first:]:
                for e in ('cmi', 'cmx', 'o'): os.link(built/f'{m}.{e}', t/f'{m}.{e}')
        for m in ORDER[first:]: shutil.copy(source(m), t)
        for part, a, b in changes:
            p = t/f'{part}.ml'; s = p.read_text(); assert s.count(a) == 1, f'{name}: the text to change is there {s.count(a)} times: {a}'
            p.write_text(s.replace(a, b))
        for m in ORDER[first:]:
            r = vox(t, '-c', m+'.ml')
            if r.returncode: return name, m, r.stdout+r.stderr
        if not link: return name, '', ''
        shutil.copy(here/'edges.ml', t); shutil.copy(here/'run.ml', t)
        r = vox(t, '-I', '+unix', 'areas.cmx', *[m+'.cmx' for m in ALL], 'edges.ml', '-o', 'edges'); assert not r.returncode, r.stderr
        r = subprocess.run([t/'edges'], capture_output=True, text=True); wrong = r.stdout.count('WRONG')
        return name, 'tests', f'{wrong} edge cases' if r.returncode else ''
def kind(out):
    for text, how in (('(counterexample', 'counterexample'), ('countermodel', 'counterexample'), ('could not be proved', 'no proof found'),
                      ('exceeded its resource limit', 'solver limit'), ('timed out', 'solver limit'), ('is expected to be total', 'not total')):
        if text in out: return how
if __name__ == '__main__':
    t0 = time.time(); bad = 0; seen = []
    if any(source(m).read_bytes() != (built/f'{m}.ml').read_bytes() or not (built/f'{m}.cmx').exists() for m in ORDER): sys.exit('run build.sh first')
    with ThreadPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as pool:
        for name, where, out in pool.map(one, CHANGES.items()):
            how = kind(out); seen.append(how); bad += how is None
            print('rejected   ' if how else 'ACCEPTED   ' if not where else 'OTHER ERROR', name, f'[{where[7:]}, {how}]' if how else out[:600])
        found = 0
        for name, where, out in pool.map(lambda c: one(c, True), FOUND.items()):
            ok = where == 'tests' and out; found += bool(ok); print('found      ' if ok else 'NOT FOUND  ', name, f'[{out[:600]}]')
    print(f'{len(CHANGES)-bad} of {len(CHANGES)} rejected:', ', '.join(f'{seen.count(h)} {h}' for h in ('counterexample', 'no proof found', 'not total', 'solver limit')) +
          f'; {found} of {len(FOUND)} found by the edge cases; {time.time()-t0:.0f} s'); sys.exit(bad > 0 or found < len(FOUND))

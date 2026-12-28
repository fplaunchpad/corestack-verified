"""Apply one deliberate mistake at a time. Vox has to reject it, or else the examples have to find it.

Run build.sh first. breaks.py [WORDS] runs only the mistakes with WORDS in their line. Kinds: code, definition, both.
"both" is the same mistake in the definition and in the code, so that only the second statement or an example can tell."""
import pathlib, re, shutil, subprocess, sys, tempfile, os
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent.resolve(); out = here.parent/'build'/'completions'; voxc = here.parent/'areas'/'voxc'
os.environ.setdefault('VOX', str(here.parent.parent/'.tools/vox/_install/bin/ocamlopt'))
PACK = {'distances': 'plant', 'to_target': 'plant', 'to_feature': 'plant', 'density': 'forest', 'position_index': 'relief'}
ORDER = ['two_codes', 'trees', 'single', 'sown_percent', 'curve_number', 'distances', 'to_target', 'to_feature', 'density', 'position_index']
B = [
 ('-', 'nothing changed', 'code', [('trees', 'open Values', 'open Values'), ('distances', 'open Spec', 'open Spec'), ('density', 'open Values', 'open Values'), ('position_index', 'open Ring', 'open Ring')]),
 ('106', 'adds the classes 6 and 12', 'code', [('trees', 'both 6 13 p', 'both 6 12 p')]),
 ('106', 'is defined with 6 and 12', 'definition', [('trees', 'is_figure 6 13 p f &&', 'is_figure 6 12 p f &&')]),
 ('106', 'classes 6 and 12', 'both', [('trees', '6 13', '6 12'), ('trees', '(6, 13)', '(6, 12)')]),
 ('106', 'square metres rounded down', 'both', [('two_codes', 'Rounding.Nearest', 'Rounding.Down')]),
 ('106', 'class 13 alone', 'code', [('two_codes', 'let cm2 = x + y in', 'let cm2 = y in')]),
 ('106', 'refuses everything', 'code', [('trees', 'let o = both 6 13 p in', 'let o = None in')]),
 ('116', 'adds the classes 8 and 10', 'code', [('single', 'both 8 9 p', 'both 8 10 p')]),
 ('116', 'is defined with 8 and 10', 'definition', [('single', 'is_figure 8 9 p f &&', 'is_figure 8 10 p f &&')]),
 ('116', 'classes 8 and 10', 'both', [('single', '8 9', '8 10'), ('single', '(8, 9)', '(8, 10)')]),
 ('116', 'land without data is not said', 'code', [('two_codes', 'let f = { cm2; m2; unknown } in', 'let f = { cm2; m2; unknown = 0 } in')]),
 ('58', 'counts class 9 for 10', 'code', [('sown_percent', 'Areas.Kernel.totals z a 8 10 11', 'Areas.Kernel.totals z a 8 9 11')]),
 ('58', 'a gap in the season is not looked at', 'code', [('sown_percent', 'if y.gap <> 0 then begin', 'if false then begin')]),
 ('58', 'the first year is left out', 'code', [('sown_percent', 'eight_years i 0 0', 'eight_years i 1 0')]),
 ('58', 'the mean of seven years', 'definition', [('sown_percent', 'f.eight = sown_in i 8 &&', 'f.eight = sown_in i 7 &&')]),
 ('58', 'the sum of eight years for their mean', 'both', [('sown_percent', 'of_int q * of_int all <= 80_000Z * of_int s && 80_000Z * of_int s <', 'of_int q * of_int all <= 10_000Z * of_int s && 10_000Z * of_int s <'), ('sown_percent', 'let top = Bigint.mul 80_000Z', 'let top = Bigint.mul 10_000Z')]),
 ('58', 'classes 8, 9 and 11', 'both', [('sown_percent', '(8, 10, 11)', '(8, 9, 11)'), ('sown_percent', 'z a 10 n', 'z a 9 n'), ('sown_percent', 'z a 10 r', 'z a 9 r'), ('sown_percent', 'z a 8 10 11', 'z a 8 9 11'), ('sown_percent', 'z a 8 10 (', 'z a 8 9 (')]),
 ('58', 'the class of the sum and not of the mean', 'both', [('sown_percent', 'sown_level (8 * f.now) f.eight', 'sown_level f.now f.eight'), ('sown_percent', 'sown_land (8 * y.crops) eight', 'sown_land y.crops eight')]),
 ('7', 'reads the next bin of slope', 'code', [('curve_number', 'let bin = if steep then 10 else 9 in', 'let bin = if steep then 11 else 9 in')]),
 ('7', 'water without a number runs off', 'code', [('curve_number', 'else if cover >= 6 && not runs then begin', 'else if cover >= 6 && runs then begin')]),
 ('7', 'the group is not looked at', 'definition', [('curve_number', 'else if g < 0 || g > 3 then (match a with No_group', 'else if g < 0 then (match a with No_group')]),
 ('7', 'crops on A have 65', 'both', [('curve_number', 'of_group g 64 75 82 85', 'of_group g 65 75 82 85'), ('curve_number', 'of_group_def g 64', 'of_group_def g 65'), ('curve_number', 'of_group_def h 64', 'of_group_def h 65')]),
 ('7', 'grass on C has 47', 'both', [('curve_number', '| 1 | 2 -> of_group g 39 61 74 80', '| 1 -> of_group g 39 61 47 80 | 2 -> of_group g 39 61 74 80')]),
 ('7', 'water has 0', 'both', [('curve_number', '| _ -> 100\n', '| _ -> 0\n')]),
 ('7', 'grass and crops are exchanged', 'both', [('curve_number', '2 -> 1 | 3 -> 6 | 4 -> 4', '2 -> 4 | 3 -> 6 | 4 -> 1')]),
 ('193', 'lost and counted are exchanged', 'code', [('density', 'times_area l a else', 'times_area a l else')]),
 ('193', 'the rate of the first region for all', 'code', [('density', 'let d = get rates r in', 'let d = get rates 0 in')]),
 ('193', '0 for a pixel that is not known', 'definition', [('density', 'item s.before i = 0 then d = 0 else d = -1', 'item s.before i = 0 then d = 0 else d = 0')]),
 ('193', 'a tenth of the area', 'both', [('density', '<= 625_000_000Z * of_int lost && 625_000_000Z * of_int lost <', '<= 62_500_000Z * of_int lost && 62_500_000Z * of_int lost <'), ('density', 'yn = 625_000_000Z', 'yn = 62_500_000Z')]),
 ('193', '0 where the region has no rate', 'both', [('density', '| None -> d = -2)', '| None -> d = 0)'), ('density', '| None -> d = -2\n', '| None -> d = 0\n'), ('density', '(prediction_of_def s r (-2)); -2', '(prediction_of_def s r 0); 0')]),
 ('193', 'the application learns from the test', 'both', [('density', '= application_stage m far 0', '= test_stage m far 0'), ('density', 'application_stage_def', 'test_stage_def'), ('density', 'Risk.application_clean', 'Risk.test_clean')]),
 ('193', 'the threshold 25 m farther', 'code', [('density', 'let far = threshold.far in\n      let c', 'let far = threshold.far + 25 in\n      let c')]),
 ('203', 'the upper end of the root', 'code', [('distances', '(Exact.is_root_def x low); low end', '(Exact.is_root_def x low); high end')]),
 ('203', 'zero without a target', 'code', [('distances', '(is_distance_def l s h w y x (-1)); -1 end', '(is_distance_def l s h w y x (-1)); 0 end')]),
 ('203', 'the width for its square', 'definition', [('distances', 'Side w -> of_int w * of_int w |', 'Side w -> of_int w |')]),
 ('203', 'the width for its square', 'both', [('distances', 'Side w -> of_int w * of_int w |', 'Side w -> of_int w |'), ('distances', 'let w = Bigint.of_int w in Bigint.mul w w', 'Bigint.of_int w')]),
 ('203', 'the value above the target', 'both', [('to_target', 'high = i.target', 'high = i.target + 1')]),
 ('203', 'the value for no data is a target', 'both', [('to_target', 'gap = i.gap }', 'gap = None }')]),
 ('222', 'orders 3 to 6', 'code', [('to_feature', 'let z = mask { low = 3; high = 7; gap = None } m', 'let z = mask { low = 3; high = 6; gap = None } m')]),
 ('222', 'orders from 2', 'definition', [('to_feature', 'Marked z -> is_mask { low = 3;', 'Marked z -> is_mask { low = 2;')]),
 ('222', 'orders from 2', 'both', [('to_feature', '{ low = 3;', '{ low = 2;')]),
 ('222', 'a metre has 100 squares of a centimetre', 'both', [('distances', 'Ground a -> 100Z * of_int', 'Ground a -> 1Z * of_int'), ('distances', 'Bigint.mul 100Z (', 'Bigint.mul 1Z (')]),
 ('222', 'any road value from 1', 'both', [('to_feature', '{ low = 1; high = 1;', '{ low = 1; high = 9;')]),
 ('222', 'the lowest class in every tie', 'both', [('to_feature', 'Built_up (tie\', years\') -> tie === tie\'', 'Built_up (tie\', years\') -> tie\' === Lowest'), ('to_feature', 'Built_up (tie, years) in', 'Built_up (Lowest, years) in')]),
 ('121', 'the sums of the other scale', 'code', [('position_index', 'indexes f.large_position f.large_sums in', 'indexes f.large_position f.small_sums in')]),
 ('121', 'one thousandth higher', 'code', [('position_index', '4_000_000_001 + 500 in', '4_000_000_001 + 501 in')]),
 ('121', 'half a point without rounding', 'definition', [('position_index', '(Root.far s.n s.sum t) (q - 500)\n\nmodule', '(Root.far s.n s.sum t) (q - 5)\n\nmodule')]),
 ('121', 'no half', 'both', [('position_index', '(Root.far s.n s.sum t) (q - 500)\n\nmodule', '(Root.far s.n s.sum t) q\n\nmodule'), ('position_index', '4_000_000_001 + 500 in', '4_000_000_001 in')]),
 ('121', 'tens for hundreds', 'both', [('position_index', '100_000Z * (n * of_int t - sum)\nend', '10_000Z * (n * of_int t - sum)\nend')]),
 ('121', '0 where all positions are equal', 'both', [('position_index', '<= 0 then q = none ()', '<= 0 then q = (if t = none () then none () else 500)'), ('position_index', 'if Bigint.compare v 0Z <= 0 then none ()', 'if Bigint.compare v 0Z <= 0 then 500'), ('position_index', '(is_index_def s (at p r i) (none ()));', '(is_index_def s (at p r i) (none ()); is_index_def s (at p r i) 500);')]),
]
def compile_(folder, *args): return subprocess.run([voxc, *args], cwd=folder, capture_output=True, text=True)
def one(b):
    entry, name, kind, changes = b; files = [f for f in ORDER if f in {c[0] for c in changes}]
    if len(sys.argv) > 1 and not all(w in f'{entry} {name} {kind}' for w in sys.argv[1:]): return None
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)/'b'; shutil.copytree(out, t)
        text = {f: (here/f'{f}.ml').read_text() for f in ORDER}
        for f, old, new in changes:
            if old not in text[f]: return b, 'NOT FOUND in the text: ' + old
            text[f] = text[f].replace(old, new)
        # the changed files, and those after them that use them
        uses = {'two_codes': ['trees', 'single', 'sown_percent'], 'distances': ['to_target', 'to_feature']}
        todo = [f for f in ORDER if f in files or any(f in uses.get(g, []) for g in files)]
        for f in todo:
            pack = PACK.get(f); d = t/f'{pack}_part' if pack else t
            (d/f'{f}.ml').write_text(text[f])
            r = compile_(d, *(['-I', '..'] if pack else []), '-O3', *(['-for-pack', pack.capitalize()] if pack else []), '-c', f'{f}.ml')
            if r.returncode:
                said = r.stderr; proof = 'could not be proved' in said or 'solver' in said or 'timeout' in said.lower()
                where = re.search(r'File "(\S+)", lines? (\d+)', said[said.rfind('File "', 0, said.find('Error')):])
                return b, (f'rejected at {where[1]}:{where[2]}' if proof else 'NOT A PROOF: ' + said[said.find('Error'):][:160].replace('\n', ' '))
        script = (here/'build.sh').read_text(); packs = {PACK[f] for f in todo if f in PACK}
        for p in packs:
            line = next(l for l in re.sub(r'\\\n', ' ', script).splitlines() if f'packed {p.capitalize()}' in l)
            names = [w.split('/')[-1] for g in line.split(f'packed {p.capitalize()}')[1].split(';;')[0].split() for w in ([g] if '{' not in g else g[g.find('{') + 1:-1].split(','))]
            r = compile_(t/f'{p}_part', '-I', '..', '-O3', '-pack', '-o', f'../{p}.cmx', *[f'{n}.cmx' for n in names])
            if r.returncode: return b, 'PACK: ' + r.stderr[:200]
        cmx = [w for w in LINK]
        r = compile_(t, '-O3', *cmx, 'job.ml', 'edges.ml', '-o', 'edges')
        if r.returncode: return b, 'LINK: ' + r.stderr[:200]
        r = subprocess.run([t/'edges'], capture_output=True, text=True)
        if r.returncode: return b, f'found by an example ({r.stdout.count("WRONG")} wrong)'
        return b, 'nothing changed' if name == 'nothing changed' else 'MISSED'
LINK = (out/'link.txt').read_text().split()
bad = 0; count = {}
with ThreadPoolExecutor(3) as pool:
    for r in pool.map(one, B):
        if r is None: continue
        (entry, name, kind, _), what = r
        print(f'{entry:4} {kind:11} {name:45} {what}', flush=True)
        ok = what.startswith(('rejected', 'found')) or what == 'nothing changed'; bad += not ok
        if entry != '-': count[what.split()[0]] = count.get(what.split()[0], 0) + 1
print(count, 'all found' if not bad else f'{bad} WRONG'); sys.exit(bad > 0)

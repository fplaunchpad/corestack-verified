"""Deliberate mistakes, one at a time. Vox has to reject each of the first list, with a proof that
fails. The second list has mistakes in the definition that no law sees: the code follows the
definition, so it compiles, and a worked example of the rule has to fail. Needs build.sh first."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/water/obj'
PROVED = ['water_spec', 'water_valid', 'water_laws', 'water_accept', 'water_figures', 'water_kernel']
S, V, L, A, F, K = PROVED
REJECTED = {
 # code
 'gives 0 for a missing total of a body': (K, 'if gone then (-1Z) else sum_list', 'if gone then 0Z else sum_list'),
 'swaps the two values of gaps': (K, 'if i.gaps = 0 then not (some_of', 'if i.gaps = 1 then not (some_of'),
 'takes the pixels of one body for another': (K, 'let after = sort body mid high (half body (mid - 1) false l) rest', 'let after = sort body mid high (half body (mid - 1) true l) rest'),
 'loses a body at the middle': (K, 'sort body low mid (half body (mid - 1) true l) after', 'sort body low (mid - 1) (half body (mid - 1) true l) after'),
 'skips the last body': (K, 'sort x.body 1 (Iarray.length i.lists + 1)', 'sort x.body 1 (Iarray.length i.lists)'),
 'skips the last pixel': (K, 'sort x.body 1 (Iarray.length i.lists + 1) (down (size x)) []', 'sort x.body 1 (Iarray.length i.lists + 1) (down (size x - 1)) []'),
 'swaps rabi and zaid': (K, 'let zaid = total_of i b g (Area (Zaid, y)) in', 'let zaid = total_of i b g (Area (Rabi, y)) in'),
 'counts all pixels for each watershed': (K, 'sum_list i.years x (Held w) t g', 'sum_list i.years x Everywhere t g'),
 'counts a missing part as 0': (K, 'some_gone = gone v || s.some_gone', 'some_gone = s.some_gone'),
 'makes any missing body spoil every watershed': (K, '    else s\n', '    else { s with some_gone = s.some_gone || gone (look a t) }\n'),
 'has 0 for a watershed without a body': (K, 'else if w = 0 || i.bare = 1 || s.some_part then s.parts', 'else if true then s.parts'),
 'takes the first watershed for the left-over': (K, 'let left_over = shed_areas_of i gs l 0 in', 'let left_over = shed_areas_of i gs l 1 in'),
 'gives each watershed the areas of the one before': (K, 'let a = shed_areas_of i gs l (w + 1) in', 'let a = shed_areas_of i gs l w in'),
 'forgets the last year': (K, '  if y < i.years then\n    let kharif = total_of', '  if y < i.years - 1 then\n    let kharif = total_of'),
 'accepts a body without a pixel': (K, 'some_of i x b g Exists && all', 'all'),
 'does not check the pixels': (K, 'if good_pixels i x then', 'if true then'),
 'does not check a layer': (K, 'if good_layer i l then', 'if true then'),
 'asks only the first pixel whether a body has data': (K, 'some_list i.years x q g', '(match g with p :: _ -> holds i.years x q p | [] -> false)'),
 'asks for the areas of the next body': (K, 'let each = years_of i b g 0 in', 'let each = years_of i (b + 1) g 0 in'),
 'puts the largest body number in no group': (K, '(mid - 1) false mid high l rest', '(mid - 1) true mid high l rest'),
 'keeps the extent of a body for its watershed': (K, 'let extent = shed_total_of i gs l w Extent in', 'let extent = shed_total_of i gs l w (Area (Kharif, 0)) in'),
 'gives a layer that is refused an answer without watersheds': (K, 'then Accepted (results_of i (pieces_of i)) else Refused', 'then Accepted (results_of i (pieces_of i)) else Accepted { bodies = []; sheds = []; left_over = { each = []; extent = 0Z } }'),
 # definition, seen by a law
 'definition divides a part by the number of watersheds': (S, 'then equal_part t (Iarray.length l) (e - 1)', 'then equal_part t (1 + Iarray.length l) (e - 1)'),
 'definition takes the oldest year for the extent of a layer': (S, 'then share (big l.area (y - 1) (b - 1)) (big l.k (y - 1) (b - 1))', 'then (if 1 < y && 0 < cell l.area 0 (b - 1) && 0 < cell l.k 0 (b - 1) then share (big l.area 0 (b - 1)) (big l.k 0 (b - 1)) else share (big l.area (y - 1) (b - 1)) (big l.k (y - 1) (b - 1)))'),
 'definition stops at the first body for missing data': (S, '|| any_missing i w t later (b + 1)', ''),
 'definition leaves out the last body': (S, 'if b <= Iarray.length i.lists then body_areas', 'if b < Iarray.length i.lists then body_areas'),
 'definition counts years that do not count': (S, 'then 0Z else 1Z)', 'then 1Z else 1Z)'),
 'refuses a list with two 0s': (V, '(item l (m - 1) = 0 || not (listed l (item l (m - 1)) (m - 1)))', 'not (listed l (item l (m - 1)) (m - 1))'),
 'refuses a number at its limit': (V, 'item a (k - 1) <= high', 'item a (k - 1) < high'),
 'refuses a pixel in 0 that its body does not list': (V, '(item x.holder (k - 1) = 0\n     || (match', '((match'),
 'accepts rabi above kharif': (V, 'cell l.kr y (b - 1) <= cell l.k y (b - 1)', 'true'),
 'accepts any body number': (V, 'full x.body (size x) 1 (Iarray.length i.lists)', 'full x.body (size x) 0 (Iarray.length i.lists)'),
 'accepts cropped land of -2': (V, 'v = -1 || v = 0', 'v = -2 || v = -1 || v = 0'),
 'allows no difference between area and share': (V, '(Bigint.add 1_000_000Z extent)', '0Z'),
 'definition rounds down': (S, 'Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b)', 'Bigint.div a b'),
 'definition rounds a half down': (S, 'Bigint.div (Bigint.add (Bigint.mul 2Z a) b) (Bigint.mul 2Z b)', 'Bigint.div (Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z) (Bigint.mul 2Z b)'),
 'definition has a share in hundredths of a percent': (S, 'rounded (Bigint.mul 1_000_000Z part) whole', 'rounded (Bigint.mul 10_000Z part) whole'),
 'definition has water in zaid only for class 3': (S, '| Rabi -> c = 3 || c = 4', '| Rabi -> c = 3'),
 'definition leaves the last year out of the extent': (S, '| Extent -> ever_wet x p n', '| Extent -> ever_wet x p (n - 1)'),
 'definition loses what the division leaves': (S, '(Bigint.sub (Bigint.add t (Bigint.of_int m)) (Bigint.of_int (1 + e)))', 't'),
 'definition gives the rest of a division twice': (S, '(Bigint.of_int (1 + e))) (Bigint.of_int m)', '(Bigint.of_int e)) (Bigint.of_int m)'),
 'definition gives nothing for pixels in 0 outside the list': (S, 'i.split = 1 && some i.years x b (Lies w) (size x)', 'false'),
 'definition gives every watershed the whole body': (S, '| Held w -> item x.holder p = w', '| Held w -> true || item x.holder p = w'),
 'definition skips the parts of each second body': (S, '(add_parts i w t later (b + 1))', '(add_parts i w t later (b + 2))'),
 'definition compares with rabi': (S, 'if i.base = 0 then look a (Area (Kharif, y)) else a.extent', 'if i.base = 0 then look a (Area (Rabi, y)) else a.extent'),
 'accepts split 1 for a layer': (V, 'i.split = 0\n  && full l.given', 'full l.given'),
 'accepts a list of any length': (V, '1 <= Iarray.length l && Iarray.length l <= 100', 'true'),
 'swaps the two values of gaps in the definition and the code': (None, 'i.gaps = 0', 'i.gaps = 1'),
 'puts 500 m2 in the lowest class': (S, 'more 5_000_000Z extent', 'more 5_000_001Z extent'),
 'swaps the two values of bare': (None, 'i.bare = 1', 'i.bare = 0'),
 'takes a total area of 0 for an extent': (S, 'else if 0 < item l.whole (b - 1) then', 'else if true then'),
 'accepts a watershed twice in a list': (V, 'item l (m - 1) = 0 || not (listed l (item l (m - 1)) (m - 1))', 'true'),
}
EXAMPLES = {
 'counts class 0 as data': (S, 'has_data (c : int) = 1 <= c', 'has_data (c : int) = 0 <= c'),
 'counts missing cropped land as 0': (S, 'if one = -1 || two = -1 || three = -1 then (-1Z)', 'if false then (-1Z)'),
 'takes the other single crop in rabi': (S, '| Rabi -> cell c.only_other y (w - 1)', '| Rabi -> cell c.only_kharif y (w - 1)'),
 'divides kharif by rabi': (S, '(sum_of i w a (Mean_area Rabi) i.years)) (sum_of i w a (Mean_area Kharif) i.years)', '(sum_of i w a (Mean_area Kharif) i.years)) (Bigint.add 1Z (sum_of i w a (Mean_area Rabi) i.years))'),
 'allows a difference of 2 more': (V, '(Bigint.add 1_000_000Z extent)', '(Bigint.add 3_000_000Z extent)'),
}
def compile_with(change, link):
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.stem in ('values', 'rounding') and f.suffix != '.ml': shutil.copy(f, t)
        for f in PROVED + ['edges']: shutil.copy(here/f'{f}.ml', t)
        if change:
            part, a, b = change; found = 0
            for f in [part] if part else [S, K]:
                p = t/f'{f}.ml'; s = p.read_text(); n = s.count(a); found += n
                p.write_text(s.replace(a, b) if part is None else s.replace(a, b, 1))
            assert found, f'the text to change is not there: {a}'
        voxc = str(here.parent/'areas/voxc')
        for f in PROVED:
            r = subprocess.run([voxc, '-c', f + '.ml'], cwd=t, capture_output=True, text=True, stdin=subprocess.DEVNULL)
            if r.returncode: return 'rejected' if 'could not be proved' in r.stdout + r.stderr else 'other error', f + ': ' + (r.stdout + r.stderr)[:400]
        if not link: return 'accepted', ''
        r = subprocess.run([voxc, *(f + '.cmx' for f in ['values', 'rounding'] + PROVED), 'edges.ml', '-o', 'edges'], cwd=t, capture_output=True, text=True, stdin=subprocess.DEVNULL)
        if r.returncode: return 'other error', r.stderr[:400]
        r = subprocess.run([str(t/'edges')], capture_output=True, text=True)
        return ('examples agree' if r.returncode == 0 else 'example fails'), r.stdout[:200] + r.stderr[:200]
bad = 0
with ThreadPoolExecutor(4) as pool:
    assert compile_with(None, True)[0] == 'examples agree', 'the unchanged files do not pass'
    print('unchanged: accepted, and all examples agree')
    for table, link, want in ((REJECTED, False, ('rejected',)), (EXAMPLES, True, ('example fails',))):
        good = 0
        for name, (got, out) in zip(table, pool.map(lambda c: compile_with(c, link), table.values())):
            ok = got in want; good += ok; bad += not ok
            print(f'{got:14} {name}', '' if ok else '  <-- NOT EXPECTED ' + out)
        print(f'{good} of {len(table)}: {want[0]}')
sys.exit(bad > 0)

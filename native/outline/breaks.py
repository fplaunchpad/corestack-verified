"""Deliberate mistakes, in the code alone, in the definition alone, and the same one in both. Vox has to reject
each with a proof that fails. Where the solver reaches its limit, the mistake is rejected but not refuted.
Needs build.sh first."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/outline'; ORDER = (here/'order.txt').read_text().split()
north = [('spec', 'if a.y > y then (if b.y > y', 'if a.y >= y then (if b.y >= y'), ('spec', 'else if b.y > y then', 'else if b.y >= y then')]
CHANGES = {
 # code
 'refuses every outline': [('kernel', 'if is_far g x.w then', 'if true then')],
 'answers with an empty window': [('kernel', '  | first :: rest ->\n    let x = extremes first rest in\n    let refused', '  | _ :: _ -> let none : spans iarray = [: :] in let w = { row = 0; col = 0; width = 0; rows = none } in Outline w\n  | first :: rest ->\n    let x = extremes first rest in\n    let refused')],
 'calls an outline too wide that is not': [('kernel', 'if 40_000 < width then', 'if 4_000 < width then')],
 'names the wrong corners in a refusal': [('kernel', 'Too_wide (x.w, x.e)', 'Too_wide (x.e, x.w)')],
 'allows wider windows': [('kernel', 'if 40_000 < width then', 'if 50_000 < width then')],
 'has a window one column too narrow': [('kernel', 'let width = first_column g x.e - col in', 'let width = first_column g x.e - col - 1 in')],
 'has a window one row too low': [('kernel', 'let height = row_south g x.s - row in', 'let height = row_south g x.s - row - 1 in')],
 'starts the window one column late': [('kernel', 'let col = first_column g x.w in', 'let col = first_column g x.w + 1 in')],
 'forgets the last edge of a ring': [('kernel', '(add_edge l (first_row g l) first i es)', 'es')],
 'turns an edge upside down': [('kernel', '{ low = a; high = b; top = j; bottom = i }', '{ low = a; high = b; top = i; bottom = j }')],
 'counts the last row of an edge': [('kernel', 'if e.top <= r && r < e.bottom then clamp', 'if e.top <= r && r <= e.bottom then clamp')],
 'leaves out holes': [('kernel', 'ring_edges g ring (part_edges g rest)', 'ring_edges g ring []')],
 'leaves out all parts but the first': [('kernel', 'part_edges g part :: region_edges g rest', 'part_edges g part :: []')],
 'does not sort': [('kernel', 'insert k (sort rest)', 'k :: sort rest')],
 'sorts the wrong way': [('kernel', 'if a <= k then k :: ks', 'if k <= a then k :: ks')],
 'pairs the crossings from the wrong end': [('kernel', '  | [k] -> [{ from = -1_000_000_000_000; upto = k }]\n  | a :: b :: rest -> if b < a then { from = b; upto = a } :: pairs rest else pairs rest', '  | [k] -> []\n  | a :: b :: rest -> if b < a then { from = b; upto = a } :: pairs rest else pairs rest')],
 'has spans one column too long': [('kernel', '{ from = b; upto = a } ::', '{ from = b; upto = a + 1 } ::')],
 'rounds a crossing to the west': [('index', '* e - 1Z) / (2Z * w * e) + 1Z', '* e - 1Z) / (2Z * w * e)')],
 'gives a tie to the other column': [('index', '- (g.west + w - low.x) * e - 1Z)', '- (g.west + w - low.x) * e)')],
 'takes the corner of a pixel for its centre': [('index', '- (g.west + w - low.x) * e - 1Z)', '- (g.west - low.x) * e - 1Z)')],
 'takes the row before': [('index', '(g.north - y - h) / (2Z * h) + 1Z', '(g.north - y - h) / (2Z * h)')],
 'cuts off far columns too soon': [('index', '(-1_000_000_000_000) then -1_000_000_000_000', '(-1_000) then -1_000')],
 'joins the rows in the wrong order': [('kernel', 'let ab = Iarray.append a b in', 'let ab = Iarray.append b a in')],
 'paints the pixels of the next column': [('map', 'Kernel.code (member near_ col) (value_at t r col)', 'Kernel.code (member near_ (col + 1)) (value_at t r col)')],
 'paints the value of the next column': [('map', 'Kernel.code (member near_ col) (value_at t r col)', 'Kernel.code (member near_ col) (value_at t r (col + 1))')],
 'gives code 14 outside': [('map', 'let v = Kernel.code (member near_ col) (value_at t r col) in', 'let v = if member near_ col then Kernel.code true (value_at t r col) else 14 in')],
 'takes a raster of any size': [('map', '|| size bytes <> across * down then None', 'then None')],
 'refuses every raster': [('map', '  else Some { across; down; bytes }', '  else None')],
 'loses a factor of two in a binary number': [('exact', 'let v = of_int m * power 2Z i * power 5Z 20 in', 'let v = of_int m * power 2Z i * power 5Z 20 * 2Z in')],
 'loses a factor of ten in a decimal': [('exact', 'Stdlib.( - ) 20 k in\n', 'Stdlib.( - ) 19 k in\n')],
 'refuses numbers that fit the unit': [('exact', '(Stdlib.( < ) e (-100))', '(Stdlib.( < ) e (-10))')],
 # definition alone
 'definition leaves out the last edge': [('spec', 'differ (odd_path first rest x y) (crosses (last first rest) first x y)', 'odd_path first rest x y')],
 'definition gives a centre on an edge to the west': [('spec', '* (high.y - low.y) < (y', '* (high.y - low.y) <= (y')],
 'definition has the hole in the part': [('spec', 'differ (in_ring ring x y) (in_part rest x y)', '(in_ring ring x y || in_part rest x y)')],
 'definition counts parts even-odd': [('spec', 'in_part part x y || in_region rest x y', 'differ (in_part part x y) (in_region rest x y)')],
 'definition counts a corner on the ray as north': north,
 'definition has rows going north': [('spec', '(g.north - (2Z', '(g.north + (2Z')],
 'definition of a right window forgets the east': [('answer', '&& p.x <= centre_x g (col + width)', '')],
 'definition of a right window forgets the rows': [('answer', '    row_right g region (row_at rows (n - 1)) (row + (n - 1)) col width && rows_right', '    rows_right')],
 'definition of a right row forgets columns': [('answer', 'then\n    member s (col + (n - 1)) = belongs g region r (col + (n - 1)) &&', 'then\n    (n < 3 || member s (col + (n - 1)) = belongs g region r (col + (n - 1))) &&')],
 'definition of a right map forgets the width': [('map', 'Iarray.length a = width && cells_right g region t a (row + (n - 1)) col width\n', 'cells_right g region t a (row + (n - 1)) col width\n')],
 'definition of a right map forgets the rows': [('map', '    && map_right g region t z row col width (n - 1)\n  else true', '  else true')],
 # definition and code together
 'both take the corner of a pixel for its centre': [('spec', '(g.west + (2Z * of_int c + 1Z) * h)', '(g.west + (2Z * of_int c) * h)'),
   ('index', '(x - g.west - w - 1Z)', '(x - g.west - 1Z)'), ('index', '- (g.west + w - low.x) * e - 1Z)', '- (g.west - low.x) * e - 1Z)'),
   ('index', '{u : unit | (o + (2Z * c + 1Z) * w) * e = (2Z * w * e) * c + (o + w) * e}', '{u : unit | (o + (2Z * c) * w) * e = (2Z * w * e) * c + o * e}'),
   ('index', 'expand (of_int c) w; below d (x - g.west - w) (of_int c)', 'expand (of_int c) w; below d (x - g.west) (of_int c)'),
   ('index', 'below d (t - (g.west + w - low.x) * e) (of_int c)', 'below d (t - (g.west - low.x) * e) (of_int c)')],
 'both leave out the last edge': [('spec', 'differ (odd_path first rest x y) (crosses (last first rest) first x y)', 'odd_path first rest x y'),
   ('kernel', '(add_edge l (first_row g l) first i es)', 'es'), ('kernel', '    add_edge_right g l first es r c;\n    path_edges_right g first rest (add_edge l (first_row g l) first (first_row g first) es) r c', '    path_edges_right g first rest es r c')],
 'both leave out holes': [('spec', '  | ring :: rest -> differ (in_ring ring x y) (in_part rest x y)', '  | ring :: _ -> in_ring ring x y'), ('kernel', 'ring_edges g ring (part_edges g rest)', 'ring_edges g ring []')],
 'both leave out all parts but the first': [('spec', '  | part :: rest -> in_part part x y || in_region rest x y', '  | part :: _ -> in_part part x y'), ('kernel', 'part_edges g part :: region_edges g rest', 'part_edges g part :: []')],
 'both count a corner on the ray as north': north+[('index', '(g.north - y - h) / (2Z * h) + 1Z', '(g.north - y - h - 1Z) / (2Z * h) + 1Z'), ('index', '(y > centre_y g r)', '(y >= centre_y g r)')],
 'both give a centre on an edge to the west': [('spec', '* (high.y - low.y) < (y', '* (high.y - low.y) <= (y'), ('index', '- (g.west + w - low.x) * e - 1Z)', '- (g.west + w - low.x) * e)')],
 'both have the edge of a map in code 14': [('map', 'then\n    Zone.pixel a (n - 1) = Zone.meaning (member s (col + (n - 1)))', 'then\n    Zone.pixel a (n - 1) = Zone.meaning (n = 1 || member s (col + (n - 1)))')],
 'both have the numbers in another unit': [('exact', 'let[@def] degree (u : unit) = power 2Z 100 * power 5Z 20', 'let[@def] degree (u : unit) = power 2Z 100 * power 5Z 19')],
}
def one(item):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for m in ('zone', 'kernel'):
            for e in ('cmi', 'cmx', 'o'): shutil.copy(built/f'{m}.{e}', t)
        for m in ORDER: shutil.copy(here/f'{m}.ml', t)
        for part, a, b in changes:
            p = t/f'outline_{part}.ml'; s = p.read_text(); assert s.count(a) >= 1, f'{name}: the text to change is not there: {a}'
            p.write_text(s.replace(a, b, 1))
        for m in ORDER:
            r = subprocess.run([str(here.parent/'areas/voxc'), '-w', '-a', '-c', m+'.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, m, r.stdout+r.stderr
    return name, '', ''
if __name__ == '__main__':
    name, where, out = one(('nothing changed', []))
    if where: sys.exit('the unchanged files do not compile:\n'+out[:600])
    print('accepted    nothing changed'); bad = 0; seen = []
    with ThreadPoolExecutor(5) as pool:
        for name, where, out in pool.map(one, CHANGES.items()):
            how = 'counterexample' if '(counterexample' in out else 'no proof found' if 'could not be proved' in out else \
                'solver limit' if 'exceeded its resource limit' in out or 'timed out' in out else None
            seen.append(how); bad += how is None
            print('rejected   ' if how else 'ACCEPTED   ' if not where else 'OTHER ERROR', name, f'[{where[8:]}, {how}]' if how else out[:500])
    print(f'{len(CHANGES)-bad} of {len(CHANGES)} rejected:', ', '.join(f'{seen.count(h)} {h}' for h in ('counterexample', 'no proof found', 'solver limit'))); sys.exit(bad > 0)

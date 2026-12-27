"""Makes one mistake at a time in the program or its laws. Vox has to reject each.

Run build.sh first. The modules before the changed one are taken as built."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent.resolve()
built = here.parent / 'build/suitability/objects'
FILES = [pathlib.Path(m).name for m in (here / 'order.txt').read_text().split() if m.startswith('native/suitability')]
CHANGES = {
 # arrays
 'fills one place too few': ('fill', 'if i = 0 then a else fill', 'if i <= 1 then a else fill'),
 'writes the value one place off': ('fill', 'put ok n (i - 1) a (f (i - 1))', 'put ok n (i - 1) a (f (if i = n then i - 1 else i))'),
 # the nearest pixel
 'takes 1 for a "yes" pixel itself': ('near', 'let v = if yes l i (y + 1) then 0 else more u in', 'let v = if yes l i (y + 1) then 1 else more u in'),
 'does not count the row above': ('near', 'let v = if yes l i (y + 1) then 0 else more u in', 'let v = if yes l i (y + 1) then 0 else u in'),
 'looks only upwards': ('near', 'let v = least (off 0 u) (off 0 d) in', 'let v = off 0 u in'),
 'adds the rows without the square': ('near_laws', 'let[@def] across (d : int) (v : int) = if v = nowhere then nowhere else d * d + v', 'let[@def] across (d : int) (v : int) = if v = nowhere then nowhere else d + v'),
 'takes the nearest in the column of the pixel': ('near', 'if t < b then scan', 'if false then scan'),
 'keeps the farther column': ('near', 'if t < b then scan', 'if t > b then scan'),
 'stops one column early': ('near', '  if i = ch + 1 then #{', '  if i >= ch then #{'),
 'stops a search at the first column that is no better': ('near', 'else scan l h w y v x cl ch (i + 1) c b', 'else #{ at = c; value = b }'),
 'leaves out the winner of the middle on the right': ('near', 'v (m + 1) hi f.#at ch a', 'v (m + 1) hi (f.#at + 1) ch a'),
 'leaves out the winner of the middle on the left': ('near', 'v lo m cl f.#at a', 'v lo m cl (f.#at - 1) a'),
 'swaps the columns of the two halves': ('near', 'v lo m cl f.#at a', 'v lo m f.#at ch a'),
 'takes the corner of the 30 m pixel': ('near', 'let a = above_row l w y (above_row l w (y - 1) above) in', 'let a = above_row l w (y - 1) above in'),
 'reads 10 m rows as 30 m rows': ('near', 'let y = 3 * k in', 'let y = k in'),
 'solves the row below the centre': ('near', 'one_row z l h n w (y + 1) a b s.answers', 'one_row z l h n w (y + 2) a b s.answers'),
 'gives the place of another column': ('near', 'let v = Iarray.Refined.get row x in\n  ghost_', 'let v = Iarray.Refined.get row (if x = 0 then 0 else x - 1) in\n  ghost_'),
 'looks 256 pixels far': ('near', 'let t = across (x - i) (Iarray.Refined.get v i) in', 'let t = if x - i > 256 then nowhere else across (x - i) (Iarray.Refined.get v i) in'),
 # labels
 'takes an equal distance as nearer': ('pixel', 'n < q || (n = q && 0 < Int.Refined.rem l a)', 'n <= q'),
 'divides and forgets the rest': ('pixel', 'n < q || (n = q && 0 < Int.Refined.rem l a)', 'n < q'),
 'compares with the metres and not the squares': ('pixel', '    let l = c * c * 10_000 in\n    let q', '    let l = c * 10_000 in\n    let q'),
 'never includes a limit': ('pixel', 'below_of q s.limit || (s.included && equal_of q s.limit)', 'below_of q s.limit'),
 'always includes a limit': ('pixel', '(s.included && equal_of q s.limit)', '(equal_of q s.limit)'),
 'takes the second test that holds': ('pixel', 'then s.label else first_label_of t q (k + 1)', 'then first_label_of t q (k + 1) else s.label'),
 'gives a missing value the best label always': ('pixel', 'if is_missing q then settled c.missing (worst_test t 0)', 'if is_missing q then 1'),
 'takes the choice for unlisted for missing': ('pixel', 'if is_missing q then settled c.missing (worst_test t 0)', 'if is_missing q then settled c.unknown (worst_test t 0)'),
 'puts the upper end in a wanted range': ('pixel', 'not (below_of q a) && below_of q b', 'not (below_of q a) && (below_of q b || equal_of q b)'),
 'reads only the first range': ('pixel', 'b || in_ranges_of r q (k + 1)', 'b'),
 # scores
 'swaps carbon and CEC of the topsoil': ('pixel', '(measured_of i topsoil_carbon x y) (measured_of i topsoil_cec x y)', '(measured_of i topsoil_cec x y) (measured_of i topsoil_carbon x y)'),
 'takes the pH of the topsoil twice': ('pixel', 'let ph\' = measured_of i subsoil_ph x y in', 'let ph\' = measured_of i topsoil_ph x y in'),
 'swaps soil and topography': ('pixel', 'sum5 w.final climate soil topography', 'sum5 w.final climate topography soil'),
 'forgets the hundredfold of drainage': ('pixel', '(hundredfold (soil_label i drainage x y))', '(soil_label i drainage x y)'),
 'uses the area of the first row': ('pixel', '(distance near_road (item i.areas y))', '(distance near_road (item i.areas 0))'),
 'uses the area of a 30 m pixel for houses': ('pixel', '(item i.small_areas (3 * y + 1))', '(item i.areas y)'),
 'takes the distance to streams for roads': ('pixel', '(distance near_road (item', '(distance near_stream (item'),
 'shows a class on every land': ('pixel', 'let state = if not (shown i.profile class_) then 2 else', 'let state ='),
 'gives a class without a score': ('pixel', 'if state = 4 then class_of', 'if state >= 3 then class_of'),
 'gives land without a class the label of code 0': ('pixel', '(if class_ = 0 then no_code else class_)', 'class_'),
 'gives scores outside the area': ('pixel', '  if cell i.inside x y = 1 then begin', '  if cell i.inside x y >= 0 then begin'),
 # the whole
 'swaps columns and rows': ('whole', 'near_roads x y)', 'near_roads y x)'),
 'searches houses at 30 m': ('whole', 'Near.nearest_rows Near.Third houses h (3 * h) w (3 * w) s3', 'Near.nearest_rows Near.Each houses h h w w s'),
 'counts every pixel for those with a class': ('whole', 'With_class -> f.state = 4', 'With_class -> true'),
 'counts land without a score': ('whole', 'With_class -> f.state = 4', 'With_class -> f.state >= 3'),
 'skips the last row of a site': ('whole', '  if y = h then n\n', '  if y + 1 >= h then n\n'),
 'swaps the two divisors': ('whole', '| Leave -> number_of i s With_class w h p | Count -> number_of i s Every w h p', '| Leave -> number_of i s Every w h p | Count -> number_of i s With_class w h p'),
 'calls a half unsuitable': ('whole', 'else if 2 * good >= n then', 'else if 2 * good > n then'),
 'gives the share of the suitable always': ('whole', 'share (n - good) n absent', 'share good n absent'),
 'calls a site without a class unsuitable': ('whole', 'n = 0 then { suitable = absent;', 'n = 0 then { suitable = 0;'),
 'answers for a tehsil': ('whole', 'if not (binary i.choices.scale) || n = 0 then', 'if n = 0 then'),
 'names 337.5 north-west': ('whole', 'let aspect_name = if l = 8 then 0 else l in', 'let aspect_name = if l = 8 then 7 else l in'),
 'accepts everything': ('whole', 'let accepted = acceptable i in', 'let accepted = true in'),
 'refuses everything': ('whole', 'let accepted = acceptable i in', 'let accepted = false in'),
 # the definition, against its laws
 'takes the farther of two': ('spec', 'let[@def] least (a : int) (b : int) = if b < a then b else a', 'let[@def] least (a : int) (b : int) = if b < a then a else b'),
 'lets the first year win a tie': ('spec', '    | Lowest -> lower (lower a b) c', '    | Lowest -> if votes a then a else b'),
 'accepts class 14': ('spec', 'let[@def] votes (c : int) = 1 <= c && c <= 13', 'let[@def] votes (c : int) = 1 <= c && c <= 14'),
 'allows weights below 0': ('spec', 'numbers_ok w 0 100 0 0', 'numbers_ok w (-100) 100 0 0'),
 'allows a label of 6': ('spec', 'let[@def] label_ok (l : int) = 1 <= l && l <= 5', 'let[@def] label_ok (l : int) = 1 <= l && l <= 6'),
 'counts suitable pixels beyond the site': ('spec', "  cell s.pixels x y = 1 && (match what with", "  (match what with Suitable -> true | Every -> cell s.pixels x y = 1 | With_class -> cell s.pixels x y = 1) && (match what with"),
 'has names out of order': ('spec', '[: 3_000_000; 20_000_000; 50_000_000;', '[: 3_000_000; 50_000_000; 20_000_000;'),
}


def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        first = FILES.index(change[0]) if change else 0
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in FILES[first:]: shutil.copy(f, t)
        for m in FILES[first:]: shutil.copy(here / f'{m}.ml', t)
        if change:
            m, a, b = change; p = t / f'{m}.ml'; s = p.read_text()
            assert s.count(a) >= 1, f'{name}: the text to change is not there'
            p.write_text(s.replace(a, b, 1))
        for m in FILES[first:]:
            r = subprocess.run([str(here.parent / 'areas/voxc'), '-O3', '-c', m + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, m + ': ' + r.stdout + r.stderr
    return name, 0, ''


if __name__ == '__main__':
    name, code, out = one(('nothing changed', None))
    if code: sys.exit('the unchanged files do not compile:\n' + out[:600])
    print('accepted    nothing changed')
    bad = 0
    with ThreadPoolExecutor(2) as pool:
        for name, code, out in pool.map(one, CHANGES.items()):
            ok = code != 0 and 'could not be proved' in out; bad += not ok
            print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, '(' + out.split(':')[0] + ')' if ok else out[:500], flush=True)
    print(f'{len(CHANGES) - bad} of {len(CHANGES)} rejected'); sys.exit(bad > 0)

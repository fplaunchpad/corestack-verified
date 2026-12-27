"""Makes one mistake at a time in the program, its laws or its definition. Vox has to reject each.

breaks.py [FOLDER]   Run build.sh first. The modules before the changed one are taken as built.

A mistake in the definition comes with the same mistake in the program, where the program
does not run the definition itself. So only a law can find it. FOLDER is another version of
the program, with its own order.txt. A text after a star is changed in every place."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
own = pathlib.Path(__file__).parent.resolve()
here = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else own
built = own.parent / 'build/suitability/objects'
# The program, and the two blocks of the library that came out of it.
FILES = [pathlib.Path(m).name for m in (here / 'order.txt').read_text().split() if m.startswith('native/suitability') or m.endswith(('/fill', '/spelled'))]
source = lambda m: here / f'{m}.ml' if (here / f'{m}.ml').exists() else own.parent / f'library/{m}.ml'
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
 # stopping, and never ending
 'stops on a map without rows': ('whole', 'let accepted = acceptable i in', 'let accepted = acceptable i in\n  if accepted && height i = 0 then failwith "no rows";'),
 'never ends for two sites': ('whole', 'let accepted = acceptable i in', 'let rec wait (n : int) : bool = wait n in\n  let accepted = if 1 < Iarray.length i.sites then wait 0 else acceptable i in'),
 'stops on a file that is no input': ('program', '  | None -> None\n', '  | None -> failwith "no input"\n'),
 # the default profile
 'puts a slope of 5 in the first piece': ('default', 'under 50_000 1; under 100_000 2;', 'upto 50_000 1; under 100_000 2;'),
 'gives the second texture label 3': ('default', 'line 2 2; line 3 1 :]', 'line 2 3; line 3 1 :]'),
 'swaps two weights of the climate': ('default', 'climate = [: 35; 35; 15; 15 :]', 'climate = [: 35; 15; 35; 15 :]'),
 'swaps the weights of elevation and aspect': ('default', 'topography = [: 40; 40; 20 :]', 'topography = [: 20; 40; 40 :]'),
 'swaps two default tables': ('default', '  topsoil_density; ph;', '  ph; topsoil_density;'),
 'swaps two default tables of codes': ('default', 'let lines = [: topsoil_texture_lines; subsoil_texture_lines;', 'let lines = [: subsoil_texture_lines; topsoil_texture_lines;'),
 # files
 'reads missing for unknown': ('format_read', 'missing = stand_in (get w k); unknown = stand_in (get w (k + 1))', 'missing = stand_in (get w (k + 1)); unknown = stand_in (get w k)'),
 'reads latest for lowest': ('format_read', 'if n = 0 then Lowest else if n = 1 then Latest else', 'if n = 0 then Latest else if n = 1 then Lowest else'),
 'reads the two means of a site for each other': ('format_read', 'mean_aridity = get w e; mean_aspect = get w (e + 1)', 'mean_aridity = get w (e + 1); mean_aspect = get w e'),
 'reads the roads for the streams': ('format_read', 'streams = rows w pool p.p_streams', 'streams = rows w pool p.p_roads'),
 'forgets the length of a row': ('spelled', 'let r = Vox_iarray.slice w (k + 1) (k + 1 + n) in', 'let r = Vox_iarray.slice w k (k + n) in'),
 'accepts a file that goes on': ('format_read', 'if p.p_end <> Iarray.length w then None', 'if p.p_end < 0 then None'),
 'writes 0 for accepted': ('written', '[: if r.accepted then 1 else 0 :]', '[: if r.accepted then 0 else 1 :]'),
 'writes the rows in reverse order': ('written', 'let row = Iarray.Refined.get r.pixels (j - 1) in', 'let row = Iarray.Refined.get r.pixels (h - j) in'),
 # doubts
 'never doubts the areas': ('doubts', 'areas_differ = not (same_areas i);', 'areas_differ = false;'),
 'takes the edge one pixel too far': ('doubts', 'Spec.least (Spec.least (x + 1) (w - x))', 'Spec.least (Spec.least (x + 2) (w - x))'),
 # the definition, against its laws
 'takes the farther of two': ('spec', 'let[@def] least (a : int) (b : int) = if b < a then b else a', 'let[@def] least (a : int) (b : int) = if b < a then a else b'),
 'lets the first year win a tie': ('spec', '    | Lowest -> lower (lower a b) c', '    | Lowest -> if votes a then a else b'),
 'accepts class 14': ('spec', 'let[@def] votes (c : int) = 1 <= c && c <= 13', 'let[@def] votes (c : int) = 1 <= c && c <= 14'),
 'allows weights below 0': ('spec', 'numbers_ok w 0 100 0 0', 'numbers_ok w (-100) 100 0 0'),
 'allows a label of 6': ('spec', 'let[@def] label_ok (l : int) = 1 <= l && l <= 5', 'let[@def] label_ok (l : int) = 1 <= l && l <= 6'),
 'counts suitable pixels beyond the site': ('spec', "  cell s.pixels x y = 1 && (match what with", "  (match what with Suitable -> true | Every -> cell s.pixels x y = 1 | With_class -> cell s.pixels x y = 1) && (match what with"),
 'has names out of order': ('spec', '[: 3_000_000; 20_000_000; 50_000_000;', '[: 3_000_000; 50_000_000; 20_000_000;'),
}

def twice(a, b, c=None, d=None, module='pixel'):
    """The same change in the definition and in the program."""
    return [('spec', a, b), (module, c or a, d or b)]

# The definition and the program make the same mistake. Where a proof repeats the text of the
# definition for a law that still holds, the proof is changed to fit.
SAME = {
 # refuses, or accepts, what it should not
 'refuses every input': [('spec', '  3 * w <= 1_000_000 && 3 * h <= 1_000_000\n', '  3 * w <= 1_000_000 && 3 * h <= -1\n')],
 'refuses codes above 200': [('spec', 'maps_ok i.codes w h 0 255', 'maps_ok i.codes w h 0 200')],
 'refuses pixels of more than 1,000 m2': [('spec', 'numbers_ok a 1 100_000_000 1 0', 'numbers_ok a 1 10_000_000 1 0')],
 'accepts any map of streams': [('spec', ' && yes_no_ok i.streams w h', '')],
 'takes the limits of roads as any number': [('spec', 'table_ok one (road <= k)', 'table_ok one (stream <= k)')],
 'accepts a code that is given twice': [('spec', 'code_label t l.code (k + 1) = unlisted && ', '')],
 'accepts a table without a label': [('spec', ' && worst_test t 0 <> unlisted', '')],
 'never checks the sum of weights': [('spec', 'Refuse -> added w n = 100', 'Refuse -> true')],
 'gives an own profile the classes of a tehsil': [('spec', 'Own _, Five -> false', 'Own _, Five -> true')],
 # labels
 'gives a value on a limit to the other side': twice('t.included && equal_to q t.limit', 'not t.included && equal_to q t.limit', 's.included && equal_of q s.limit', 'not s.included && equal_of q s.limit'),
 'gives an unlisted value the choice for a missing one': twice('if l = unlisted then settled c.unknown (worst_test t 0)', 'if l = unlisted then settled c.missing (worst_test t 0)'),
 'takes the last label for the worst': [('spec', 'larger s.label (worst_test t (k + 1))', 'worst_test t (k + 1)')],
 'gives an unlisted code the best label': [('spec', 'if l = unlisted then settled c.unknown (worst_line t 0)', 'if l = unlisted then 1')],
 'wants nothing outside the first range': twice('in_range q one || in_ranges r q (k + 1)', 'in_range q one', '    b || in_ranges_of r q (k + 1)\n', '    b\n'),
 'gives a listed code of an own profile no label': [('spec', 'else if on_list k v then 0', 'else if on_list k v then absent')],
 # land and distances
 'takes the first year for the latest': [('spec', 'Latest -> if votes c then c else b', 'Latest -> if votes a then a else b')],
 'forgets a class of the last two years': [('spec', 'else if votes b && b = c then b', 'else if votes b && b = c && not (votes a) then b')],
 'reads the land in a corner of the pixel': [('spec', 'cover i.choices.tie i.years (3 * x + 1) (3 * y + 1)', 'cover i.choices.tie i.years (3 * x) (3 * y)')],
 'takes the area of the row above for houses': twice('(item i.small_areas (3 * y + 1))', '(item i.small_areas (3 * y))') + [
   (m, '(item i.small_areas (3 * y + 1))', '(item i.small_areas (3 * y))') for m in ('laws', 'scores')],
 'shows no class on land of class 7': [('spec', 'Default _ -> c = 5 || 7 <= c', 'Default _ -> c = 5 || 8 <= c')],
 # scores
 'swaps carbon and CEC in both': twice('(measured_label i topsoil_carbon x y)\n    (measured_label i topsoil_cec x y)', '(measured_label i topsoil_cec x y)\n    (measured_label i topsoil_carbon x y)', '(measured_of i topsoil_carbon x y) (measured_of i topsoil_cec x y)', '(measured_of i topsoil_cec x y) (measured_of i topsoil_carbon x y)') + [
   ('laws', '(measured_label i topsoil_carbon x y)\n    (measured_label i topsoil_cec x y)', '(measured_label i topsoil_cec x y)\n    (measured_label i topsoil_carbon x y)')],
 'swaps soil and topography in both': twice('(climate_of i x y) (soil_of i x y) (topography_of i x y)', '(climate_of i x y) (topography_of i x y) (soil_of i x y)', 'sum5 w.final climate soil topography', 'sum5 w.final climate topography soil') + [
   ('laws', f'(climate_of i x y) {a}{b}', f'(climate_of i x y) {b}{a}') for a, b in [('(soil_of i x y) ', '(topography_of i x y) ')] * 2],
 'takes the weight of rain for temperature': [('spec', 'else item w 0 * a + item w 1 * b + item w 2 * c + item w 3 * d\n\n', 'else item w 0 * a + item w 0 * b + item w 2 * c + item w 3 * d\n\n')],
 'begins class 2 at 1.6': [('spec', 'f < 1_500_000 then 1', 'f < 1_600_000 then 1')],
 'calls a pixel at 3 suitable': [('spec', 'Two -> if f < 3_000_000', 'Two -> if f <= 3_000_000')],
 'wants a pixel at one half': [('spec', 'Wanted -> if f > 500_000', 'Wanted -> if f >= 500_000')],
 'says 2 for land without a score': twice('if final_of i x y = absent then 3 else 4', 'if final_of i x y = absent then 2 else 4', 'if final = absent then 3 else 4', 'if final = absent then 2 else 4'),
 # sites
 'counts land without a score in both': twice('With_class -> (figures i x y).state = 4', 'With_class -> (figures i x y).state >= 3', 'With_class -> f.state = 4', 'With_class -> f.state >= 3', 'whole'),
 'swaps the two divisors in both': twice('Leave -> number i s With_class | Count -> number i s Every', 'Leave -> number i s Every | Count -> number i s With_class', '| Leave -> number_of i s With_class w h p | Count -> number_of i s Every w h p', '| Leave -> number_of i s Every w h p | Count -> number_of i s With_class w h p', 'whole'),
 'calls a half unsuitable in both': twice('else if 2 * good >= n then', 'else if 2 * good > n then', module='whole'),
 'rounds the confidence to the nearest': [('spec', 'Shares.is_share Rounding.Down Shares.Per_ten_thousand good', 'Shares.is_share Rounding.Nearest Shares.Per_ten_thousand good'),
   ('spec', 'Shares.is_share Rounding.Down Shares.Per_ten_thousand (n', 'Shares.is_share Rounding.Nearest Shares.Per_ten_thousand (n'), ('whole', 'Shares.share_of Rounding.Down', 'Shares.share_of Rounding.Nearest'), ('laws', 'let how = Rounding.Down in', 'let how = Rounding.Nearest in')],
 'begins semi-arid at 0.25': [('spec', '[: 3_000_000; 20_000_000;', '[: 3_000_000; 25_000_000;')],
 'calls 337.5 north-west in both': twice('if l = 8 then 0 else l', 'if l = 8 then 7 else l', module='whole'),
 # the default profile, with the laws changed to fit
 'puts an elevation of 2200 in the second piece': [('default', '*under 22_000_000 2', 'upto 22_000_000 2')],
 'lists an aspect of 360 nowhere': [('default', '*upto 3_600_000 3', 'under 3_600_000 3')],
 'puts a density of 1.58 in the third piece': [('default', '*under 15_800 3', 'upto 15_800 3')],
 'gives trees label 5': [('default', '*line 12 1', 'line 12 5')],
 # files
 'swaps missing and unknown in the format': [('format', 'item w k = stand_in_word c.missing && item w (k + 1) = stand_in_word c.unknown', 'item w (k + 1) = stand_in_word c.missing && item w k = stand_in_word c.unknown'),
   ('format_read', 'missing = stand_in (get w k); unknown = stand_in (get w (k + 1))', 'missing = stand_in (get w (k + 1)); unknown = stand_in (get w k)')],
 'swaps years and codes in the format': [('format', 'maps_are w p.p_codes i.codes', 'maps_are w p.p_years i.codes'), ('format', 'maps_are w p.p_years i.years', 'maps_are w p.p_codes i.years'),
   ('format_read', 'codes = maps w pool p.p_codes', 'codes = maps w pool p.p_years'), ('format_read', 'years = maps w pool p.p_years', 'years = maps w pool p.p_codes'),
   ('format_laws', 'maps w p.p_codes a.codes b.codes', 'maps w p.p_years a.codes b.codes'), ('format_laws', 'maps w p.p_years a.years b.years', 'maps w p.p_codes a.years b.years')],
 'swaps ecology and distances in the results': [('written', 'n = 6 then f.ecology_score\n  else if n = 7 then f.distances_score', 'n = 6 then f.distances_score\n  else if n = 7 then f.ecology_score')],
 'takes an empty row at the end for no row': [('spelled', '&& 0 <= n && n <= Iarray.length w - k then', '&& 0 < n && n <= Iarray.length w - k then')],
 'has a limit of 999,999 things for a list': [('format', 'n = 1_000_000} = 1_000_000', 'n = 999_999} = 999_999')],
 'has a limit of 2,000,000 things for a list': [('format', 'n = 1_000_000} = 1_000_000', 'n = 2_000_000} = 2_000_000')],
 'does not look at the mark of a limit': [('format', ' && t.included = (item w (k + 1) = 1)', ''), ('format_read', 'included = (get w (k + 1) = 1)', 'included = true')],
}


def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        parts = change if isinstance(change, list) else [change] if change else []
        parts = [p for p in parts if p[0] in FILES]
        first = min((FILES.index(m) for m, _, _ in parts), default=0)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in FILES[first:]: shutil.copy(f, t)
        for m in FILES[first:]: shutil.copy(source(m), t)
        for m, a, b in parts:
            p = t / f'{m}.ml'; s = p.read_text()
            every = a.startswith('*'); a = a.lstrip('*') if every else a
            assert s.count(a) >= 1, f'{name}: the text to change is not there'
            p.write_text(s.replace(a, b) if every else s.replace(a, b, 1))
        for m in FILES[first:]:
            r = subprocess.run([str(own.parent / 'areas/voxc'), '-O3', '-c', m + '.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode: return name, r.returncode, m + ': ' + r.stdout + r.stderr
    return name, 0, ''


if __name__ == '__main__':
    name, code, out = one(('nothing changed', None))
    if code: sys.exit('the unchanged files do not compile:\n' + out[:600])
    print('accepted    nothing changed')
    bad = 0
    with ThreadPoolExecutor(2) as pool:
        for name, code, out in pool.map(one, [*CHANGES.items(), *SAME.items()]):
            ok = code != 0 and ('could not be proved' in out or 'expected to be total' in out); bad += not ok
            print('rejected   ' if ok else 'ACCEPTED   ' if not code else 'OTHER ERROR', name, '(' + out.split(':')[0] + ')' if ok else out[:500], flush=True)
    n = len(CHANGES) + len(SAME); print(f'{n - bad} of {n} rejected'); sys.exit(bad > 0)

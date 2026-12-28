#!/usr/bin/env python3
"""Plants one mistake at a time. Vox has to reject each in the proved files, and runner_test.py each in what is not proved.

    breaks.py [WORD ...]     only the mistakes whose name holds one of the words; needs build.sh to have run
"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
OUT = HERE.parent / 'build/class_areas_proof'
ORDER = (HERE / 'order.txt').read_text().split()
LAWS = {'area_words', 'entries', 'known_years', 'laws', 'says', 'refusal', 'format_laws', 'characters', 'header_words', 'told', 'run_laws'}

# In the code alone.
CODE = {
 'range without its top': [('area_pixel', 'if p.lo <= v && v <= p.hi', 'if p.lo <= v && v < p.hi')],
 'later ranges ignored': [('area_pixel', 'if in_more v more then Yes else No', 'No')],
 'fill ignored': [('area_pixel', 'then p.blank else v in', 'then v else v in')],
 'missing counted as no': [('area_pixel', 'if v = -1_000_000 then Open else if p.lo', 'if v = -1_000_000 then No else if p.lo')],
 'an open test wins over a no': [('area_pixel', '| Open -> all_of x r rest later c true', '| Open -> Open')],
 'an open test wins over a yes': [('area_pixel', '| Open -> any_of x r rest later c true', '| Open -> Open')],
 'all and any exchanged': [('area_pixel', 'if word = 1 then all_of x r l p c false else any_of', 'if word = 2 then all_of x r l p c false else any_of')],
 'weight 7 as 8': [('area_pixel', '7 * a', '8 * a')],
 'last pixel of a row left out': [('area_kernel', 'if n = cols then a', 'if n = cols - 1 then a')],
 'last row left out': [('area_kernel', 'if r = x.rows then a', 'if r = x.rows - 1 then a')],
 'area of the first row for all': [('area_kernel', 'f r (get x.ground r) ids', 'f r (get x.ground 0) ids')],
 'share of the land outside below too': [('area_kernel', '(match state with Yes -> plus | _ -> 0)', 'plus')],
 'an open below not told': [('area_kernel', '(match state with Open -> area | _ -> if unknown then area else 0)', '(if unknown then area else 0)')],
 'sums of the next watershed': [('area_sheet', 'else get a i in\n', 'else get a (i + 1) in\n')],
 'share cut off, not rounded': [('area_sheet', 'Shares.share_of Rounding.Nearest', 'Shares.share_of Rounding.Down')],
 'share of 0 for no land below': [('area_sheet', '|| not below || u = 0 then -1_000_000 else share', '|| not below || u = 0 then 0 else share')],
 'an id above the last accepted': [('area_check', '0 <= v && v <= sheds then', '0 <= v && v <= sheds + 1 then')],
 'class 32768 accepted': [('area_check', 'v <= 32_767) ||', 'v <= 32_768) ||')],
 'refuses everything': [('area_sheet', 'if Area_check.check x then', 'if false && Area_check.check x then')],
 'maps in the place of the ids': [('program', 'let ids = Vox_iarray.slice rows 0 h in', 'let ids = Vox_iarray.slice rows h (h + h) in')],
 'maps one row late': [('program', '(cut_from rows h k 0 h', '(cut_from rows h k 0 (h + 1)')],
 'share printed before the area below': [('program', 'get o.under (k - 1) :: get o.share (k - 1) :: rest', 'get o.share (k - 1) :: get o.under (k - 1) :: rest')],
 'header with a bad word read': [('program', 'let job = if s.wrong then Unread else read_job l', 'let job = read_job l')],
 'rows and columns exchanged in reading': [('format', '| Got (form, l) -> (match l with w :: h :: d ::', '| Got (form, l) -> (match l with w :: d :: h ::')],
 'a file of pixels that is too long taken': [('program', 'if header_ok j && Bigint.equal (Bigint.of_int bytes)', 'if header_ok j && Bigint.( >= ) (Bigint.of_int bytes)')],
 'words after a wrong one ignored': [('program', 'header_ok j && not seen.wrong && Bigint.equal', 'header_ok j && Bigint.equal')],
 'lines from the last to the first': [('program', 'Piece (print s k, Lines (s, k + 1))', 'Piece (print s (Iarray.length s.whole + 1 - k), Lines (s, k + 1))')],
 'last line left out': [('program', 'else if k = Iarray.length s.whole then Piece (print s k, Done) else End', 'else End')],
 'too few places for a million watersheds': [('program', 'of_sums = 4 * j.w; of_words = 0', 'of_sums = (if j.w > 1_000 then 4_000 else 4 * j.w); of_words = 0')],
}

# In the definition, with the code that follows it. Tables are definitions which the code uses as they are.
T = lambda old, new: [('tables', old, new)]
BOTH = {
 'range without its top, both': [('area_spec', 'a.lo <= v && v <= a.hi) || in_a_range', 'a.lo <= v && v < a.hi) || in_a_range'),
    ('area_pixel', 'if p.lo <= v && v <= p.hi', 'if p.lo <= v && v < p.hi'), ('area_pixel', '(a.lo <= v && v <= a.hi) || in_more', '(a.lo <= v && v < a.hi) || in_more')],
 'range without its bottom, both': [('area_spec', 'a.lo <= v && v <= a.hi) || in_a_range', 'a.lo < v && v <= a.hi) || in_a_range'),
    ('area_pixel', 'if p.lo <= v && v <= p.hi', 'if p.lo < v && v <= p.hi'), ('area_pixel', '(a.lo <= v && v <= a.hi) || in_more', '(a.lo < v && v <= a.hi) || in_more')],
 'missing counted as no, both': [('area_spec', 'if missing v then Open else if in_a_range', 'if missing v then No else if in_a_range'), ('area_pixel', 'if v = -1_000_000 then Open else if p.lo', 'if v = -1_000_000 then No else if p.lo')],
 'half rounded down, both': [('area_spec', 'of_int 2 * q * b <= of_int 2 * a + b && of_int 2 * a + b < of_int 2 * (q + of_int 1) * b', 'of_int 2 * q * b < of_int 2 * a + b && of_int 2 * a + b <= of_int 2 * (q + of_int 1) * b'),
    ('area_sheet', 'if s <= 4_000_000_000_000 then begin', 'if false then begin'), ('area_sheet', 'Bigint.div (Bigint.add (Bigint.mul 2Z a) b)', 'Bigint.div (Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z)')],
 'an open below not told, both': [('area_spec', '|| (match f.below with Some b -> same (status x b r c) Open | None -> false)', '|| false'),
    ('area_kernel', '(match state with Open -> area | _ -> if unknown then area else 0)', '(if unknown then area else 0)')],
 '1000 watersheds at most, both': [('area_spec', '1 <= x.sheds && x.sheds <= 1_000_000 ', '1 <= x.sheds && x.sheds <= 1_000 '), ('area_check', '1 <= x.sheds && x.sheds <= 1_000_000 ', '1 <= x.sheds && x.sheds <= 1_000 ')],
 'class 32768 accepted, both': [('area_spec', 'missing v || (-32_768 <= v && v <= 32_767)', 'missing v || (-32_768 <= v && v <= 32_768)'), ('area_check', 'v <= 32_767) ||', 'v <= 32_768) ||')],
 'at most 63 ranges': [('area_spec', 'ranges_ok 64 t.ranges', 'ranges_ok 63 t.ranges')],
 'weight up to 9': [('area_spec', 't.weight <= 10', 't.weight <= 9')],
 'a figure without terms accepted': [('area_spec', '(match f.terms with [] -> false | _ -> true) && terms_ok', 'terms_ok')],
 'a third word accepted': [('area_spec', '(s.word = 1 || s.word = 2)', '(s.word = 1 || s.word = 2 || s.word = 3)')],
 '31: a missing order left out': T('| Streams -> [0]', '| Streams -> [-1_000_000]'),
 '31: orders from 0': T('Streams -> [order 1;', 'Streams -> [order 0;'),
 '117: one year too few': T('Ever_cropped last -> [figure (ever (last - 2016)) None]', 'Ever_cropped last -> [figure (ever (last - 2017)) None]'),
 '117: class 12 is a crop': T('crops = [{ lo = 8; hi = 11 }]', 'crops = [{ lo = 8; hi = 12 }]'),
 '118: a year late': T('on (y - 2017) ranges', 'on (y - 2016) ranges'),
 '118: three crops count twice': T('{ weight = 3; what = year y [single 11] }', '{ weight = 2; what = year y [single 11] }'),
 '118: a share of the whole watershed': T('below = Some (ever n) }', 'below = of_all }'),
 '118: classes 10 and 9 exchanged': T('figure (year y [single 9]) None :: figure (year y [single 10]) None', 'figure (year y [single 10]) None :: figure (year y [single 9]) None'),
 '201: outside the jurisdiction': T('on 1 [{ lo = 1; hi', 'on 1 [{ lo = 0; hi'),
 '201: gain of all land': T('[on 2 [single 1]])) (Some eligible)', '[on 2 [single 1]])) of_all'),
 '208: only class 6 lost': T('lost = [single 6; single 7]', 'lost = [single 6]'),
 '208: loss outside the fringe': T('figure (all [on 0 lost; on 2 [single 1]; on 3 [single 1]]) (Some fringe)', 'figure (all [on 0 lost; on 2 [single 1]]) (Some fringe)'),
 '211: a missing cover left out': T('Trees_in_shrubs -> [0; 0; 0; 0]', 'Trees_in_shrubs -> [0; 0; 0; -1_000_000]'),
 '211: two ends exchanged': T('became [single 7]; became [single 1]', 'became [single 1]; became [single 7]'),
 '211: class 5 is not a crop': T('became [single 5; { lo = 8', 'became [{ lo = 8'),
 '214: gain without class 4': T('class_of [single 3; single 4]', 'class_of [single 3]'),
 '214: density in another order': T('| Density -> [class_of [single 0]; class_of [single 1]', '| Density -> [class_of [single 1]; class_of [single 0]'),
 '241: trees without class 13': T('class_of [single 6; single 12; single 13]', 'class_of [single 6; single 12]'),
 '337: no share': T('figure (all [on 0 ranges]) of_all', 'figure (all [on 0 ranges]) None'),
 '338: in every year': T('figure (any (each_year ranges 0 n)) None', 'figure (all (each_year ranges 0 n)) None'),
 '2037 accepted': T('last <= 2036', 'last <= 2037'),
 'entries 201 and 208 exchanged, both': [('format', '| Forest_gain -> 201', '| Forest_gain -> 208'), ('format', '| Forest_edge -> 208', '| Forest_edge -> 201'),
    ('format', 'number = 201 then Got (Entry Forest_gain', 'number = 208 then Got (Entry Forest_gain'), ('format', 'number = 208 then Got (Entry Forest_edge', 'number = 201 then Got (Entry Forest_edge')],
 'rows and columns exchanged, both': [('format', 'j.w :: j.h :: j.d ::', 'j.w :: j.d :: j.h ::'), ('format', '| Got (form, l) -> (match l with w :: h :: d ::', '| Got (form, l) -> (match l with w :: d :: h ::')],
 'share printed before the area below, both': [('program', 'item o.under (k - 1) :: item o.share (k - 1)', 'item o.share (k - 1) :: item o.under (k - 1)'),
    ('program', 'get o.under (k - 1) :: get o.share (k - 1) :: rest', 'get o.share (k - 1) :: get o.under (k - 1) :: rest')],
 'header: 1 is without below and 0 with, both': [('format', 'None -> 0 :: rest | Some b -> 1 :: put', 'None -> 1 :: rest | Some b -> 0 :: put'), ('format', 'if flag = 0 then Got (None, w) else if flag = 1 then', 'if flag = 1 then Got (None, w) else if flag = 0 then')],
 'header: 2 is all and 1 is any, both': [('format', '= s.word :: put_list put_test', '= (3 - s.word) :: put_list put_test'), ('format', 'Got (tests, w) -> Got ({ word; tests }, w))', 'Got (tests, w) -> Got ({ word = 3 - word; tests }, w))'),
    ('format_laws', 'put_selection_def { word; tests } rest', 'put_selection_def { word = 3 - word; tests } rest')],
 'entries 117 and 118 exchanged, both': [('format', '117 :: last :: rest', '118 :: last :: rest'), ('format', '-> 118 :: last :: put', '-> 117 :: last :: put'),
    ('format', 'number = 117 then', 'number = 1170 then'), ('format', 'number = 118 then', 'number = 117 then'), ('format', 'number = 1170 then', 'number = 118 then')],
 'entries 337 and 338 exchanged for one range, both': [('format', '337 :: put_list', '338 :: put_list'), ('format', '338 :: n :: put_list', '337 :: n :: put_list'),
    ('format', 'number = 337 then', 'number = 3370 then'), ('format', 'number = 338 then', 'number = 337 then'), ('format', 'number = 3370 then', 'number = 338 then')],
 'a range is high and then low, both': [('format', '= a.lo :: a.hi :: rest', '= a.hi :: a.lo :: rest'), ('format', 'with lo :: hi :: w ->', 'with hi :: lo :: w ->'), ('format_laws', 'with lo :: hi :: rest -> put_range_def', 'with hi :: lo :: rest -> put_range_def')],
 'parts 1 and 2 of 214 exchanged, both': [('format', '| Density -> 214 :: 1', '| Density -> 214 :: 2'), ('format', '| Height -> 214 :: 2', '| Height -> 214 :: 1'), ('format', 'if part = 1 then Got (Entry Density', 'if part = 2 then Got (Entry Density'), ('format', 'if part = 2 then Got (Entry Height', 'if part = 1 then Got (Entry Height')],
 'weights one too large, both': [('format', '= t.weight :: put_selection', '= (t.weight + 1) :: put_selection'), ('format', 'Got (what, w) -> Got ({ weight; what }, w)', 'Got (what, w) -> Got ({ weight = weight - 1; what }, w)'), ('format_laws', 'put_term_def { weight; what } rest', 'put_term_def { weight = weight - 1; what } rest')],
 'maps from 1, both': [('format', '= t.map :: put_list', '= (t.map + 1) :: put_list'), ('format', 'Got (ranges, w) -> Got ({ map; ranges }, w)', 'Got (ranges, w) -> Got ({ map = map - 1; ranges }, w)'), ('format_laws', 'put_test_def { map; ranges } rest', 'put_test_def { map = map - 1; ranges } rest')],
 '100,000 columns at most': [('program', '1 <= j.d && j.d <= 1_000_000 && 1 <= j.k', '1 <= j.d && j.d <= 100_000 && 1 <= j.k')],
 '100,000 watersheds at most in a header': [('program', '1 <= j.w && j.w <= 1_000_000', '1 <= j.w && j.w <= 100_000')],
 '19 maps at most in a header': [('program', 'j.k <= 20 && is_long', 'j.k <= 19 && is_long')],
 'pixels: words after a wrong one ignored, both': [('program', 'header_ok j && not (ends_wrong l) && amount_of l', 'header_ok j && amount_of l'), ('program', 'header_ok j && not seen.wrong && Bigint.equal', 'header_ok j && Bigint.equal'),
    ('program', '(not s.seen.wrong && Bigint.of_int s.sizes.of_words', '(s.seen.wrong = ends_wrong l && Bigint.of_int s.sizes.of_words'), ('program', 'then Digits.are_in words false 0 l', 'then Digits.are_in words (ends_wrong l) 0 l')],
 'header: words after a wrong one ignored, both': [('program', '(if wrong then j === Unread else j === read_job l))', 'j === read_job l)'), ('program', 'let job = if s.wrong then Unread else read_job l in', 'let job = read_job l in')],
 'a longer file of pixels taken, both': [('program', 'Bigint.of_int bytes = Bigint.mul 4Z', 'Bigint.( >= ) (Bigint.of_int bytes) (Bigint.mul 4Z'), ('program', '(Amount.numbers j)\n  then', '(Amount.numbers j))\n  then'), ('program', 'if header_ok j && Bigint.equal (Bigint.of_int bytes)', 'if header_ok j && Bigint.( >= ) (Bigint.of_int bytes)')],
 'a point is a blank, both': [('digits', 'c = 32 || c = 10 || c = 9 || c = 13  (*', 'c = 32 || c = 10 || c = 9 || c = 13 || c = 46 (*'), ('digits', '    if c = 32 || c = 10 || c = 9 || c = 13 then', '    if c = 32 || c = 10 || c = 9 || c = 13 || c = 46 then')],
 'a form feed is a blank, both': [('digits', 'c = 32 || c = 10 || c = 9 || c = 13  (*', 'c = 32 || c = 10 || c = 9 || c = 13 || c = 12 (*'), ('digits', '    if c = 32 || c = 10 || c = 9 || c = 13 then', '    if c = 32 || c = 10 || c = 9 || c = 13 || c = 12 then')],
 'a return is no blank, both': [('digits', 'c = 32 || c = 10 || c = 9 || c = 13  (*', 'c = 32 || c = 10 || c = 9 (*'), ('digits', '    if c = 32 || c = 10 || c = 9 || c = 13 then', '    if c = 32 || c = 10 || c = 9 then')],
 'a colon is a digit, both': [('digits', '48 <= c && c <= 57  ', '48 <= c && c <= 58  '), ('digits', 'else if 48 <= c && c <= 57 then', 'else if 48 <= c && c <= 58 then'), ('digits', '&& 4 < d)', '&& 4 < d || small = -461_168_601_842_738_790 && 4 < d)')],
 'a tilde is a minus, both': [('digits', 'let[@def] is_minus (c : int) = c = 45', 'let[@def] is_minus (c : int) = c = 45 || c = 126'), ('digits', 'else if c = 45 then', 'else if c = 45 || c = 126 then')],
 'a minus at the end ignored, both': [('digits', 'Between -> End | Minus -> Wrong |', 'Between -> End | Minus -> End |'), ('digits', '     | Sign -> { back; count; wrong = true }\n     | Figures (negative, small) ->\n       let v', '     | Sign -> { back; count; wrong = false }\n     | Figures (negative, small) ->\n       let v')],
 'no line end, both': [('program', 'match l with [] -> [10] | v :: later -> Digits.written (Bigint.of_int v) (match later with [] -> [10] |', 'match l with [] -> [32] | v :: later -> Digits.written (Bigint.of_int v) (match later with [] -> [32] |'),
    ('program', '[] -> [10] | v :: later -> (match later with [] -> Digits.write (Bigint.of_int v) [10] |', '[] -> [32] | v :: later -> (match later with [] -> Digits.write (Bigint.of_int v) [32] |')],
 'a comma between numbers, both': [('program', '| _ -> 32 :: spelled later)', '| _ -> 44 :: spelled later)'), ('program', '(32 :: rest))', '(44 :: rest))')],
 'lines from the second watershed on': [('program', 'Some s -> Lines (s, 1)', 'Some s -> Lines (s, 2)')],
 'another word for refused, both': [('program', 'Refused -> [114; 101', 'Refused -> [82; 101'), ('program', 'Piece ([114; 101', 'Piece ([82; 101'), ('program', 'Refused -> app_def [114; 101', 'Refused -> app_def [82; 101')],
}

# In what is not proved: the runner, and the step that asks for arrays.
RUNNER = {
 'stops for more than 1,000 watersheds': [('program', '  let empty : int iarray = [: :] in\n', '  let empty : int iarray = [: :] in\n  if z.of_sums > 4_000 then raise Out_of_memory else\n')],
 'stops for more than 300,000 numbers': [('program', '  let empty : int iarray = [: :] in\n', '  let empty : int iarray = [: :] in\n  if z.of_words > 300_000 then raise Out_of_memory else\n')],
 'run stops for more than 1,000 watersheds': [('program', '  let z = rows_sizes j in run_in j rows z (space z)', '  if j.w > 1_000 then raise Out_of_memory else let z = rows_sizes j in run_in j rows z (space z)')],
 'stops for more than 100,000 rows': [('program', '  let empty : int iarray = [: :] in\n', '  let empty : int iarray = [: :] in\n  if z.of_ground > 100_000 then raise Out_of_memory else\n')],
 'highest byte first': [('run', 'get_int32_le', 'get_int32_be')],
 'numbers without a sign': [('run', 'Int32.to_int (Bytes.get_int32_le row (4 * c))', 'Int32.to_int (Bytes.get_int32_le row (4 * c)) land 0xffffffff')],
 'two bytes for a number': [('run', 'Int32.to_int (Bytes.get_int32_le row (4 * c))', 'Bytes.get_int16_le row (4 * c)')],
 'length of a file not looked at': [('run', '(Int64.to_int (In_channel.length ch))', '(4 * (j.k + 1) * j.h * j.d)')],
 'first number for the whole row': [('run', 'row (4 * c)))', 'row 0))')],
 'last piece not written': [('run', 'Piece (t, later) -> List', 'Piece (_, Done) -> () | Piece (t, later) -> List')],
 'last character of a text left out': [('run', 'List.init (String.length s)', 'List.init (max 0 (String.length s - 1))')],
}

def attempt(job):
    kind, name, edits = job
    with tempfile.TemporaryDirectory(dir=OUT) as t:
        t = pathlib.Path(t)
        for f in OUT.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o'): shutil.copy(f, t)
        for m in ORDER + ['run']: shutil.copy(HERE / f'{m}.ml', t)
        for m, old, new in edits:
            s = (t / f'{m}.ml').read_text()
            if old not in s: return kind, name, 'NOT PLANTED: the text is not there', False
            (t / f'{m}.ml').write_text(s.replace(old, new, 1))
        first = min([ORDER.index(e[0]) for e in edits if e[0] != 'run'], default=len(ORDER) if edits else 0)
        for m in ORDER[first:]:
            r = subprocess.run([str(HERE.parent / 'areas/voxc'), '-c', f'{m}.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode:
                text = r.stdout + r.stderr
                if 'could not be proved' not in text: return kind, name, f'NO PROOF ERROR in {m}: ' + text[-300:], False
                return kind, name, f'rejected in {m}', kind == 'code' or m in LAWS
        if kind != 'runner': return kind, name, 'ACCEPTED', kind == 'none'
        before = 'vox_sequence vox_int_sequence vox_iarray borrow_iarray values rounding shares fill'.split()
        r = subprocess.run([str(HERE.parent / 'areas/voxc'), *(f'{m}.cmx' for m in before + ORDER), 'run.ml', '-o', 'run'], cwd=t, capture_output=True, text=True)
        if r.returncode: return kind, name, 'NOT LINKED: ' + (r.stdout + r.stderr)[-300:], False
        r = subprocess.run([sys.executable, str(HERE / 'runner_test.py'), str(t / 'run')], capture_output=True, text=True)
        return kind, name, 'caught by runner_test.py' if r.returncode and 'WRONG' in r.stdout else 'NOT CAUGHT ' + r.stdout[-200:] + r.stderr[-200:], 'WRONG' in r.stdout

if __name__ == '__main__':
    words = sys.argv[1:]
    jobs = [('none', 'nothing changed', [])] + [('code', n, e) for n, e in CODE.items()] + [('both', n, e) for n, e in BOTH.items()] + [('runner', n, e) for n, e in RUNNER.items()]
    jobs = [j for j in jobs if not words or any(w in j[1] for w in words)]
    with ThreadPoolExecutor(2) as pool: results = list(pool.map(attempt, jobs))
    for kind, name, what, good in results: print(f"{'ok ' if good else 'BAD'} {kind:6} {name}: {what}")
    for k in 'code', 'both', 'runner': print(k, sum(g for q, *_, g in results if q == k), 'of', sum(q == k for q, *_ in results))
    print(f"{sum(g for *_, g in results)} of {len(results)} as they should be")
    sys.exit(not all(g for *_, g in results))

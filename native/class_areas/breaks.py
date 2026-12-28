#!/usr/bin/env python3
"""Plants one mistake at a time in the proved files. Vox has to reject each.

    breaks.py [WORD ...]     only the mistakes whose name holds one of the words; needs build.sh to have run
"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = pathlib.Path(__file__).resolve().parent
OUT = HERE.parent / 'build/class_areas_proof'
ORDER = (HERE / 'order.txt').read_text().split()
LAWS = {'area_words', 'entries', 'known_years', 'laws', 'says', 'refusal', 'format_laws', 'told'}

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
}

def attempt(job):
    kind, name, edits = job
    with tempfile.TemporaryDirectory(dir=OUT) as t:
        t = pathlib.Path(t)
        for f in OUT.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o'): shutil.copy(f, t)
        for m in ORDER: shutil.copy(HERE / f'{m}.ml', t)
        for m, old, new in edits:
            s = (t / f'{m}.ml').read_text()
            if old not in s: return kind, name, 'NOT PLANTED: the text is not there', False
            (t / f'{m}.ml').write_text(s.replace(old, new, 1))
        for m in ORDER[min([ORDER.index(e[0]) for e in edits], default=0):]:
            r = subprocess.run([str(HERE.parent / 'areas/voxc'), '-c', f'{m}.ml'], cwd=t, capture_output=True, text=True)
            if r.returncode:
                text = r.stdout + r.stderr
                if 'could not be proved' not in text: return kind, name, f'NO PROOF ERROR in {m}: ' + text[-300:], False
                return kind, name, f'rejected in {m}', kind == 'code' or m in LAWS
        return kind, name, 'ACCEPTED', kind == 'none'

if __name__ == '__main__':
    words = sys.argv[1:]
    jobs = [('none', 'nothing changed', [])] + [('code', n, e) for n, e in CODE.items()] + [('both', n, e) for n, e in BOTH.items()]
    jobs = [j for j in jobs if not words or any(w in j[1] for w in words)]
    with ThreadPoolExecutor(2) as pool: results = list(pool.map(attempt, jobs))
    for kind, name, what, good in results: print(f"{'ok ' if good else 'BAD'} {kind:5} {name}: {what}")
    print(f"{sum(g for *_, g in results)} of {len(results)} as they should be")
    sys.exit(not all(g for *_, g in results))

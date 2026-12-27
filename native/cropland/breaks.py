"""Mistakes on purpose, one at a time, on a copy of the files: python3 breaks.py [code|both|run] [name...]. Needs build.sh first.
`code`: in the proved code alone. Vox has to reject each.
`both`: in the definition, and in the code and its laws where they say the same. The proofs, the known answers or test.py find it.
`run`: in the program that reads the files, which is not proved. The known answers or test.py have to find it."""
import pathlib, re, shutil, subprocess, sys, tempfile; from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; out = native / 'build/cropland'
python = native.parent / '.tools/venv/bin/python'
names = [m + '.ml' for m in (here / 'order.txt').read_text().split()]; base = ['areas', 'values', 'rounding', 'indices_spec',
    'cells_spec']
S, L, K, M, R = *names, 'run.ml'
CODE = {
 'refuses everything': [(K, '| None ->\n    ghost_ (good_def i; satisfies_def i Place',
     '| None when true -> let a = Refused Years in ghost_ (right_def i a); a\n'
       '  | None ->\n    ghost_ (good_def i; satisfies_def i Place')],
 'a wrong reason': [(K, 'then Some Frames', 'then Some Bytes')],
 'frames not compared': [(K, 'else if not (satisfies i Frames) then Some Frames', '')],
 'bytes not counted': [(K, 'else if not (satisfies i Bytes) then Some Bytes', '')],
 'years not looked at': [(K, 'if not (satisfies i Years) then Some Years else if', 'if')],
 'poles not looked at': [(K, 'else if not (satisfies i Poles) then Some Poles', '')],
 'plantation left out': [(K, 'if v = 13 then 6 else if', 'if')],
 'shrubs left out': [(K, 'v && v <= 12 then v', 'v && v <= 11 then v')],
 'the first pixel of a line left out': [(K, 'go x.from 0 0 0 0',
     'if x.from < upto then go (x.from + 1) 0 0 0 0 else go x.from 0 0 0 0')],
 'the last pixel of a line left out': [(K, 'if n = upto then #{ a; b; c; d }',
     'if n = upto || n = upto - 1 then #{ a; b; c; d }')],
 'the byte beside it': [(K, 'raster r first n)', 'raster r (first + 1) n)')],
 'a line of the row above': [(K, 'let first = x.first in', 'let first = x.first - u.raster.across in')],
 'two classes exchanged': [(K, '{ n1; n2; n3; n4; n5;', '{ n1; n2; n3; n4; n5 = n9;')],
 'a row counted as another': [(K, '(a + a1) (b + b1)', '(a + b1) (b + a1)')],
 'the last row left out': [(K, '| x :: rest ->\n    ghost_ (same_line',
     '| [_] -> #{ a; b; c; d }\n  | x :: rest ->\n    ghost_ (same_line')],
 'the western side for both': [(K, 'column_cut t r b scale east', 'column_cut t r b scale west')],
 'the northern side for both': [(K, 'row_cut t south', 'row_cut t north')],
 'a cut one further': [(K, 'if k <= w then k else w', 'if k < w then k + 1 else w')],
 'the cut rounded down': [(L, '(n + 2Z * p - 1Z) / (2Z * p)', 'n / (2Z * p)')],
 'the first year for all': [(K, '| u :: rest -> ghost_ (same_band g t u p top bottom); tally_of g t u',
     '| u :: rest -> ghost_ (same_band g t u p top bottom); tally_of g t t')],
 'the last year left out': [(K, '| [] -> []\n  | u :: rest', '| [] | [_] -> []\n  | u :: rest')],
 'the pixel beside it': [(K, 'let q : near = i.images.col + c in', 'let q : near = i.images.col + c + 1 in')],
 'the row below': [(K, 'let p : near = i.images.row + r in', 'let p : near = i.images.row + r + 1 in')],
 'the last column left out': [(K, 'if c = i.images.across then below', 'if c >= i.images.across - 1 then below')],
 'eight years for all': [(K, 'let seen = years l in', 'let seen = 8 in')],
 'cropland only with data in all years': [(K, 'if is_cropland l then 1', 'if is_cropland l && years l = 8 then 1')],
 'flags and years exchanged': [(K, 'cropland = array_of b.flags; seen = array_of b.counts',
     'cropland = array_of b.counts; seen = array_of b.flags')],
 'an array of library code not compared': [(K, 'if check a l 0 then a', 'if true then a')],
}
two = lambda a, b, *fs: [(f, a, b) for f in fs]
BOTH = {
 'plantation left out': two('if v = 13 then 6 else if', 'if', S, K), 'plantation is no data': two('v = 13 then 6',
     'v = 13 then 0', S, K),
 'shrubs left out': two('v && v <= 12 then v', 'v && v <= 11 then v', S, K), 'no data is a class': two('then v else 0',
     'then v else 1', S, K),
 'the later crop is in the rains': [(S, 'k = 8 || k = 10', 'k = 8 || k = 9 || k = 10'),
     (S, 't.n8 + t.n10', 't.n8 + t.n9 + t.n10')],
 'the later crop is in the rains, for the sum only': two('t.n8 + t.n10 + t.n11', 't.n8 + t.n9 + t.n10 + t.n11', S),
 'two crops do not count': two('t.n8 + t.n10 + t.n11', 't.n8 + t.n11', S),
 'level is not enough': two('a.over * b.under <= b.over * a.under', 'a.over * b.under < b.over * a.under', S),
 'nothing sown is enough': two('0Z < a.over', '0Z <= a.over', S), 'shrubs not compared': two('none_larger l k 12',
     'none_larger l k 11', S),
 'water for each class': two('if k = 1 then t.n1 else if k = 2 then t.n2 else t.n3', 't.n1',
     S), 'the later crop never larger': two('else t.n9)', 'else t.n8)', S),
 'half of the land': two('Fraction.positive k && none_larger l k 12', 'Bigint.( <= ) k.under (Bigint.( * ) 2Z k.over)', S),
 'all years in one pot': two('{ over = a.over * b.under + b.over * a.under; under = a.under * b.under }',
     '{ over = a.over + b.over; under = a.under + b.under }', S),
 'shrubs are not in the whole': two('+ t.n11 + t.n12', '+ t.n11', S),
 'a year without data has shares': two('match l with [] -> Fraction.zero () | t :: rest -> if 0 < valid t',
     'match l with [] -> Fraction.zero () | t :: rest -> if 0 <= valid t', S),
 'each map is a year with data': two('(if 0 < valid t then 1 else 0) + years rest',
     '(if 0 <= valid t then 1 else 0) + years rest', S),
 'the last year decides': two('0 < valid t then Fraction.plus (share t w) (shares rest w)', '0 < valid t then share t w', S),
 'the corner for the centre': two('{ m = x.m; e = x.e - 1 }', '{ m = x.m; e = x.e }', S),
 'west and north exchanged': [(S, 'x = units f.left', 'x = units f.top'), (S, 'y = units f.top', 'y = units f.left'),
     (L, 'units f.left * stretch', 'units f.top * stretch'),
   (L, 'regroup (units f.left)', 'regroup (units f.top)'), (L, 'units f.top * Sphere', 'units f.left * Sphere'), (L,
       'regroup (units f.top) (Bigint.of_int r)', 'regroup (units f.left) (Bigint.of_int r)'), 
       (K, '(units t.frame.left) (stretch', '(units t.frame.top) (stretch'),
       (K, '(units t.frame.left) s)', '(units t.frame.top) s)')],
 'image pixels of half the width': two('g.west + 2Z * of_int q * h', 'g.west + of_int q * h',
     S), 'image pixels of half the height': two('g.north - 2Z * of_int p * h', 'g.north - of_int p * h', S),
 'images a row further north': [(S, 'figure i w (i.images.row + r)', 'figure i w (i.images.row + r - 1)'),
     (K, '= i.images.row + r}', '= i.images.row + r - 1}'), (K, 'let p : near = i.images.row + r in',
     'let p : near = i.images.row + r - 1 in')],
 'a side belongs to the west': [(S, 'Bigint.( <= ) (Centre.west g q) s.x && Bigint.( < ) s.x',
     'Bigint.( < ) (Centre.west g q) s.x && Bigint.( <= ) s.x')],
 'a side belongs to the north': [(S, 'Bigint.( < ) (Centre.north g (p + 1)) s.y && Bigint.( <= ) s.y',
     'Bigint.( <= ) (Centre.north g (p + 1)) s.y && Bigint.( < ) s.y')],
 'maps from 2018': two('one_a_year l 2017', 'one_a_year l 2018', S), 'a year of 2025 as well': two('2025', '2026',
     S), 'years in any order': two('t.year = year && one_a_year', 'one_a_year', S),
 'any height of pixels': two(' && same f.high g.high', '', S), 'any number of columns': two('t.raster.across = across && ', '',
     S),
 'any number of bytes': two('Outline_map.whole t.raster && ', '',
     S), 'any latitude': two('-> between_poles t.frame t.raster.down', '-> true', S),
 'any number': two('-99 <= x.e && ', '', S), 'images of any size': two('Cells_spec.good_part i.images\n', 'true\n',
     S), 'nothing said of what is accepted': two('-> good i && Cells_spec.holds', '-> Cells_spec.holds', S),
 'a refusal without a reason': two('Refused c -> satisfies i c = false', 'Refused c -> true',
     S), 'nothing said of the years': two(' && Cells_spec.holds f.seen (rows i Seen 0) 0', '', S),
}
RUN = {
 'west and north exchanged': [(R, 'let left = binary () in let top = binary () in',
     'let top = binary () in let left = binary () in')],
 'width and height exchanged': [(R, 'let wide = binary () in let high = binary () in',
     'let high = binary () in let wide = binary () in')],
 'rows and columns exchanged': [(R, 'let row = int () in let col = int () in', 'let col = int () in let row = int () in')],
 'years not read': [(R, '{ year; frame', '{ year = min year 2017; frame')], 'years printed for cropland': [(R,
     '(all f.cropland) (all f.seen)', '(all f.seen) (all f.seen)')],
}
def change(path, a, b):
    """Puts [b] for [a] once, wherever the lines of the file are broken."""
    s = path.read_text(); n = re.sub(r'\s+'.join(map(re.escape, a.split())), lambda _: b.strip(), s, count=0 if a ==
        '2025' else 1)
    assert n != s, f'{path.name}: {a} is not there'; path.write_text(n)
def vox(where, *a): return subprocess.run([str(native / 'areas/voxc'), '-O3', *a], cwd=where, capture_output=True, text=True)
def build(changes):
    """What finds the changes, or None. What comes before the first changed file is taken as it is compiled."""
    with tempfile.TemporaryDirectory(dir=out) as t:
        t = pathlib.Path(t); first = min([names.index(f) for f, _, _ in changes if f in names], default=len(names))
        for m in [*base, *(n[:-3] for n in names[:first])]:
            for e in ('.cmi', '.cmx', '.o'): (t / (m + e)).symlink_to(out / (m + e))
        for f in [*names, 'run.ml', 'edges.ml']: shutil.copy(here / f, t)
        for f, a, b in changes: change(t / f, a, b)
        for f in names[first:]:
            r = vox(t, '-c', f); text = r.stdout + r.stderr
            if r.returncode:
                return ('proof' if 'could not be proved' in text or 'solver timed out' in
                    text else 'not total' if 'expected to be total' in text else 'ERROR'), f, text
        for f in ('edges', 'run'):
            r = vox(t, *(m + '.cmx' for m in base), *(n[:-3] + '.cmx' for n in names), f + '.ml', '-o', f)
            if r.returncode: return 'ERROR', f, r.stdout + r.stderr
        found = []; r = subprocess.run([str(t / 'edges')], capture_output=True, text=True)
        if r.returncode: found.append(f"known answers ({r.stdout.count('wrong:')})" if 'wrong:' in
            r.stdout else 'known answers (stopped)')
        r = subprocess.run([str(python), str(here / 'test.py'), '240', '1', str(t / 'run')], capture_output=True, text=True)
        if r.returncode:
            found.append('second program' if 'differ: [(' in r.stdout else 'second program (stopped)' if 'CalledProcessError' in
                r.stderr else 'ERROR in test.py ' + r.stdout[-300:] + r.stderr[-300:])
        return ('test', ' and '.join(found), '') if found else None
def main():
    only = sys.argv[2:]; kinds = sys.argv[1:2] or ['code', 'both', 'run']; bad = 0; r = build([])
    if r: sys.exit(f'the unchanged files fail: {r}')
    with ThreadPoolExecutor(2) as pool:
        for kind in kinds:
            table = {k: v for k, v in {'code': CODE, 'both': BOTH, 'run': RUN}[kind].items() if not only or k in only}; count = {}
            for name, r in zip(table, pool.map(build, table.values())):
                good = r is not None and 'ERROR' not in r[0] + r[1] and (kind != 'code' or r[0] != 'test'); bad += not good
                count[r and r[0]] = count.get(r and r[0], 0) + 1
                print(f'{kind}: {name}:', 'NOT FOUND' if r is None else f'{r[0]}, {r[1]}' + ('' if good else r[2][:600]),
                    flush=True)
            print(f'{kind}: {len(table)} changes, found by', count)
    print('not found or in error:', bad); sys.exit(bad > 0)
main()

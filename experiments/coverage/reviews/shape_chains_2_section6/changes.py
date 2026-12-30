"""changes.py [PART]: my changes to section 6, compiled in Vox with the tools of breaks.py. SECOND: in the second statement alone. ALIKE: in the definition, the second statement, the code, the laws and words.ml."""
import os, sys, pathlib, shutil, re
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here.parent / 'shape_chains_2')); part = sys.argv[1] if len(sys.argv) > 1 else ''; sys.argv = sys.argv[:1]
import breaks as B
rd, rp, rl, rc, ws, pt, ss, sc = map(B.of, ('rivers_spec', 'rivers_plain', 'rivers_laws', 'rivers_code', 'in_texts__Words_spec', 'in_texts__Plain_texts', 'in_streams__Stream_spec', 'share_code'))
SECOND = {
 'only the first line has to have a river': rp('| x :: r -> all_have_rivers q c a r && has_river', '| x :: r -> has_river'),
 'the last polygon is not looked at': rp('  | x :: r -> (match a with Some v :: a -> (let f', '  | _ :: [] -> true\n  | x :: r -> (match a with Some v :: a -> (let f'),
 'a length one mm less is right too': rp('is_nearest f.up (f.down * 1_000Z) v)', '(is_nearest f.up (f.down * 1_000Z) v || is_nearest f.up (f.down * 1_000Z) (v + 1Z)))'),
 'a half of a square cm may go either way': rp('is_nearest f.Area_spec.n f.Area_spec.d v)', '(2Z * (v * f.Area_spec.d - f.Area_spec.n) <= f.Area_spec.d && 2Z * (f.Area_spec.n - v * f.Area_spec.d) <= f.Area_spec.d))'),
 'a river of length 0 may have any first line': rp('i = first_named x.name 1Z q.lines && ', '(v = 0Z || i = first_named x.name 1Z q.lines) && '),
 'the order is asked of the first two rivers only': rp('rivers_told q kx ky (c - 1Z) (Some x) a)', 'rivers_told q kx ky (c - 1Z) (match before with None -> Some x | Some _ -> None) a)'),
 'the river without a name may be missing': rp('all_have_rivers q c a r && has_river q c a x.name', 'all_have_rivers q c a r && (has_river q c a x.name || compared x.name In_texts.Cell_spec.Blank = 0Z)'),
 'the lengths of the river without a name are free': rp('(let f = named_length q.rim', '(compared x.name In_texts.Cell_spec.Blank = 0Z || let f = named_length q.rim'),
 'the number of rivers may be below 0': rp('    0Z <= c\n    && (let o', '    (let o'),
 'the number of polygons has no limit': rp(' || 1_000_000Z < lakes_in q.lakes', ''),
}
def alike(*l, words=()): return [x for y in l for x in y], words
LAKE = 'Some (Areas_spec.nearest (Area_spec.shared Area_spec.Steps (Areas_spec.units ()) x.shore o))'; TOLD = 'is_nearest f.Area_spec.n f.Area_spec.d v)'; WTOLD = 'Plain.is_nearest f.Area_spec.n f.Area_spec.d v)'; AT = '(* {1 Corners as native/recharge has them} *)'; CODE = 'let v = Areas_spec.nearest (quick_shared Area_spec.Steps (Areas_spec.units ()) x.shore o) in'
def area(cond, value):
    return alike(rd(AT, f'let[@def] area_out (f : Area_spec.fraction) : t = let d : t = f.Area_spec.d in if {cond} then {value} else Areas_spec.nearest f\n\n' + AT), rd(LAKE, LAKE.replace('Areas_spec.nearest', 'area_out')), rc(CODE, CODE.replace('Areas_spec.nearest', 'area_out')),
      rp(TOLD, f'let d : t = f.Area_spec.d in if {cond} then v = {value} else {TOLD}'), rl('Areas_spec.nearest_def f;', 'Areas_spec.nearest_def f; area_out_def f;'), words=[(WTOLD, f'let d : t = f.Area_spec.d in if {cond} then v = {value} else {WTOLD}')])
def shore(name, text):
    return alike(rd(AT, text + '\n' + AT), rd(LAKE, LAKE.replace('x.shore', f'({name} x.shore)')), rc(CODE, CODE.replace('x.shore', f'({name} x.shore)')), rp('(Areas_plain.hundredth ()) x.shore o', f'(Areas_plain.hundredth ()) ({name} x.shore) o'),
      B.every('rivers_laws', ('u x.shore o', f'u ({name} x.shore) o')), words=[('(Areas_plain.hundredth ()) x.Rivers_spec.shore o', f'(Areas_plain.hundredth ()) (Rivers_spec.{name} x.Rivers_spec.shore) o')])
def ways(name, text):
    return alike(rd(AT, text + '\n' + AT), rd('paths_sum g e (way_paths x.ways) rest', f'paths_sum g e (way_paths ({name} x.ways)) rest'), rc('along_all g e (way_paths x.ways)', f'along_all g e (way_paths ({name} x.ways))'), rp('(ways_length o kx ky x.ways)', f'(ways_length o kx ky ({name} x.ways))'),
      rl('let e = ways_length o kx ky x.ways in', f'let e = ways_length o kx ky ({name} x.ways) in'), rl('ways_same o kx ky x.ways', f'ways_same o kx ky ({name} x.ways)'), words=[('(Rivers_plain.ways_length o kx ky x.Rivers_spec.ways)', f'(Rivers_plain.ways_length o kx ky (Rivers_spec.{name} x.Rivers_spec.ways))')])
AMOUNT = 'let[@def] amount_of (g : ground) (r : edge list list) (p : point) (q : point) : fraction = scaled (length_of g.kx g.ky p q) (share r p q)'
def edge(cond, value):
    """[cond] is a word of stream_spec.ml on r, p, q; then an edge counts [value], a whole number or 0."""
    v = lambda l: l if value == 'all' else '0Z'; first = lambda pre, l: f'if {pre}chosen r p q then {{ {pre.replace("In_streams.Stream_spec.", "")}up = {l}; down = 1Z }} else '
    return alike(ss(AMOUNT, f'let[@def] chosen (r : edge list list) (p : point) (q : point) : bool = {cond}\n' + AMOUNT.replace('= scaled', f'= if chosen r p q then whole ({v("length_of g.kx g.ky p q")}) else scaled')),
      rp('  { up = In_streams.Stream_spec.length_of', f'  if In_streams.Stream_spec.chosen (In_streams.Region_spec.edges_of (land_region o)) (point_of a) (point_of b) then {{ up = {v("In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b)")}; down = 1Z }} else\n  {{ up = In_streams.Stream_spec.length_of'),
      rl('In_streams.Stream_spec.amount_of_def g (sides o) p q;', f'In_streams.Stream_spec.amount_of_def g (sides o) p q; In_streams.Fraction_spec.whole_def ({v("In_streams.Stream_spec.length_of kx ky p q")});'),
      sc('  | next :: more ->\n    let f = share_of', f'  | next :: more ->\n    if chosen r from next then begin\n      let w = whole ({v("length_of g.kx g.ky from next")}) in ghost_ (amount_of_def g r from next; plus_is (amount_of g r from next) (path_sum g r next more onto)); let b = put_on a w in along g r next more b onto end else\n    let f = share_of'),
      words=[('  { Rivers_plain.up = In_streams__Stream_spec.length_of', f'  if In_streams__Stream_spec.chosen (In_streams__Region_spec.edges_of (Rivers_spec.land_region o)) (Rivers_plain.point_of a) (Rivers_plain.point_of b) then {{ Rivers_plain.up = {v("In_streams__Stream_spec.length_of kx ky (Rivers_plain.point_of a) (Rivers_plain.point_of b)")}; Rivers_plain.down = 1Z }} else\n  {{ Rivers_plain.up = In_streams__Stream_spec.length_of')])
NEW = '''let[@def] chosen (r : In_streams.Region_spec.edge list list) (p : In_streams.Region_spec.point) (q : In_streams.Region_spec.point) : bool = %s
let[@def] amount_of (g : In_streams.Stream_spec.ground) (r : In_streams.Region_spec.edge list list) (p : In_streams.Region_spec.point) (q : In_streams.Region_spec.point) : In_streams.Fraction_spec.fraction =
  if chosen r p q then In_streams.Fraction_spec.whole (%s) else In_streams.Fraction_spec.scaled (In_streams.Stream_spec.length_of g.In_streams.Stream_spec.kx g.In_streams.Stream_spec.ky p q) (In_streams.Stream_spec.share r p q)
let[@def] rec path_sum (g : In_streams.Stream_spec.ground) (r : In_streams.Region_spec.edge list list) (from : In_streams.Region_spec.point) (p : In_streams.Region_spec.path) (onto : In_streams.Fraction_spec.fraction) : In_streams.Fraction_spec.fraction =
  match p with [] -> onto | next :: rest -> In_streams.Fraction_spec.plus (amount_of g r from next) (path_sum g r next rest onto)
let[@def] rec paths_sum (g : In_streams.Stream_spec.ground) (r : In_streams.Region_spec.edge list list) (l : In_streams.Region_spec.path list) (onto : In_streams.Fraction_spec.fraction) : In_streams.Fraction_spec.fraction =
  match l with [] -> onto | [] :: rest -> paths_sum g r rest onto | (first :: p) :: rest -> path_sum g r first p (paths_sum g r rest onto)

'''
def edge(cond, value):
    """In the files of this folder alone: [cond] on r, p, q; then an edge counts [value], its length or 0."""
    v = lambda l: l if value == 'all' else '0Z'; q = lambda t: t.replace('In_streams.', 'In_streams__').replace('chosen', 'Rivers_spec.chosen'); ends = 'chosen (In_streams.Region_spec.edges_of (land_region o)) (point_of a) (point_of b)'; long = v('In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b)'); full = lambda t: t.replace('land_region', 'Rivers_spec.land_region').replace('point_of', 'Rivers_plain.point_of').replace('In_streams.', 'In_streams__').replace('chosen', 'Rivers_spec.chosen')
    return alike(rd(AT, NEW % (cond, v('In_streams.Stream_spec.length_of g.In_streams.Stream_spec.kx g.In_streams.Stream_spec.ky p q')) + AT), rd('In_streams.Stream_spec.paths_sum g e', 'paths_sum g e'), sc('open Real_laws\n', 'open Real_laws\nopen Rivers_spec\n'),
      B.every('rivers_laws', *((f'In_streams.Stream_spec.{x}', x) for x in ('amount_of', 'path_sum', 'paths_sum'))), rl('  amount_of_def g (sides o) p q;' if False else 'In_streams.Fraction_spec.scaled_def (In_streams', f'In_streams.Fraction_spec.whole_def ({v("In_streams.Stream_spec.length_of kx ky p q")}); In_streams.Fraction_spec.scaled_def (In_streams'),
      rp('  { up = In_streams.Stream_spec.length_of', f'  if {ends} then {{ up = {long}; down = 1Z }} else\n  {{ up = In_streams.Stream_spec.length_of'),
      sc('  | next :: more ->\n    let f = share_of', f'  | next :: more ->\n    if chosen r from next then begin\n      let w = whole ({v("length_of g.kx g.ky from next")}) in ghost_ (amount_of_def g r from next; plus_is (amount_of g r from next) (path_sum g r next more onto)); let b = put_on a w in along g r next more b onto end else\n    let f = share_of'),
      words=[('  { Rivers_plain.up = In_streams__Stream_spec.length_of', f'  if {full(ends)} then {{ Rivers_plain.up = {full(long)}; Rivers_plain.down = 1Z }} else\n  {{ Rivers_plain.up = In_streams__Stream_spec.length_of')])
SP = 'In_streams.Stream_spec.'; RG = 'In_streams.Region_spec.'; FR = 'In_streams.Fraction_spec.'
ALIKE = {
 'an area below 10 square metres is 0': area('f.Area_spec.n < 100_000Z * d', '0Z'),
 'an area is 1,000 square km at most': area('10_000_000_000_000Z * d < f.Area_spec.n', '10_000_000_000_000Z'),
 'a ring of a polygon has 64 corners at most': shore('cut_shore', 'let[@def] rec first_corners (n : t) (r : ring) : ring = match r with [] -> [] | c :: s -> if n <= 0Z then [] else c :: first_corners (n - 1Z) s\nlet[@def] rec cut_part (p : ring list) : ring list = match p with [] -> [] | r :: s -> first_corners 64Z r :: cut_part s\nlet[@def] rec cut_shore (o : outline) : outline = match o with [] -> [] | p :: s -> cut_part p :: cut_shore s\n'),
 'a line has 1,000 parts at most': ways('kept', 'let[@def] rec first_parts (n : t) (p : ring list) : ring list = match p with [] -> [] | r :: s -> if n <= 0Z then [] else r :: first_parts (n - 1Z) s\nlet[@def] kept (p : ring list) : ring list = first_parts 1_000Z p\n'),
 'a part that is a closed ring is skipped': ways('kept', 'let[@def] rec last_corner (c : Area_spec.corner) (r : ring) : Area_spec.corner = match r with [] -> c | d :: s -> last_corner d s\nlet[@def] closed_ring (r : ring) : bool = match r with a :: _ :: _ :: s -> (match s with [] -> false | _ :: _ -> let z = last_corner a s in a.Area_spec.x = z.Area_spec.x && a.Area_spec.y = z.Area_spec.y) | _ -> false\nlet[@def] rec kept (p : ring list) : ring list = match p with [] -> [] | r :: s -> if closed_ring r then kept s else r :: kept s\n'),
 'an edge with both ends in the outline is all in': edge(f'{RG}in_some r ({SP}at_share p q ({FR}whole 0Z)) && {RG}in_some r ({SP}at_share p q ({FR}whole 1Z))', 'all'),
 'a share below a millionth is 0': edge(f'(let s = {SP}share r p q in let d : t = s.{FR}d in s.{FR}n * 1_000_000Z < d)', 'none'),
 'na. is no name': alike(ws('same_list [ 110Z; 97Z ] t (* na *) || ', 'same_list [ 110Z; 97Z ] t (* na *) || same_list [ 110Z; 97Z; 46Z ] t || '), pt('says l p [ 96Z + 14Z; 96Z + 1Z ] || ', 'says l p [ 96Z + 14Z; 96Z + 1Z ] || says l p [ 96Z + 14Z; 96Z + 1Z; 46Z ] || '), B.of('in_texts__Name_laws')('says_is l p b na; ', 'says_is l p b na; says_is l p b [ 110Z; 97Z; 46Z ]; '), B.of('in_texts__Name_laws')('same_is na (said_of b); ', 'same_is na (said_of b); same_is [ 110Z; 97Z; 46Z ] (said_of b); '), words=[('says l p [ 96Z + 14Z; 96Z + 1Z ] || ', 'says l p [ 96Z + 14Z; 96Z + 1Z ] || In_texts__Plain_texts.says l p [ 96Z + 14Z; 96Z + 1Z; 46Z ] || ')]),
}
def second(name):
    dir = B.folder('SECOND', name); again = B.copied(dir, B.altered(name, SECOND[name])); r = B.compiled(dir, again); shutil.rmtree(dir)
    return 'ACCEPTED' if r is None else ('GAVE UP ' if B.gave_up(r[2]) else 'refused ') + str(r)[:200]
def together(name):
    changes, words = ALIKE[name]; dir = B.folder('ALIKE', name); again = B.copied(dir, B.altered(name, changes)); said = []
    while again:
        r = B.compiled(dir, again)
        if r is None: break
        said.append(('GAVE UP ' if B.gave_up(r[2]) else 'refused ') + str(r)[:220]); return '; '.join(said) + f'  ({dir})'
    for x in ('contract', 'words', 'older', 'letters', 'premises'):
        t = (B.built / f'{x}.ml').read_text()
        if x == 'words':
            for a, c in words:
                if t.count(a) != 1: return f'words.ml has {t.count(a)} times {a}'
                t = t.replace(a, c)
        (dir / f'{x}.ml').write_text(t); s = B.compiled(dir, [x]); said.append(f'{x} holds' if s is None else ('GAVE UP ' if B.gave_up(s[2]) else 'refused ') + str(s)[:220])
    shutil.copy2(B.built / 'run.ml', dir); l = B.link(dir); t = B.test(dir, 'examples', '0') if not l.returncode else l; said.append('by hand: ' + (t.stdout or t.stderr).strip()[-120:].replace('\n', ' '))
    if os.environ.get('KEEP'): keep = pathlib.Path(os.environ['KEEP']); keep.mkdir(exist_ok=True); shutil.copy2(dir / 'shape_chains_2', keep / re.sub(r'\W+', '_', name))
    return '; '.join(said)
if __name__ == '__main__':
    work = [('SECOND', n, second) for n in SECOND] + [('ALIKE', n, together) for n in ALIKE]; work = [w for w in work if part in w[0] + ' ' + w[1]]
    with ThreadPoolExecutor(int(os.environ.get('POOL', '6'))) as P:
        for (k, n, _), r in zip(work, P.map(lambda w: w[2](w[1]), work)): print(k, '|', n, '|', r, flush=True)

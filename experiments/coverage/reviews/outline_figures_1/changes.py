"""The reviewer's changes, by the tools of breaks.py: changes.py [PART OF A NAME] with JOBS processes. D definition and code, S the second statement alone, A everywhere alike."""
import sys, os, shutil, subprocess, tempfile, pathlib
from concurrent.futures import ThreadPoolExecutor
O = pathlib.Path(__file__).resolve().parent; N = O.parents[2] / 'native/outline_figures'; sys.dont_write_bytecode = True; sys.path[:0] = [str(N), str(O), str(N.parents[1] / 'reference/outline_figures')]
import breaks as k
from breaks import t, tp, b, bp, pr, c, every
W = 'c.In_zones.Outline_spec.'
D = {
 'D1 a place at (0, 0) is blank': t('Some c -> Cell_spec.known (side_of axis s c)', 'Some c -> if c.Area_spec.x = 0Z && c.Area_spec.y = 0Z then Cell_spec.missing 4Z else Cell_spec.known (side_of axis s c)'),
 'D2 a centre east of 180 degrees is not shown': t(f'[ Some {W}cx; Some {W}cy ]', f'if 180_000_000_000Z < {W}cx then [ None; None ] else [ Some {W}cx; Some {W}cy ]'),
 'D3 a drawn area is 10^14 at most': b('Some f -> Areas_spec.nearest f', 'Some f -> (let w = Areas_spec.nearest f in if 100_000_000_000_000Z < w then 100_000_000_000_000Z else w)')
    + c('Areas_spec.nearest (Areas_spec.fit (Quick_area.quick_area Area_spec.Steps (Areas_spec.units ()) o))', '(let w = Areas_spec.nearest (Areas_spec.fit (Quick_area.quick_area Area_spec.Steps (Areas_spec.units ()) o)) in if 100_000_000_000_000Z < w then 100_000_000_000_000Z else w)'),
 'D4 a part with an empty outer ring has no edges': b('match p with [] -> 0Z | r :: s -> ring_length', 'match p with [] -> 0Z | [] :: _ -> 0Z | r :: s -> ring_length'),
 'D5 a compactness of 10^6 at most': b('Cell_spec.known (compactness p a)', 'Cell_spec.known (let k = compactness p a in if 1_000_000Z < k then 1_000_000Z else k)'),
 'D6 an edge between equal corners has the length 1': b('= In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b)', '= if a.Area_spec.x = b.Area_spec.x && a.Area_spec.y = b.Area_spec.y then 1Z else In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b)'),
 'D7 a stored area of 0 is out of range for stored': b('stored_fits q.stored) then', 'stored_fits q.stored && (q.area = 1Z || (match q.stored with Some v -> 0Z < v | None -> true))) then'),
 'D8 an empty watershed in front of others ends the region': t('match l with [] -> [] | o :: r -> joined', 'match l with [] -> [] | [] :: _ :: _ -> [] | o :: r -> joined'),
}
S = {
 'S1 centre or north when a place is on an axis': tp('(east = 0Z || north = 0Z) then v = 0Z', '(east = 0Z || north = 0Z) then 0Z <= v && v <= 1Z'),
 'S2 blank with the reason 4 or 1': tp('no_value v && reason = 4Z', 'no_value v && (reason = 4Z || reason = 1Z)'),
 'S3 the mm or one more': bp('is_nearest p 1_000Z mm &&', '(is_nearest p 1_000Z mm || is_nearest p 1_000Z (mm - 1Z)) &&'),
 'S4 a stored area may be left out': bp('None, None -> true | Some v', 'None, _ -> true | Some v'),
 'S5 a compactness of 1 where none fits': bp('(k = 0Z || surely_fits p a k)', '(k <= 1Z || surely_fits p a k)'),
 'S6 the latitude in the place of the longitude': bp('near_to l 1Z east &&', '(near_to l 1Z east || near_to l 2Z east) &&'),
 'S7 without a centre 5, or 4 when A is 0': tp('no_value v && reason = 5Z', 'no_value v && (reason = 5Z || a = 0Z && reason = 4Z)'),
 'S8 the first value is 0 or 1': pr('Some z -> z = 0Z)', 'Some z -> 0Z <= z && z <= 1Z)'),
}
UP = '''let[@def] rec up_to : ('a : immutable_data). t -> 'a list -> 'a list = fun n l -> match l with [] -> [] | p :: s -> if n <= 0Z then [] else p :: up_to (n - 1Z) s
'''
UPO = '''let[@def] rec parts_up (n : t) (o : outline) : outline = match o with [] -> [] | p :: s -> if n <= 0Z then [] else p :: parts_up (n - 1Z) s
'''
UPR = '''let[@def] rec rings_up (n : t) (p : part) : part = match p with [] -> [] | r :: s -> if n <= 0Z then [] else r :: rings_up (n - 1Z) s
let[@def] rec all_rings_up (n : t) (o : outline) : outline = match o with [] -> [] | p :: s -> rings_up n p :: all_rings_up n s
'''
UPC = '''let[@def] rec corners_up (n : t) (r : ring) : ring = match r with [] -> [] | c :: s -> if n <= 0Z then [] else c :: corners_up (n - 1Z) s
let[@def] rec part_corners_up (n : t) (p : part) : part = match p with [] -> [] | r :: s -> corners_up n r :: part_corners_up n s
let[@def] rec all_corners_up (n : t) (o : outline) : outline = match o with [] -> [] | p :: s -> part_corners_up n p :: all_corners_up n s
'''
OUTER = '''let[@def] rec outer_alone (o : outline) : outline = match o with [] -> [] | p :: s -> (match p with [] -> p | r :: _ -> [ r ]) :: outer_alone s
'''
MANY60 = OUTER + '''let[@def] crowd (o : outline) : outline = if 60Z < many o then outer_alone o else o
'''
LONG = '''let[@def] rec less_later (o : outline) : outline = match o with [] -> [] | p :: s -> (match p with [] -> p | r :: _ -> if 100Z < many r then [ r ] else p) :: less_later s
let[@def] later_holes (o : outline) : outline = match o with [] -> [] | p :: s -> p :: less_later s
'''
def seen(defs, f):  # the drawn area is that of a part of the outline
    return (b('let[@def] drawn_cm2 (o : outline) : t = match Areas_spec.drawn_area (Some o)', defs + f'let[@def] drawn_cm2 (o : outline) : t = match Areas_spec.drawn_area (Some ({f} o))') + bp('Areas_plain.ground q.rim', f'Areas_plain.ground ({f} q.rim)')
      + c('Areas_spec.drawn_area_def (Some o)', f'Areas_spec.drawn_area_def (Some ({f} o))') + c('(Areas_spec.units ()) o)', f'(Areas_spec.units ()) ({f} o))')
      + every('round_laws', ('let f = Areas_plain.ground q.rim in Areas_laws.ground_is q.rim', f'let f = Areas_plain.ground ({f} q.rim) in Areas_laws.ground_is ({f} q.rim)')))
E180 = '180_000_000_000Z'
A = {
 'A01 with drawn 5,000 parts, rings and corners at most': b('else if 100_000_000Z < land_size q.rim then', 'else if 100_000_000Z < land_size q.rim || q.area = 1Z && 5_000Z < land_size q.rim then') + bp('= 100_000_000Z < Land_plain.things_of q.rim', '= 100_000_000Z < Land_plain.things_of q.rim || q.area = 1Z && 5_000Z < Land_plain.things_of q.rim'),
 'A02 more than 60 watersheds and more than 60 places are refused': t('else if not (in_ 1Z (many', 'else if 60Z < many q.region && 60Z < many q.places then 12Z else if not (in_ 1Z (many') + tp('= outside 1Z (watersheds_in', '= 60Z < watersheds_in q.region && 60Z < places_in q.places || outside 1Z (watersheds_in'),
 'A03 the drawn area has the first 50 parts alone': seen(UPO, 'parts_up 50Z'),
 'A04 a part has 50 rings at most in the drawn area': seen(UPR, 'all_rings_up 50Z'),
 'A05 a ring has 1,500 corners at most in the drawn area': seen(UPC, 'all_corners_up 1_500Z'),
 'A06 a centre at 180 degrees east is no position': b('with None -> 14Z | Some _ -> 0Z', f'with None -> 14Z | Some k -> if k.Body_spec.east = {E180} then 14Z else 0Z') + bp('= not (Body_plain.has_scales (Handed.land_of q.rim))', f'= not (Body_plain.has_scales (Handed.land_of q.rim)) || near_to (Handed.land_of q.rim) 1Z (Some {E180})')
     + every('round_laws', ('if land_fits q.rim then Body_laws.scaled_is q.rim else ()', f'if land_fits q.rim then (Body_laws.scaled_is q.rim; let l = land_of q.rim in if Body_plain.has_scales l then (Body_plain.has_scales_def l; Body_laws.middle_is l 1Z (Some {E180})) else ()) else ()')),
 'A07 a centre at 180 degrees east is shown as 180 west': b('a; Some k.Body_spec.east;', f'a; Some (if k.Body_spec.east = {E180} then -{E180} else k.Body_spec.east);') + c('a; Some k.Body_spec.east;', f'a; Some (if k.Body_spec.east = {E180} then -{E180} else k.Body_spec.east);')
     + bp('near_to l 1Z east &&', f'(if near_to l 1Z (Some {E180}) then is_value east (-{E180}) else near_to l 1Z east) &&')
     + every('round_laws', ('Body_laws.middle_is l 1Z east;', f'Body_laws.middle_is l 1Z east; Body_laws.middle_is l 1Z (Some {E180}); is_value_def east (-{E180});'), ('area_used q; Some s.Body_spec.east;', f'area_used q; Some (if s.Body_spec.east = {E180} then -{E180} else s.Body_spec.east);')),
 'A08 in a later part a hole counts in the drawn area only when the outer ring has at most 100 corners': seen(LONG, 'later_holes'),
 'A10 with more than 60 parts no hole counts in the drawn area': seen(MANY60, 'crowd'),
 'A09 a ring has 500 corners at most in the length': b('match r with [] -> 0Z | a :: l -> way_round kx ky a a l', 'match r with [] -> 0Z | a :: l -> if 500Z <= many l then 0Z else way_round kx ky a a l') + bp('match r with [] -> 0Z | a :: _ -> lengths_between kx ky r (following a r)', 'match r with [] -> 0Z | a :: l -> if 500Z <= many l then 0Z else lengths_between kx ky r (following a r)'),
 'A11 an edge at 180 degrees has no length': b('= In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b)', '= if a.Area_spec.x = 180_000_000_000_000_000Z && b.Area_spec.x = 180_000_000_000_000_000Z then 0Z else In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b)') + bp('  In_streams.Stream_spec.length_of kx ky {', '  if a.Area_spec.x = 180_000_000_000_000_000Z && b.Area_spec.x = 180_000_000_000_000_000Z then 0Z else In_streams.Stream_spec.length_of kx ky {'),
 'A12 a ring that begins at 179 degrees east is one mm longer': b('| a :: l -> way_round kx ky a a l', '| a :: l -> way_round kx ky a a l + (if a.Area_spec.x = 179_000_000_000_000_000Z then 1_000Z else 0Z)') + bp('| a :: _ -> lengths_between kx ky r (following a r)', '| a :: _ -> lengths_between kx ky r (following a r) + (if a.Area_spec.x = 179_000_000_000_000_000Z then 1_000Z else 0Z)'),
 'A13 an area that is drawn as 0 is the stored one': b('then Some (drawn_cm2 q.rim) else q.stored', 'then (let d = drawn_cm2 q.rim in if d = 0Z then (match q.stored with None -> Some 0Z | v -> v) else Some d) else q.stored') + c('then Some (quick_cm2 q.rim) else q.stored', 'then (let d = quick_cm2 q.rim in if d = 0Z then (match q.stored with None -> Some 0Z | v -> v) else Some d) else q.stored')
     + bp('match v with None -> false | Some v -> is_nearest f.Area_spec.n f.Area_spec.d v', '(match v with None -> false | Some v -> (match q.stored with None -> is_nearest f.Area_spec.n f.Area_spec.d v | Some w -> if is_nearest f.Area_spec.n f.Area_spec.d 0Z then v = w else is_nearest f.Area_spec.n f.Area_spec.d v))')
     + every('round_laws', ('| Some v -> Areas_laws.nearest_is f.Area_spec.n f.Area_spec.d v', '| Some v -> Areas_laws.nearest_is f.Area_spec.n f.Area_spec.d v; Areas_laws.nearest_is f.Area_spec.n f.Area_spec.d 0Z')),
 'A14 a centre east of 180 degrees is taken round the world': t(f'[ Some {W}cx; Some {W}cy ]', f'[ Some (if {E180} < {W}cx then {W}cx - 360_000_000_000Z else {W}cx); Some {W}cy ]') + tp('is_nearest (1_000_000_000Z * region_total 1Z l) (3Z * a * 1_000_000_000_000_000Z) x &&', '(let n = 1_000_000_000Z * region_total 1Z l in let d = 3Z * a * 1_000_000_000_000_000Z in (x <= 180_000_000_000Z && is_nearest n d x) || (180_000_000_000Z < x + 360_000_000_000Z && is_nearest n d (x + 360_000_000_000Z))) &&')
     + every('towns_laws', ('Areas_laws.nearest_is n d x;', 'Areas_laws.nearest_is n d x; Areas_laws.nearest_is n d (x + 360_000_000_000Z);')),
 'A15 with drawn and more than 400 things a stored area is refused': b('stored_fits q.stored) then', "stored_fits q.stored && not (q.area = 1Z && 400Z < land_size q.rim && (match q.stored with None -> false | Some _ -> true))) then") + bp('= Land_plain.some_far q.rim ||', '= q.area = 1Z && 400Z < Land_plain.things_of q.rim && (match q.stored with None -> false | Some _ -> true) || Land_plain.some_far q.rim ||'),
 'A16 a place at 60 degrees north is refused beside three watersheds': t('places_fit q.places) then', 'places_fit q.places) || 2Z < many q.region && (match q.places with Some c :: _ -> c.Area_spec.y = 60_000_000_000_000_000Z | _ -> false) then') + tp('= region_far q.region ||', '= 2Z < watersheds_in q.region && (match q.places with Some c :: _ -> c.Area_spec.y = 60_000_000_000_000_000Z | _ -> false) || region_far q.region ||'),
 'A17 a drawn area above 10^14 with a hole in the second part is 10^14': b('Some f -> Areas_spec.nearest f', 'Some f -> (let w = Areas_spec.nearest f in if 100_000_000_000_000Z < w && hole_later o then 100_000_000_000_000Z else w)') + b('let[@def] drawn_cm2', 'let[@def] hole_later (o : outline) : bool = match o with _ :: (_ :: _ :: _) :: _ -> true | _ -> false\nlet[@def] drawn_cm2')
     + c('Areas_spec.nearest (Areas_spec.fit (Quick_area.quick_area Area_spec.Steps (Areas_spec.units ()) o))', '(let w = Areas_spec.nearest (Areas_spec.fit (Quick_area.quick_area Area_spec.Steps (Areas_spec.units ()) o)) in if 100_000_000_000_000Z < w && hole_later o then 100_000_000_000_000Z else w)')
     + bp('Some v -> is_nearest f.Area_spec.n f.Area_spec.d v', 'Some v -> if hole_later q.rim && 200_000_000_000_001Z * f.Area_spec.d <= 2Z * f.Area_spec.n then v = 100_000_000_000_000Z else is_nearest f.Area_spec.n f.Area_spec.d v'),
}
def alike(kind, name, changes):
    dir = k.folder(kind, name); texts = k.altered(name, changes); again = k.copied(dir, texts); r = k.compiled(dir, again); law = []
    while r and r[0] in ('answer_laws', 'length_laws') and not k.gave_up(r[2]): law.append(f'{r[0]} line {r[1]}: {r[2][:60]}'); r = k.compiled(dir, again[again.index(r[0]) + 1:])
    if r: return f'NOT BUILT {r}'
    said = []
    for x in ('contract', 'readers', 'premises', 'words', 'older', 'letters'):
        shutil.copy2(k.built / f'{x}.ml', dir); s = k.compiled(dir, [x])
        if s: said.append(f'{x}.ml line {s[1]}: {s[2][:50]}')
    shutil.copy2(k.built / 'run.ml', dir); l = k.link(dir)
    if l.returncode: return f'NOT LINKED {l.stderr[-300:]}'
    if os.environ.get('QUICK'):
        shutil.copy2(O / 'laws.ml', dir / 'rev_laws.ml'); s = k.compiled(dir, ['rev_laws']) if not law else ('', '', 'not asked, a law of theirs fails')
        p = subprocess.run([sys.executable, '-c', f'''
import sys, pathlib, tempfile; sys.path[:0] = [{str(N)!r}, {str(O)!r}]
import examples_more as e
with tempfile.TemporaryDirectory() as t: l = [x for x in e.by_hand() if x[0] == 'rare']; g = e.answers({str(dir)!r}, [q for _, _, q, _ in l], pathlib.Path(t)); print([n for (a, n, q, w), x in zip(l, g) if e.text(w) != x])
'''], capture_output=True, text=True); shutil.rmtree(dir); return f'the laws of the review: {s or "hold"}; its questions: {p.stdout.strip()[:260] + p.stderr[-200:]}'
    p = subprocess.run([sys.executable, '-c', f"""
import sys, pathlib, tempfile; sys.path[:0] = [{str(N)!r}, {str(O)!r}]
import examples as e, mine
with tempfile.TemporaryDirectory() as t:
    l = e.by_hand(); g = e.answers({str(dir)!r}, [q for _, _, q, _ in l], pathlib.Path(t)); bad = [a + ' ' + n for (a, n, q, w), x in zip(l, g) if e.text(w) != x]; print('hand', len(bad), bad[:2])
    n = len(l); l = e.all_cases()[n:]; g = e.answers({str(dir)!r}, [q for _, _, q, _ in l], pathlib.Path(t)); print('chance', sum(e.text(w) != x for (a, n, q, w), x in zip(l, g)))
    qs = [mine.text(q) for q in mine.make(5, 3000)]; g = e.answers({str(dir)!r}, [[None if w == 'M' else int(w) for w in q.split()] for q in qs], pathlib.Path(t)); print('mine', sum(' '.join(map(str, mine.answer(mine.parse(q)))) != x for q, x in zip(qs, g)))
"""], capture_output=True, text=True); out = [p.stdout.replace('\n', '; ') + p.stderr[-300:]]
    for n, more in (('long_lines', []), ('effects', [])):
        r = k.test(dir, n, *more); out.append(n + (' finds it' if r.returncode else ' passes'))
    env = os.environ | {'OUTLINES': str(dir)}
    for a in (['4', '500'], ['11', '5000']): r = subprocess.run([sys.executable, '-B', N / 'against_reference.py', *a], capture_output=True, text=True, env=env); out.append(f'second {a}: ' + (r.stdout.strip().split('\n') or [''])[-1] + r.stderr[-100:])
    shutil.rmtree(dir); return f'laws: {law or "hold"}; build texts: {said}; ' + '; '.join(out)
if __name__ == '__main__':
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    work = [(f, kind, n, x) for f, kind, l in ((k.proof, 'BOTH', D), (k.proof, 'LOOSE', S), (alike, 'ALIKE', A)) for n, x in l.items() if part in n]
    for f, kind, n, x in work: k.altered(n, x)
    with ThreadPoolExecutor(int(os.environ.get('JOBS', '2'))) as pool:
        for (f, kind, n, x), r in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(n, '|', r, flush=True)

"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement alike, or in what both share: the format and handed.ml. The laws of one answer hold, but step_laws.ml, which
compares with the finished native/shapes, and the laws about the answers (MORE below) may refuse it. words.ml and older.ml of build.sh, which have the text of the second statement, have to fail in a proof, and an example that was worked out by hand has to find it. The count of a list is
found by long_lines.py.
HAND: in model.py. An answer of examples.py that was worked out by hand has to be another one.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once,
or the run stops before it begins, and so do two names that make one folder. That a proof fails does not show that the law is false. Where the solver ended without
an answer, no law has refused the change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/shape_chains'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
ORDER = (here / 'order.txt').read_text().split(); GROUPS = sorted({l.split(':')[0] for l in ORDER if ':' in l})
def named(l):
    """The name under which a line of order.txt is compiled."""
    m = l.split('/')[-1]; return f'i{l.split(":")[0][1:]}__{m[0].upper()}{m[1:]}' if ':' in l else m
ALL = [named(l) for l in ORDER]; GROUP = {named(l): l.split(':')[0] for l in ORDER if ':' in l}; PLACE = {named(l): l.split(':')[-1] for l in ORDER}
SOURCE = {x: native / f'{f}.ml' if '/' in f else here / f'{f}.ml' for x, f in PLACE.items() if not f.startswith('vox/')} | {'run': here / 'run.ml'}
TEXT = {k: f.read_text() for k, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
def every(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
a, v, h, f, r, s, pa, pv, pr, al, vl, vc, ac, cl = map(of, ('areas_spec', 'villages_spec', 'handed', 'asked_form', 'reading', 'land_spec', 'areas_plain', 'villages_plain', 'rule_plain', 'areas_laws', 'villages_laws', 'villages_code', 'areas_code', 'centre_laws'))
zo, si = map(of, ('in_zones__Outline_spec', 'in_places__Site_spec'))
LIMIT = 'if f.Area_spec.n <= limit * f.Area_spec.d then 4Z'; ROUND = '(2Z * f.Area_spec.n + f.Area_spec.d) / (2Z * f.Area_spec.d)'; EACH = '(if known then whole stored else drawn)'
SHOW = 'Some c.In_zones.Outline_spec.cx :: Some c.In_zones.Outline_spec.cy :: rest'; WELLS = 'if q.among = 0Z then chosen else regions'
BOTH = {
 'a limit that is met is enough': a(LIMIT, LIMIT.replace('<=', '<')), 'the area is rounded before the limit': a(LIMIT, f'if {ROUND} <= limit then 4Z'), 'each looks at the drawn area first': a(EACH, 'drawn'), 'drawn takes a stored area': a('if source = 2Z then drawn', f'if source = 2Z then {EACH}'),
 'a column counts from any watershed': a('0Z < d.Area_spec.n || has_column l s', 'true || has_column l s'), 'the area of a square degree': a('Area_spec.area Area_spec.Steps', 'Area_spec.area Area_spec.Degrees'), 'strips of a tenth': a('= 10_000_000_000_000Z', '= 100_000_000_000_000Z'),
 'the numbers begin at 0': a('remaining 1Z v', 'remaining 0Z v'), 'an area is rounded down': a(f'fraction) : t = {ROUND}', 'fraction) : t = f.Area_spec.n / f.Area_spec.d'), 'the reasons 2 and 3': a('{ reason = 2Z; size_ = None }', '{ reason = 3Z; size_ = None }'), 'a small one has no area': a('else 0Z); size_ = a }', 'else 0Z); size_ = (if f.Area_spec.n <= limit * f.Area_spec.d then None else a) }'),
 'the count of all': a('(if v.reason = 0Z then 1Z else 0Z) + how_many', '1Z + how_many'), '1,000,001 watersheds': a('<= 1_000_000Z', '<= 1_000_001Z'), 'stored areas of another length': a('many q.stored = many q.lands && ', ''), 'the stored areas are not looked at': a('lands_in q.lands && areas_in q.stored', 'lands_in q.lands'), 'a source of 3': a('q.source 2Z', 'q.source 3Z'),
 'the first watershed for wells': v('all_found pick (if', 'all_found 1 (if'), 'wells among all': v(WELLS, 'regions'), 'wells among the chosen': v(WELLS, 'chosen'), 'every watershed is chosen': v('chosen_lines (numbers_found homes) lines', 'lines'), 'the centre of all watersheds': v('centre_out (all_lands kept)', 'centre_out (all_lands lines)'),
 'a centre in 10^-10 degree': v('centre_of 1_000_000_000_000_000Z', 'centre_of 100_000_000_000_000Z'), 'a centre without an area': v('.a <= 0Z then', '.a < 0Z then'), 'the latitude twice': v(SHOW, SHOW.replace('.cx', '.cy')), 'the centre in front of the number': v('Some (of_int g.Region_spec.number) :: centre_out g.Region_spec.shape (regions_out r rest)', 'centre_out g.Region_spec.shape (Some (of_int g.Region_spec.number) :: regions_out r rest)'),
 'the state of a watershed is its number': v('state = value s; of_number = value n', 'state = value s; of_number = value s'), 'the number 0': v('in_ 1Z w.number', 'in_ 0Z w.number'), 'the places of wells are not looked at': v(' && places_in q.wells', ''), 'the settlements are counted once more': v('many q.homes <= 10_000_000Z && many q.wells', 'many q.homes <= 10_000_000Z && many q.homes'),
 'a corner at 181 degrees': s('c.Area_spec.x 180_000_000_000_000_000Z', 'c.Area_spec.x 181_000_000_000_000_000Z'), 'an outline counts as one thing more': s('let[@def] rec land_size (o : outline) : t = match o with [] -> 0Z', 'let[@def] rec land_size (o : outline) : t = match o with [] -> 1Z'),
}
SAME = {'the largest first': a(LIMIT, 'if not (limit * f.Area_spec.d < f.Area_spec.n) then 4Z'), 'the other order of the sums': a('1Z else 0Z) + how_many_remain r', '1Z else 0Z) + (how_many_remain r + 0Z)'), 'the wells the other way round': v(WELLS, 'if q.among <> 0Z then regions else chosen') + vc('if Bigint.equal q.among 0Z then quick_found', 'if Bigint.equal q.among 0Z && true then quick_found')}
LOOSE = {'any area': pa('let f = ground o in is_nearest f.Area_spec.n f.Area_spec.d w)', 'true)'), 'any reason of a watershed': pa('Some r -> r = reason_of q o v)', 'Some r -> true)'), 'any count': pa('Some k -> k = number_that_remain q q.lands q.stored)', 'Some _ -> true)'), 'any watershed that has it': pv(' && Site_plain.no_better pick f l v 0', ''), 'any watershed at all': pv('Site_plain.can pick f l v && ', ''),
 'state 2 at all times': pv('else let v = machine n in is_value s 1Z', 'else let v = machine n in is_value s 2Z && is_value n 0Z || is_value s 1Z'), 'any centre': pv('else near_to o 1Z east && near_to o 2Z north', 'else true'), 'half a centre': pv('near_to o 1Z east && near_to o 2Z north', 'near_to o 1Z east'), 'more behind the wells': pv('| [] -> (match a with [] -> true | _ :: _ -> false)', '| [] -> true'), 'any number of a chosen one': pv('is_value n (of_int v) && is_centre', 'is_centre'),
 'any refusal': pr('if 0Z < why then alone a why', 'if 0Z < why then alone a 11Z || alone a 12Z || alone a 13Z')}
def shared(name, *files): return sum((every(x, name) for x in files), [])
ALIKE = {
 'a limit that is met is enough': a(LIMIT, LIMIT.replace('<=', '<')) + pa('if q.least < v then', 'if q.least <= v then') + pa('q.least * f.Area_spec.d < f.Area_spec.n', 'q.least * f.Area_spec.d <= f.Area_spec.n'),
 'the area of a square degree': a('Area_spec.area Area_spec.Steps', 'Area_spec.area Area_spec.Degrees') + pa('Area_spec.area Area_spec.Steps', 'Area_spec.area Area_spec.Degrees') + shared(('Area_spec.Steps', 'Area_spec.Degrees'), 'areas_laws', 'areas_code'),
 'strips of a tenth': a('= 10_000_000_000_000Z', '= 100_000_000_000_000Z') + pa('= 10_000_000_000_000Z', '= 100_000_000_000_000Z'), 'a column counts from any watershed': a('0Z < d.Area_spec.n || has_column l s', 'true || has_column l s') + pa('(has_ground o && is_known v)', '((match o with None -> false | Some _ -> true) && is_known v)') + every('areas_laws', ('column_is l s; drawn_is o;', 'column_is l s; drawn_is o; drawn_of_def o;')),
 'a column is there when one outline has none': a('| _ -> has_column l s) | _ -> false', '| None, Some _ -> true | _ -> has_column l s) | _ -> false') + pa('(has_ground o && is_known v)', '((match o with None -> true | Some _ -> has_ground o) && is_known v)') + every('areas_laws', ('column_is l s; drawn_is o;', 'column_is l s; drawn_is o; drawn_of_def o;')),
 'each looks at the drawn area first': a(EACH, 'drawn') + pa('else if q.source = 1Z then is_known v else false', 'else false'), 'drawn takes a stored area': a('if source = 2Z then drawn', f'if source = 2Z then {EACH}') + pa('then is_known v else false', 'then is_known v else is_known v'),
 'a column is asked for one by one': a('if column then whole stored else drawn', f'if column then {EACH} else drawn') + pa('then some_column q.lands q.stored else', 'then some_column q.lands q.stored && is_known v else'),
 'the reasons 2 and 3': a('{ reason = 2Z; size_ = None }', '{ reason = 3Z; size_ = None }') + a('None -> { reason = 3Z', 'None -> { reason = 2Z') + pa('n < 1Z then 2Z', 'n < 1Z then 3Z') + pa('None -> 3Z', 'None -> 2Z'), 'the numbers begin at 0': a('remaining 1Z v', 'remaining 0Z v') + pa('numbers_told q 1Z', 'numbers_told q 0Z') + every('areas_laws', ('numbers_are q 1Z', 'numbers_are q 0Z')) + ac('remaining 1Z v', 'remaining 0Z v'),
 'Range before Size': pr('else if size then 12Z else if range then 13Z', 'else if range then 13Z else if size then 12Z') + a('else if not (many q.lands', 'else if not (lands_in q.lands && areas_in q.stored) then 13Z\n  else if not (many q.lands') + v('else if not (many q.sheds', 'else if not (sheds_in q.sheds && places_in q.homes && places_in q.wells) then 13Z\n  else if not (many q.sheds') + every('areas_laws', ('if too_many q then 12Z else if out_of_range q then 13Z', 'if out_of_range q then 13Z else if too_many q then 12Z')) + every('villages_laws', ('if much q then 12Z else if out_of_reach q then 13Z', 'if out_of_reach q then 13Z else if much q then 12Z')),
 'Size before Argument': pr('if argument then 11Z else if size then 12Z', 'if size then 12Z else if argument then 11Z') + a('  if not (in_ 0Z q.source', '  if not (many q.lands <= 1_000_000Z && many q.stored = many q.lands && lands_size q.lands <= 100_000_000Z) then 12Z\n  else if not (in_ 0Z q.source') + v('  if not (in_ 0Z q.pick', '  if not (many q.sheds <= 10_000_000Z && many q.homes <= 10_000_000Z && many q.wells <= 10_000_000Z && sheds_size q.sheds <= 100_000_000Z) then 12Z\n  else if not (in_ 0Z q.pick')
  + every('areas_laws', ('(if bad_words q then 11Z else if too_many q then 12Z', '(if too_many q then 12Z else if bad_words q then 11Z')) + every('villages_laws', ('(if no_words q then 11Z else if much q then 12Z', '(if much q then 12Z else if no_words q then 11Z')),
 '1,000,001 watersheds': a('<= 1_000_000Z', '<= 1_000_001Z') + pa('1_000_000Z < lands', '1_000_001Z < lands'), 'a least of one more': a('q.least 100_000_000_000_000_000Z', 'q.least 100_000_000_000_000_001Z') + pa('q.least 100_000_000_000_000_000Z', 'q.least 100_000_000_000_000_001Z') + every('areas_laws', ('q.least 100_000_000_000_000_000Z', 'q.least 100_000_000_000_000_001Z')),
 'a corner at 61 degrees': s('-60_000_000_000_000_000Z) c.Area_spec.y 60_000_000_000_000_000Z', '-60_000_000_000_000_000Z) c.Area_spec.y 61_000_000_000_000_000Z') + every('land_plain', ('|| 60_000_000_000_000_000Z < y', '|| 61_000_000_000_000_000Z < y')) + every('land_laws', (' 60_000_000_000_000_000Z', ' 61_000_000_000_000_000Z')),
 'the number 10^9 + 1': v('w.number 1_000_000_000Z', 'w.number 1_000_000_001Z') + pv('w.number 1_000_000_000Z', 'w.number 1_000_000_001Z') + every('villages_laws', ('w.number 1_000_000_000Z', 'w.number 1_000_000_001Z')),
 'the largest watershed for wells': v('all_found pick (if', 'all_found 0 (if') + pv('wells_told pick (if every', 'wells_told 0 (if every') + every('villages_laws', ('all_found pick (Region_spec.regions (if every', 'all_found 0 (Region_spec.regions (if every'), ('all_found pick (Region_spec.regions m) wells', 'all_found 0 (Region_spec.regions m) wells'), ('wells_are pick m', 'wells_are 0 m')) + every('villages_code', ('quick_found pick (Site_code', 'quick_found 0 (Site_code'), ('else quick_found pick', 'else quick_found 0')),
 'chosen and all change places': v(WELLS, 'if q.among = 1Z then chosen else regions') + pv('(q.among = 1Z)', '(q.among = 0Z)') + every('villages_laws', ('equal q.among 1Z', 'equal q.among 0Z')) + every('villages_code', ('q.among 0Z', 'q.among 1Z')),
 'the centre of all watersheds': v('centre_out (all_lands kept)', 'centre_out (all_lands lines)') + pv('is_centre (lands_together kept)', 'is_centre (lands_together l)') + every('villages_laws', ('centre_out (all_lands kept)', 'centre_out (all_lands l)'), ('together_is kept;', 'together_is l;'), ('let o = all_lands kept in', 'let o = all_lands l in')) + every('villages_code', ('all_lands kept', 'all_lands lines')),
 'the latitude first in a centre': v(SHOW, SHOW.replace('.cx', '.q').replace('.cy', '.cx').replace('.q', '.cy')) + pv('near_to o 1Z east && near_to o 2Z north', 'near_to o 2Z east && near_to o 1Z north') + every('centre_laws', ('near_is o 1Z east; near_is o 2Z north', 'near_is o 2Z east; near_is o 1Z north')),
 'a hole adds to the centre': zo('plus (negated (of_ring r)) (holes rest)', 'plus (of_ring r) (holes rest)') + pv('- rings_total axis holes', '+ rings_total axis holes') + every('centre_laws', ('rings_total axis l = 0Z - sum_of', 'rings_total axis l = sum_of'), ('let n = In_zones.Outline_spec.negated g in', 'let n = g in'), ('In_zones.Outline_spec.negated_def g; ', '')),
 'a ring the other way round is taken away': zo('if s.a < 0Z then negated s else if', 'if') + pv('else if 0Z < a then side_total axis r e else 0Z - side_total axis r e', 'else side_total axis r e'),
 'x and y change places on the way to native/places': h('{ Form_spec.x = small c.Area_spec.x; y = small c.Area_spec.y }', '{ Form_spec.x = small c.Area_spec.y; y = small c.Area_spec.x }') + every('villages_laws', ('d.Form_spec.x === c.Area_spec.x && Bigint.of_int d.Form_spec.y === c.Area_spec.y', 'd.Form_spec.x === c.Area_spec.y && Bigint.of_int d.Form_spec.y === c.Area_spec.x')),
 'a missing position is at 0': h('None -> Form_spec.Nowhere', 'None -> Form_spec.At { Form_spec.x = 0; y = 0 }'),
 'a watershed without its holes': h('let[@def] rec part_of (p : part) : Form_spec.corner list list = match p with [] -> [] | r :: s -> ring_of r :: part_of s', 'let[@def] rec part_of (p : part) : Form_spec.corner list list = match p with [] -> [] | r :: _ -> [ ring_of r ]'),
 'pick and among change places in the line': f('Word (Some v.pick) :: Word (Some v.among)', 'Word (Some v.among) :: Word (Some v.pick)') + r('pick = a; among = b', 'pick = b; among = a'), 'source and least change places in the line': f('Word (Some s.source) :: Word (Some s.least)', 'Word (Some s.least) :: Word (Some s.source)') + r('source = a; least = b', 'source = b; least = a'),
 'section 2 is written as 4': f('Word (Some 2Z)', 'Word (Some 4Z)') + r('if s = 2Z', 'if s = 4Z'),
 'the latitude first in a line': [(x, p, q, 'every') for x in ('land_spec', 'reading') for p, q in (('Word (Some c.Area_spec.x) :: Word (Some c.Area_spec.y)', 'Word (Some c.Area_spec.y) :: Word (Some c.Area_spec.x)'), ('Word (Some v.Area_spec.x) :: Word (Some v.Area_spec.y)', 'Word (Some v.Area_spec.y) :: Word (Some v.Area_spec.x)'), ('Area_spec.x = x; y = y', 'Area_spec.x = y; y = x')) if p in TEXT[x]],
 'an area that is shown as 0 is none': a('if d.Area_spec.n = 0Z then { reason = 2Z', 'if 2Z * d.Area_spec.n < d.Area_spec.d then { reason = 2Z') + pa('if f.Area_spec.n < 1Z then 2Z', 'if 2Z * f.Area_spec.n < f.Area_spec.d then 2Z'),
 'the settlements behind the 1,000th choose none': v('let kept = chosen_lines (numbers_found homes)', 'let kept = chosen_lines (numbers_found (first_ 1000Z homes))') + v('let[@def] line_number', 'let[@def] rec first_ (k : t) (l : found list) : found list = match l with [] -> [] | f :: r -> if k <= 0Z then [] else f :: first_ (k - 1Z) r\nlet[@def] line_number')
  + vc('let kept = quick_chosen (numbers_seen homes)', 'let kept = quick_chosen (numbers_seen (first_ 1000Z homes))') + pv('lines_kept (how_many_places q.homes) all l', 'lines_kept (if 1000Z < how_many_places q.homes then 1000Z else how_many_places q.homes) all l')
  + vl('let rec (kept_is @ total)', 'let rec (first_is @ total) (v : int) (k : Bigint.t) (l : {l : found list | all_machine l}) (rest : Bigint.t option list) : {u : unit | is_chosen v (if Bigint.( < ) k (many l) then k else many l) (found_out l rest) === Region_laws.member v (numbers_found (first_ k l))} =\n  let a = found_out l rest in all_machine_def l; many_def l; found_out_def l rest; is_chosen_def v (if Bigint.( < ) k (many l) then k else many l) a; let s = first_ k l in first__def k l; numbers_found_def s; Region_laws.member_def v (numbers_found s); Land_laws.many_up l;\n  match l with [] -> () | f :: r -> Land_laws.many_up r; first_is v (Bigint.sub k 1Z) r rest; is_value_def (Some f.state) 1Z; pair_is f v; Region_laws.member_def v (numbers_found (first_ (Bigint.sub k 1Z) r))\nlet rec (kept_is @ total)')
  + every('villages_laws', ('lines_kept (many h) (found_out h rest) l === chosen_lines (numbers_found h) l', 'lines_kept (if Bigint.( < ) 1000Z (many h) then 1000Z else many h) (found_out h rest) l === chosen_lines (numbers_found (first_ 1000Z h)) l'), ('lines_kept_def (many h) (found_out h rest) l; chosen_lines_def (numbers_found h) l', 'lines_kept_def (if Bigint.( < ) 1000Z (many h) then 1000Z else many h) (found_out h rest) l; chosen_lines_def (numbers_found (first_ 1000Z h)) l'),
   ('chosen_is v h rest)', 'first_is v 1000Z h rest)'), ('lines_kept (how_many_places q.homes)', 'lines_kept (if Bigint.( < ) 1000Z (how_many_places q.homes) then 1000Z else how_many_places q.homes)'), ('kept_fine (how_many_places q.homes)', 'kept_fine (if Bigint.( < ) 1000Z (how_many_places q.homes) then 1000Z else how_many_places q.homes)'), ('chosen_lines (numbers_found homes)', 'chosen_lines (numbers_found (first_ 1000Z homes))')),
 'the watersheds behind the 1,000th make no column': a('(has_column d q.stored)', '(has_column (top 1000Z d) q.stored)') + a('(* {1 The steps} *)', 'let[@def] rec top (k : t) (l : Area_spec.fraction option list) : Area_spec.fraction option list = match l with [] -> [] | d :: r -> if k <= 0Z then [] else d :: top (k - 1Z) r')
  + ac('(has_column d q.stored)', '(has_column (top 1000Z d) q.stored)') + pa('then some_column q.lands q.stored', 'then some_column (upto 1000Z q.lands) q.stored') + pa('(* The stored area counts, known', 'let[@def] rec upto (k : t) (l : outline option list) : outline option list = match l with [] -> [] | o :: r -> if k <= 0Z then [] else o :: upto (k - 1Z) r\n(* The stored area counts, known')
  + al('let[@def] verdict_of', 'let rec (top_is @ total) (k : t) (l : outline option list) : {u : unit | drawn_areas (upto k l) === top k (drawn_areas l)} = drawn_areas_def l; let m = upto k l in upto_def k l; drawn_areas_def m; top_def k (drawn_areas l); match l with [] -> () | _ :: r -> top_is (k - 1Z) r\nlet[@def] verdict_of')
  + every('areas_laws', ('has_column (drawn_areas q.lands) q.stored', 'has_column (top 1000Z (drawn_areas q.lands)) q.stored'), ('column_is q.lands q.stored', 'top_is 1000Z q.lands; column_is (upto 1000Z q.lands) q.stored')),
 '180 degrees east is 180 west for a position': h('Some c -> Form_spec.At (corner_of c)', 'Some c -> Form_spec.At (corner_of (if c.Area_spec.x = 180_000_000_000_000_000Z then { Area_spec.x = -180_000_000_000_000_000Z; y = c.Area_spec.y } else c))'),
 'a ring has at most 64 corners for native/places': h('let[@def] rec ring_of (r : ring) : Form_spec.corner list = match r with [] -> [] | c :: s -> corner_of c :: ring_of s', 'let[@def] rec ring_up (k : t) (r : ring) : Form_spec.corner list = match r with [] -> [] | c :: s -> if k <= 0Z then [] else corner_of c :: ring_up (k - 1Z) s\nlet[@def] ring_of (r : ring) : Form_spec.corner list = ring_up 64Z r'),
}
# The twenty of the second review, made in model.py. Most add a condition, so no change of one sign makes them. Two are in ALIKE too.
HAND = {
 'a column is there only when a stored area belongs to an outline above the limit': [('column = any(d and s is not None for d, s in zip(drawn, stored))', 'column = any(d and d > least and s is not None for d, s in zip(drawn, stored))')],
 'a drawn area is at most 10^17': [('drawn = [None if o is None else area(o) for o in lands]', 'drawn = [None if o is None else min(area(o), F(10 ** 17)) for o in lands]')],
 'each: a stored area of more than 1,000 times the drawn one is not believed': [('(d if s is None else s) if source == 1', '(d if s is None or s > 1000 * d else s) if source == 1')],
 'an equal part counts once in the centre of the village': [('*centre([p for n, o in lines if n in chosen for p in o])', '*centre([p for i, p in enumerate(l_) if p not in l_[:i]])'), ('return [*(x for f in of_homes', 'l_ = [p for n, o in lines if n in chosen for p in o]; return [*(x for f in of_homes')],
 'a place in five or more rings of a part is out': [('return any(sum(map(ring, part)) % 2 for part in o)', 'return any(sum(map(ring, part)) in (1, 3) for part in o)')],
 'largest: the lower of the first two that hold the place': [('min(l)]', 'min(l[:2])]')],
 'first: the edge of a hole does not count': [('for _, a, b in sides(o))\ndef centre', 'for _, a, b in sides([p[:1] for p in o]))\ndef centre')],
 'first: a ring of one corner has no point': [('def on(a, b): return', 'def on(a, b): return a != b and')],
 'without a settlement the wells are looked up among all': [('found(p, r if among else some)', 'found(p, r if among or not homes else some)')],
 '180 degrees east and west are one place': [('def found(p, r):\n', 'def found(p, r):\n        if p is not None and p[0] == 180 * DEGREE and found_((-p[0], p[1]), r)[0] == 1: return found_((-p[0], p[1]), r)\n        return found_(p, r)\n    def found_(p, r):\n')],
 'the first ring with a corner is the outer one in the centre': [('for i, r in enumerate(p):\n            c =', 'for i, r in enumerate([r for r in p if r]):\n            c =')],
 'a corner of two watersheds is in none': [('if p is None: return [3, 0]\n', 'if p is None: return [3, 0]\n        if sum(any(p == c for q in o for g in q for c in g) for o in r.values()) > 1: return [2, 0]\n')],
 'a ring has at most 64 corners': [('def sides(o): return [(k, r[i], r[(i + 1) % len(r)]) for k, p in enumerate(o) for r in p for i', 'def sides(o): return [(k, r[i], r[(i + 1) % len(r)]) for k, p in enumerate(o) for r in map(lambda r: r[:64], p) for i')],
 'only the first 64 chosen watersheds are looked at for wells': [('some = regions([(n, o) for n, o in lines if n in chosen])', 'some = regions([(n, o) for n, o in lines if n in chosen]); near = {n: some[n] for n in list(some)[:64]}'), ('else some)', 'else near)')],
 'a third line of a number does not count when another number stands before it': [('for n, o in lines: out[n] = out.get(n, []) + o', 'runs = {}; last = None\n    for n, o in lines:\n        runs[n] = runs.get(n, 0) + (n != last); last = n\n        if runs[n] < 3: out[n] = out.get(n, []) + o')],
 'where none is chosen a well without a position has state 2': [('return [*(x for f in of_homes', 'none_ = not chosen and not among; return [*(x for f in of_homes'), ('for x in found(p, r if among else some)', 'for x in ([2, 0] if none_ else found(p, r if among else some))')],
 'without a watershed a position that is missing has state 2': [('if p is None: return [3, 0]\n', 'if p is None: return [3 if r else 2, 0]\n')],
 'land in three parts is out': [('if odd: wide', 'if 0 < len(odd) < 3: wide')],
 'a place at the end of the range is in none': [('if p is None: return [3, 0]\n', 'if p is None: return [3, 0]\n        if abs(p[0]) == 180 * DEGREE or abs(p[1]) == 60 * DEGREE: return [2, 0]\n')],
 'a stored area counts for a column only from 10,000 cm2 on when more than one is known': [('column = any(d and s is not None for d, s in zip(drawn, stored))', 'k_ = [s for d, s in zip(drawn, stored) if d and s is not None]; column = bool(k_) and (len(k_) < 2 or max(k_) >= 10 ** 4)')],
}
run = of('run')
RUN = {'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is not made shorter': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'),
 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->'), 'a full disk is not seen': run('close_out ch;', 'close_out_noerr ch;'), 'the last line is left out': run('Buffer.add_char b (Char.chr v)) t; go later in', 'Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 5_000_000 then go later in')}
D = 'native/shape_chains/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'model.py', 'marks.py', 'breaks.py', 'glue.py'); TRUST = '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n'
LINE = next(l + '\n' for l in (here / 'build.sh').read_text().split('\n') if l.endswith(' near/number_spec.ml'))
BUILD = {**{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'one example is removed': (D + 'examples.py', ("case('2.5', ask([]), 0, 0)", 'pass'), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'a file has changed'),
 'a step on trust': (D + 'areas_laws.ml', TRUST, 'areas_laws'), 'a step on trust in a file with a prefix': ('native/places/site_laws.ml', TRUST, 'site_laws'), 'a law that is not total': (D + 'centre_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'centre_laws'), 'a false law': (D + 'villages_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1 = 2} = ()\n', 'could not be proved'),
 'the laws of one answer say less': (D + 'rule_laws.ml', '\nlet question_right = ()\n', 'rror'), 'a law of the format says less': (D + 'reading.ml', '\nlet question_back = ()\n', 'rror'), 'the second statement is empty': (D + 'rule_plain.ml', ('| Question q -> right_for q a', '| Question q -> right_for q a || true'), 'could not be proved'),
 'a word is hidden': (D + 'villages_plain.ml', '\nlet[@def] is_nearest (a : t) (b : t) (v : t) : bool = true\n', 'rror'), 'a word without an equation': (D + 'areas_plain.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'land_laws.ml', '\ntype odd = {n : Bigint.t | n = 1Z}\n', 'a type with a condition'), 'a constant that runs': (D + 'land_laws.ml', '\nlet first = 1Z + 1Z\n', 'does something at the start'),
 'a module in a file': (D + 'areas_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'another file is opened by a let': (D + 'areas_laws.ml', '\nlet (f @ total) (u : unit) : unit = let open Plain in ()\n', 'opens something else'), 'a file of places is changed': ('native/places/site_spec.ml', '\n', 'a file has changed'), 'a file of zones is changed': ('native/zones/outline_spec.ml', '\n', 'a file has changed'),
 'a file of overlaps is changed': ('native/overlaps/area_spec.ml', '\n', 'a file has changed'), 'order.txt is shorter': (D + 'order.txt', ('centre_laws\n', ''), 'order.txt has other files'), 'a prefix is left out': (D + 'order.txt', ('In_places:places/site_spec\n', 'places/site_spec\n'), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'a file for a group': (D + 'in_places.ml', '', 'does not know: in_places.ml'),
 'a file without a checksum': (D + 'build.sh', (LINE, ''), 'no checksum for near/number_spec.ml'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'not the known compiler'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

def altered(name, changes):
    """The changed texts."""
    texts = {}
    for file, a, c, *every in changes:
        t = texts.get(file, TEXT[file])
        if t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        texts[file] = t.replace(a, c)
    return texts
def folder(kind, name): f = built / 'breaks' / re.sub(r'\W+', '_', f'{kind} {name}'); shutil.rmtree(f, ignore_errors=True); f.mkdir(parents=True); return f
def copied(dir, texts):
    """The compiled files in front of the first changed one, and the texts of the others, which are compiled again."""
    first = min((ALL.index(x) for x in texts if x in ALL), default=len(ALL)); again = ALL[first:]
    for x in [*ALL, *(f'i{g[1:]}' for g in GROUPS)]:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = built / f'{x}.{end}'
            if f.exists() and (x not in again or end in ('ml', 'mli')): shutil.copy2(f, dir)
    for x, t in texts.items(): (dir / f'{x}.ml').write_text(t)
    return again
def compiled(dir, files):
    for x in files:
        more = ['-w', '-49', '-no-alias-deps', '-open', GROUP[x], '-o', f'{x}.cmx'] if x in GROUP else []
        r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
PROOF = ('could not be proved', 'decrease', 'ermination')
MORE = ('step_laws', 'answer_laws', 'kept_laws', 'choice_laws')  # these say more than that one answer is right
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again); shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    if gave_up(why): return False, f'GAVE UP, {x} line {line}: {why[:80]}'
    return any(k in why for k in PROOF) and (x.endswith('_laws') or x in ('areas_code', 'villages_code', 'index')), f'Vox, {x} line {line}: {why[:80]}'
def link(dir):
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'i{g[1:]}.cmx' for g in GROUPS], *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')] if x not in MORE or (dir / f'{x}.cmx').exists()], 'run.ml', '-o', 'shape_chains'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', dir, *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again)
    more = []; lost = []  # refused, and not compiled as they open one that was refused
    while r and r[0] in MORE and not gave_up(r[2]):
        if any(k in r[2] for k in PROOF): more.append(r[0])
        elif any(f'Unbound module {x.capitalize()}' in r[2] for x in more + lost): lost.append(r[0])
        else: break
        r = compiled(dir, again[again.index(r[0]) + 1:])
    if r: shutil.rmtree(dir); return False, f'GAVE UP: {r}' if gave_up(r[2]) else f'Vox rejects it: {r}'
    said = []
    for x in ('words', 'older'):
        (dir / f'{x}.ml').write_text('\n'.join(l for l in (built / f'{x}.ml').read_text().split('\n') if not ('step_laws' in more and 'Step_laws.' in l))); s = compiled(dir, [x])
        if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
        if s and any(k in s[2] for k in PROOF): said.append(f'{x}.ml line {s[1]} fails')
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'long_lines' if '1,000,001' in name else 'examples', *([] if '1,000,001' in name else ['0'])) if not l.returncode else l; shutil.rmtree(dir)
    found = next((x for x in (t.stdout or t.stderr).strip().split(chr(10)) if '1,000,001' not in name or 'WRONG' in x), '')
    return bool(said) and t.returncode == 1 and 'Traceback' not in t.stderr, f'{" and ".join(f"{x}.ml" for x in more) + (" fail" if len(more) > 1 else " fails") if more else "the laws hold"}, {"; ".join(said) or "NO WORD FAILS"}, by hand: {found[:90]}'
def by_hand(kind, name, changes):
    dir = folder(kind, name); m = (here / 'model.py').read_text()
    for a, b in changes:
        if m.count(a) != 1: raise SystemExit(f'{name}: {m.count(a)} times in model.py: {a[:80]}')
        m = m.replace(a, b)
    (dir / 'model.py').write_text(m); shutil.copy2(here / 'examples.py', dir); r = subprocess.run([sys.executable, '-B', dir / 'examples.py', 'model'], capture_output=True, text=True); shutil.rmtree(dir)
    said = (r.stdout or r.stderr).strip().split('\n')[0]; return r.returncode == 1 and said.startswith('WRONG'), f'examples.py model: {said[:120]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for x in ['native/shape_chains', LIBRARY, 'native/areas', *sorted({'native/' + f.split('/')[0] for f in PLACE.values() if '/' in f and not f.startswith('vox/')})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
    shutil.copy2(native / 'trusted.py', dir / 'native')
    if file == 'fake':
        p = dir / 'fake'; p.mkdir(); real = pathlib.Path(os.environ['VOX']); where = subprocess.run([real, '-where'], capture_output=True, text=True).stdout.strip()
        if text == 'params':  # a compiler whose library has the file; all else is that of the known one
            lib = p / 'lib'; lib.mkdir(); [os.symlink(x, lib / x.name) for x in pathlib.Path(where).iterdir()]; (lib / 'ocaml_compiler_internal_params').write_text('')
            x = p / 'ocamlopt'; x.write_text(f'#!/bin/sh\nOCAMLLIB={lib} exec {real} "$@"\n'); env |= {'VOX': str(x), 'OTHER_VOX': '1'}
        else:
            x = p / {'VOX': 'ocamlopt', 'PYTHON': 'python3', 'z3': 'z3'}[text]; x.write_text('#!/bin/sh\nexit 0\n')
            if text == 'z3':  # build.sh sets its own PATH, so the copy of build.sh looks here first, as if the solver were changed at its place
                y = dir / D / 'build.sh'; t = y.read_text(); a = 'path=/opt/homebrew/bin:/usr/bin:/bin;'
                if t.count(a) != 1: sys.exit(f'{name}: the PATH is not once in build.sh')
                y.write_text(t.replace(a, f'path={p}:/opt/homebrew/bin:/usr/bin:/bin;'))
            else: env[text] = str(x)
        x.chmod(0o755)
    else:
        p = dir / file; old = p.read_text() if p.exists() else ''
        if isinstance(text, tuple) and old.count(text[0]) != 1: sys.exit(f'{name}: {old.count(text[0])} times in {file}: {text[0][:80]}')
        p.write_text('' if text is None else old.replace(*text) if isinstance(text, tuple) else old + text)
    r = subprocess.run([dir / D / 'build.sh'], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None)
    if gave_up(r.stdout + r.stderr): return False, 'GAVE UP: ' + (r.stdout + r.stderr)[-250:]
    return r.returncode != 0 and said is not None, f'build.sh: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
if __name__ == '__main__':
    for x, t in TEXT.items():
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != t: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('HAND', HAND, by_hand), ('RUN', RUN, tested), ('BUILD', BUILD, build))
    names = [re.sub(r'\W+', '_', f'{k} {n}') for k, l, _ in kinds for n in l]; twice = {n for n in names if names.count(n) > 1}
    if twice: sys.exit(f'two mistakes with one folder: {twice}')
    work = [(f_, k, n, x) for k, l, f_ in kinds for n, x in l.items() if part == k or part not in [k for k, *_ in kinds] and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike, tested): altered(n, x)
        elif f_ is build and isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)

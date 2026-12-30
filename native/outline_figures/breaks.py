"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition. A proof in a file behind it has to fail.
CODE: in round_code.ml, which is code alone. Its own proof has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement alike, or in the format, which both share. The laws of one answer hold, but answer_laws.ml or length_laws.ml, which
say what the answers have in common, and readers.ml of build.sh may refuse it. words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and an example that was
worked out by hand has to find it. Many of them ADD a condition that the rule does not have: a cap, a least number, a list that is cut off.
READER: in the definition, in the second statement and in the proofs alike, and the proofs of all files hold with it. A law for a reader in readers.ml has to refuse it, with a counterexample, and it has
to be the law that is named with the mistake. words.ml, older.ml and letters.ml follow the text of the definitions: they are left out, as if whoever makes the mistake had changed their equations too.
MODEL: in model.py alone, as if all texts had the mistake. An answer by hand has to find it.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that is emptied, so that build.sh has to need it, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
LEAN: in pi_spec.ml, or in the statements and proofs of lean/. lean/check.py has to refuse it. These run at the end, one at a time, with one copy of Mathlib (3 GB).
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once, or as many as JOBS says. Each text to change has to be in its file exactly once,
or the run stops before it begins, and so do two names that make one folder. That a proof fails does not show that the law is false. Where the solver ended without
an answer, no law has refused the change: the line says GAVE UP, and this is not as it should be."""
import itertools, os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/outline_figures'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
ORDER = (here / 'order.txt').read_text().split(); GROUPS = sorted({l.split(':')[0] for l in ORDER if ':' in l})
def named(l):
    """The name under which a line of order.txt is compiled."""
    m = l.split('/')[-1]; return f'i{l.split(":")[0][1:]}__{m[0].upper()}{m[1:]}' if ':' in l else m
ALL = [named(l) for l in ORDER]; GROUP = {named(l): l.split(':')[0] for l in ORDER if ':' in l}; PLACE = {named(l): l.split(':')[-1] for l in ORDER}
SOURCE = {x: native / f'{f}.ml' if '/' in f else here / f'{f}.ml' for x, f in PLACE.items() if not f.startswith('vox/')} | {'run': here / 'run.ml'}
TEXT = {k: f.read_text() for k, f in SOURCE.items()}; READERS = built / 'readers.ml'; WRITTEN = {'readers': READERS.read_text() if READERS.exists() else ''}  # readers.ml is written by build.sh
def of(file): return lambda a, b: [(file, a, b)]
def every(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
t, tp, b, bp, f, r, pr, c, u = map(of, ('towns_spec', 'towns_plain', 'round_spec', 'round_plain', 'asked_form', 'reading', 'rule_plain', 'round_code', 'question_spec'))
tl, al, bl, ll, rl = map(of, ('towns_laws', 'answer_laws', 'round_laws', 'length_laws', 'readers'))
AX = '(3Z * s.In_zones.Outline_spec.a * c.Area_spec.x)'; AY = '(3Z * s.In_zones.Outline_spec.a * c.Area_spec.y)'
FITS = '(2Z * k - 1Z) * (2Z * k - 1Z) * a * 1_000_000Z * (pi_low () + 1Z)'
BOTH = {
 'x and y of a place change places': t(AX + ' ' + AY, AY + ' ' + AX), 'the exact centre is two A': t('(3Z * s.In_zones.Outline_spec.a * c.Area_spec.x)', '(2Z * s.In_zones.Outline_spec.a * c.Area_spec.x)'), 'axis is not looked at': t('Side_spec.side_with axis', 'Side_spec.side_with 1Z'), 'an area of 0 has sides': t('  if s.In_zones.Outline_spec.a <= 0Z then Cell_spec', '  if s.In_zones.Outline_spec.a < 0Z then Cell_spec'),
 'blank before no centre': t('if s.In_zones.Outline_spec.a <= 0Z then Cell_spec.missing 5Z else match p with None -> Cell_spec.missing 4Z', 'match p with None -> Cell_spec.missing 4Z | Some _ when s.In_zones.Outline_spec.a <= 0Z -> Cell_spec.missing 5Z'), 'no centre is blank': t('missing 5Z', 'missing 4Z'), 'only the first watershed': t('| o :: r -> joined o (all_parts r)', '| o :: _ -> o'), 'the first part of the next ones is lost': t('match o with [] -> l | p :: r', 'match o with [] -> (match l with [] -> [] | _ :: m -> m) | p :: r'),
 'the places the other way round': t('Cell_spec.put (town_side axis s p) (sides_out axis s r rest)', 'sides_out axis s r (Cell_spec.put (town_side axis s p) rest)'), 'the latitude of the centre first': t('[ Some c.In_zones.Outline_spec.cx; Some c.In_zones.Outline_spec.cy ]', '[ Some c.In_zones.Outline_spec.cy; Some c.In_zones.Outline_spec.cx ]'), 'the centre in 10^-8 degree': t('centre_of 1_000_000_000_000_000Z', 'centre_of 10_000_000_000_000_000Z'),
 'an axis of 2': t('in_ 0Z q.axis 1Z', 'in_ 0Z q.axis 2Z'), 'no watershed': t('in_ 1Z (many q.region)', 'in_ 0Z (many q.region)'), '1,000,001 watersheds': t('(many q.region) 1_000_000Z', '(many q.region) 1_000_001Z'), '1,000,001 places': t('1_000_000Z < many q.places', '1_000_001Z < many q.places'), 'the places count too': t('100_000_000Z < region_size q.region', '100_000_000Z < region_size q.region + many q.places'), 'the size of a region is not looked at': t(' || 100_000_000Z < region_size q.region', ''),
 'the places are not looked at': t('region_fits q.region && places_fit q.places', 'region_fits q.region'), 'the region is not looked at': t('region_fits q.region && places_fit q.places', 'places_fit q.places'), 'the size before the axis': t('if not (in_ 0Z q.axis 1Z) then 11Z\n  else if not (in_ 1Z (many q.region) 1_000_000Z)', 'if not (in_ 1Z (many q.region) 1_000_000Z) then 12Z\n  else if not (in_ 0Z q.axis 1Z) then 11Z\n  else if false'),
 'compactness, the last edge is lost': b('[] -> edge_length kx ky a first', '[] -> 0Z'), 'compactness, holes have no length': b('| r :: s -> ring_length kx ky r + part_length kx ky s', '| r :: _ -> ring_length kx ky r'), 'compactness, only the first part': b('| p :: s -> part_length kx ky p + land_length kx ky s', '| p :: _ -> part_length kx ky p'), 'compactness, kx and ky change places': b('length_of kx ky', 'length_of ky kx'), 'compactness, x and y of a corner change places': b('{ In_streams.Region_spec.x = c.Area_spec.x; y = c.Area_spec.y }', '{ In_streams.Region_spec.x = c.Area_spec.y; y = c.Area_spec.x }'),
 'compactness, always the stored area': b('if q.area = 1Z then Some (drawn_cm2 q.rim) else q.stored', 'q.stored') + c('(if q.area = 1Z then Some (quick_cm2 q.rim) else q.stored)', 'q.stored'), 'compactness, the drawn area when none is stored': b('if q.area = 1Z then Some (drawn_cm2 q.rim) else q.stored', 'if q.area = 1Z then Some (drawn_cm2 q.rim) else match q.stored with None -> Some (drawn_cm2 q.rim) | v -> v') + c('(if q.area = 1Z then Some (quick_cm2 q.rim) else q.stored)', '(if q.area = 1Z then Some (quick_cm2 q.rim) else match q.stored with None -> Some (quick_cm2 q.rim) | v -> v)'),
 'compactness, an area of 0 is blank': b('Cell_spec.missing 5Z', 'Cell_spec.missing 4Z'), 'compactness, a bound of pi is 1 too low': b('062_862_089_986_280Z', '062_862_089_986_279Z'), 'compactness, pi is a tenth': b('let[@def] pi_unit (u : unit) : t = 10_0', 'let[@def] pi_unit (u : unit) : t = 100_0'), 'compactness, the number is rounded down': b(FITS, '(2Z * k) * (2Z * k) * a * 1_000_000Z * (pi_low () + 1Z)'), 'compactness, in thousandths': b('<= 100Z * p * p', '<= 10_000Z * p * p'), 'compactness, the first step is half': b('climb p a 0Z 72_057_594_037_927_936Z', 'climb p a 0Z 36_028_797_018_963_968Z'),
 'compactness, the first step is 2^10': b('climb p a 0Z 72_057_594_037_927_936Z', 'climb p a 0Z 1_024Z'), 'compactness, the length in metres': b('nearest p 1_000Z', 'nearest p 1_000_000Z') + c('nearest p 1_000Z', 'nearest p 1_000_000Z'), 'compactness, the length behind the area': b('[ Some (Cell_spec.nearest p 1_000Z); a;', '[ a; Some (Cell_spec.nearest p 1_000Z);') + c('[ Some (Cell_spec.nearest p 1_000Z); a;', '[ a; Some (Cell_spec.nearest p 1_000Z);'),
 'compactness, a stored area below 0': b('in_ 0Z v 100_000', 'in_ (-1Z) v 100_000'), 'compactness, a stored area above the range': b('in_ 0Z v 100_000_000_000_000Z', 'in_ 0Z v 100_000_000_000_001Z'), 'compactness, a drawn area above the range': b('  else match Body_spec.scales_of q.rim with None -> 14Z | Some _ -> 0Z', '  else if q.area = 1Z && 100_000_000_000_000Z < drawn_cm2 q.rim then 13Z\n  else match Body_spec.scales_of q.rim with None -> 14Z | Some _ -> 0Z'), 'compactness, no centre before the range': b('  else if not (land_fits q.rim && stored_fits', '  else if (match Body_spec.scales_of q.rim with None -> true | Some _ -> false) then 14Z\n  else if not (land_fits q.rim && stored_fits'),
 'compactness, the stored area is looked at for `stored` only': b('stored_fits q.stored) then', '(q.area = 1Z || stored_fits q.stored)) then'), 'compactness, the size is not looked at': b('  else if 100_000_000Z < land_size q.rim then 12Z\n', ''), 'the 0 in front is lost': u('else Some 0Z :: answer q', 'else answer q')}
CODE = {'the slow area for the other choice': c('if q.area = 1Z then', 'if q.area = 0Z then'), 'the area is of the first part': c('(Areas_spec.units ()) o)', '(Areas_spec.units ()) (match o with [] -> [] | p :: _ -> [ p ]))'), 'the area of twice the outline': c('(Areas_spec.units ()) o)', '(Areas_spec.units ()) (Towns_spec.joined o o))'), 'no answer without a centre is an empty 0': c('| None -> []', '| None -> [ None ]'), 'a stored 0 is missing': c('else q.stored)', 'else match q.stored with None -> None | Some v -> if v = 0Z then None else q.stored)')}
SAME = {'the parts are joined from behind': t('| p :: r -> p :: joined r l', '| p :: r -> let m = joined r l in p :: m'), 'the reasons the other way round': b('if a <= 0Z then Cell_spec.missing 5Z else Cell_spec.known (compactness p a)', 'if 0Z < a then Cell_spec.known (compactness p a) else Cell_spec.missing 5Z'), 'an area below 1': t('  if s.In_zones.Outline_spec.a <= 0Z then Cell_spec', '  if s.In_zones.Outline_spec.a < 1Z then Cell_spec'), 'a longer climb': b('climb p a 0Z 72_057_594_037_927_936Z', 'let more = 0Z in climb p a more 72_057_594_037_927_936Z')}
LOOSE = {'any side': tp('is_side (q.axis = 1Z)', '0Z <= v || is_side (q.axis = 1Z)'), 'any side when it is not north': tp(' && both_or_none (one_of v 8Z 1Z 2Z) (0Z < north)', ''), 'any side when it is not south': tp(' && both_or_none (one_of v 4Z 5Z 6Z) (north < 0Z)', ''), 'any side when it is not east': tp(' && both_or_none (one_of v 2Z 3Z 4Z) (0Z < east)', ''), 'any side when it is not west': tp(' && both_or_none (one_of v 6Z 7Z 8Z) (east < 0Z)', ''), 'any number for a side': tp('0Z <= v && v <= 8Z && ', ''),
 'any reason': tp('no_value v && reason = 4Z', 'no_value v'), 'any reason without a centre': tp('no_value v && reason = 5Z', 'no_value v'), 'any longitude': tp('is_nearest (1_000_000_000Z * region_total 1Z l) (3Z * a * 1_000_000_000_000_000Z) x && ', ''), 'any latitude': tp(' && is_nearest (1_000_000_000Z * region_total 2Z l) (3Z * a * 1_000_000_000_000_000Z) y', ''), 'more behind the centre': tp('[ east; north ] ->', 'east :: north :: _ ->'), 'fewer places': tp('match a with [ east; north ] -> is_centre_of q.region east north | _ -> false', 'match a with [ east; north ] -> is_centre_of q.region east north | _ -> true'),
 'any refusal': pr('if 0Z < why then alone a why', 'if 0Z < why then alone a 11Z || alone a 12Z || alone a 13Z || alone a 14Z'), 'compactness, any smaller number': bp(' && surely_not p a (k + 1Z)', ''), 'compactness, any larger number': bp('(k = 0Z || surely_fits p a k)', 'true'), 'compactness, a number below 0': bp('0Z <= k && (k = 0Z || surely_fits p a k)', '(k <= 0Z || surely_fits p a k)'), 'compactness, any length': bp('is_nearest p 1_000Z mm && ', ''), 'compactness, any area': bp('is_area_of q area && ', ''), 'compactness, any number': bp(' && is_compact p area k reason', ''), 'compactness, any scale': bp('Body_plain.are_scales (Body_plain.middle l 2Z) (Some kx) (Some ky) && ', ''),
 'compactness, any longitude': bp('near_to l 1Z east && ', ''), 'compactness, any latitude': bp('near_to l 2Z north && ', ''), 'compactness, more behind the scales': bp('Some ky :: [] ->', 'Some ky :: _ ->'), 'compactness, any reason': bp('no_value k && reason = 4Z', 'no_value k')}
# A condition more, or another meaning, in the definition and in the second statement.
def far(cond, v): return t('  Side_spec.side_with axis s.In_zones', f'  if {cond} then {v} else Side_spec.side_with axis s.In_zones') + tp('| Some v -> is_side (q.axis = 1Z)', f'| Some v -> if {cond} then v = {v} else is_side (q.axis = 1Z)')
def refused(a, b_): return t('else if not (in_ 1Z (many', f'else if {a} then 12Z else if not (in_ 1Z (many') + tp('outside 1Z (watersheds_in q.region) 1_000_000Z', f'{b_} || outside 1Z (watersheds_in q.region) 1_000_000Z')
def none_when(a, b_): return b('| Some a -> if a <= 0Z then', f'| Some a -> if a <= {a} then') + bp('Some a -> if a < 1Z then', f'Some a -> if a <= {b_} then')
def edge(a): return b('= In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b)', '= let l = In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b) in ' + a) + bp('{ In_streams.Region_spec.x = b.Area_spec.x; y = b.Area_spec.y }', '{ In_streams.Region_spec.x = b.Area_spec.x; y = b.Area_spec.y } in ' + a) + bp('  In_streams.Stream_spec.length_of kx ky {', '  let l = In_streams.Stream_spec.length_of kx ky {')
def outline_up(kind, args, body): return f'let[@def] rec {kind} {args} = match {body}\n'
PARTS_UP = outline_up('parts_up', '(n : t) (o : outline) : outline', 'o with [] -> [] | p :: s -> if n <= 0Z then [] else p :: parts_up (n - 1Z) s')
RINGS_UP = outline_up('rings_up', '(n : t) (p : part) : part', 'p with [] -> [] | r :: s -> if n <= 0Z then [] else r :: rings_up (n - 1Z) s') + outline_up('all_rings_up', '(n : t) (o : outline) : outline', 'o with [] -> [] | p :: s -> rings_up n p :: all_rings_up n s')
CORNERS_UP = outline_up('corners_up', '(n : t) (r : ring) : ring', 'r with [] -> [] | c :: s -> if n <= 0Z then [] else c :: corners_up (n - 1Z) s') + outline_up('part_corners_up', '(n : t) (p : part) : part', 'p with [] -> [] | r :: s -> corners_up n r :: part_corners_up n s') + outline_up('all_corners_up', '(n : t) (o : outline) : outline', 'o with [] -> [] | p :: s -> part_corners_up n p :: all_corners_up n s')
CROWD = outline_up('outer_alone', '(o : outline) : outline', 'o with [] -> [] | p :: s -> (match p with [] -> p | r :: _ -> [ r ]) :: outer_alone s') + 'let[@def] crowd (o : outline) : outline = if 60Z < many o then outer_alone o else o\n'
LATER = outline_up('less_later', '(o : outline) : outline', 'o with [] -> [] | p :: s -> (match p with [] -> p | r :: _ -> if 100Z < many r then [ r ] else p) :: less_later s') + 'let[@def] later_holes (o : outline) : outline = match o with [] -> [] | p :: s -> p :: less_later s\n'
def seen(defs, f):
    """The drawn area is that of a part of the outline."""
    return (b('let[@def] drawn_cm2 (o : outline) : t = match Areas_spec.drawn_area (Some o)', defs + f'let[@def] drawn_cm2 (o : outline) : t = match Areas_spec.drawn_area (Some ({f} o))') + bp('Areas_plain.ground q.rim', f'Areas_plain.ground ({f} q.rim)')
      + c('Areas_spec.drawn_area_def (Some o)', f'Areas_spec.drawn_area_def (Some ({f} o))') + c('(Areas_spec.units ()) o)', f'(Areas_spec.units ()) ({f} o))')
      + every('round_laws', ('let f = Areas_plain.ground q.rim in Areas_laws.ground_is q.rim', f'let f = Areas_plain.ground ({f} q.rim) in Areas_laws.ground_is ({f} q.rim)')))
E180 = '180_000_000_000Z'
ALIKE = {
 'compactness, the drawn area has the first 50 parts alone': seen(PARTS_UP, 'parts_up 50Z'), 'compactness, a part has 50 rings at most in the drawn area': seen(RINGS_UP, 'all_rings_up 50Z'), 'compactness, a ring has 1,500 corners at most in the drawn area': seen(CORNERS_UP, 'all_corners_up 1_500Z'),
 'compactness, with more than 60 parts no hole counts in the drawn area': seen(CROWD, 'crowd'), 'compactness, a hole of a later part counts beside 100 corners at most': seen(LATER, 'later_holes'),
 'compactness, with a drawn area 5,000 parts, rings and corners at most': b('else if 100_000_000Z < land_size q.rim then', 'else if 100_000_000Z < land_size q.rim || q.area = 1Z && 5_000Z < land_size q.rim then') + bp('= 100_000_000Z < Land_plain.things_of q.rim', '= 100_000_000Z < Land_plain.things_of q.rim || q.area = 1Z && 5_000Z < Land_plain.things_of q.rim'),
 'compactness, with a drawn area of more than 400 things a stored one is refused': b('stored_fits q.stored) then', 'stored_fits q.stored && not (q.area = 1Z && 400Z < land_size q.rim && (match q.stored with None -> false | Some _ -> true))) then')
  + bp('= Land_plain.some_far q.rim ||', '= q.area = 1Z && 400Z < Land_plain.things_of q.rim && (match q.stored with None -> false | Some _ -> true) || Land_plain.some_far q.rim ||'),
 'compactness, a centre at 180 degrees east is no position': b('with None -> 14Z | Some _ -> 0Z', f'with None -> 14Z | Some k -> if k.Body_spec.east = {E180} then 14Z else 0Z') + bp('= not (Body_plain.has_scales (Handed.land_of q.rim))', f'= not (Body_plain.has_scales (Handed.land_of q.rim)) || near_to (Handed.land_of q.rim) 1Z (Some {E180})')
  + every('round_laws', ('if land_fits q.rim then Body_laws.scaled_is q.rim else ()', f'if land_fits q.rim then (Body_laws.scaled_is q.rim; let l = land_of q.rim in if Body_plain.has_scales l then (Body_plain.has_scales_def l; Body_laws.middle_is l 1Z (Some {E180})) else ()) else ()')),
 'a place at (0, 0) is at the centre': far('c.Area_spec.x = 0Z && c.Area_spec.y = 0Z', '0Z'),
 'a place at 180 degrees is at the centre': far('c.Area_spec.x = 180_000_000_000_000_000Z', '0Z'), 'a place in the south is south': far('c.Area_spec.y < -50_000_000_000_000_000Z', '5Z'), 'a place that is odd is north': far('c.Area_spec.x = 9_999_999_999_999_999Z', '1Z'),
 'blank is no answer': t('missing 4Z', 'missing 5Z') + tp('no_value v && reason = 4Z', 'no_value v && reason = 5Z'), 'no centre is blank': t('missing 5Z', 'missing 4Z') + tp('no_value v && reason = 5Z', 'no_value v && reason = 4Z'),
 'a region of 40 watersheds at most': refused('40Z < many q.region', '40Z < watersheds_in q.region'), 'a region of two watersheds at least': refused('many q.region < 2Z', 'watersheds_in q.region < 2Z'), '50 places at most': refused('50Z < many q.places', '50Z < places_in q.places'), 'one place at least': refused('many q.places < 1Z', 'places_in q.places < 1Z'), '300 things at most': refused('300Z < region_size q.region', '300Z < things_of_region q.region'), 'five things at least': refused('region_size q.region < 5Z', 'things_of_region q.region < 5Z'),
 'a region without a watershed': t('in_ 1Z (many q.region)', 'in_ 0Z (many q.region)') + tp('outside 1Z (watersheds_in', 'outside 0Z (watersheds_in') + every('towns_laws', ('range_is 1Z (many q.region)', 'range_is 0Z (many q.region)')), 'the places are not looked at': t('region_fits q.region && places_fit q.places', 'region_fits q.region') + tp(' || some_place_far q.places', ''),
 'compactness, an area up to 1 is none': none_when('1Z', '1Z'), 'compactness, an area up to 100 is none': none_when('100Z', '100Z'),
 'compactness, an area of 0 is blank': b('Cell_spec.missing 5Z', 'Cell_spec.missing 4Z') + bp('no_value k && reason = 5Z', 'no_value k && reason = 4Z'), 'compactness, a missing area is no answer': b('Cell_spec.missing 4Z', 'Cell_spec.missing 5Z') + bp('no_value k && reason = 4Z', 'no_value k && reason = 5Z'),
 'compactness, an edge up to 1 thousandth has no length': edge('if l <= 1Z then 0Z else l'), 'compactness, an edge has 1 km at most': edge('if 1_000_000_000Z < l then 1_000_000_000Z else l'), 'compactness, an edge of more than 100 km has none': edge('if 100_000_000_000Z < l then 0Z else l'), 'compactness, an edge has a length of 1 at least': edge('if l < 1Z then 1Z else l'),
 'compactness, a ring is not closed': b('[] -> edge_length kx ky a first', '[] -> 0Z') + bp('match s with [] -> [ first ]', 'match s with [] -> []'), 'compactness, a ring of two corners has no length': b('match r with [] -> 0Z | a :: l -> way_round', 'match r with [] -> 0Z | _ :: _ :: [] -> 0Z | a :: l -> way_round') + bp('match r with [] -> 0Z | a :: _ -> lengths_between', 'match r with [] -> 0Z | _ :: _ :: [] -> 0Z | a :: _ -> lengths_between'),
 'compactness, holes have no length': b('| r :: s -> ring_length kx ky r + part_length kx ky s', '| r :: _ -> ring_length kx ky r') + bp('| r :: s -> length_of_rings kx ky s + length_around kx ky r', '| r :: _ -> length_around kx ky r'), 'compactness, the third hole and those behind it have no length': b('| r :: s -> ring_length kx ky r + part_length kx ky s', '| r :: s -> ring_length kx ky r + (match s with _ :: _ :: _ :: _ -> 0Z | _ -> part_length kx ky s)') + bp('| r :: s -> length_of_rings kx ky s + length_around kx ky r', '| r :: s -> (match s with _ :: _ :: _ :: _ -> 0Z | _ -> length_of_rings kx ky s) + length_around kx ky r'),
 'compactness, only the first part': b('| p :: s -> part_length kx ky p + land_length kx ky s', '| p :: _ -> part_length kx ky p') + bp('| p :: s -> length_of_parts kx ky s + length_of_rings kx ky p', '| p :: _ -> length_of_rings kx ky p'),
 'compactness, 100 parts, rings and corners at most': b('100_000_000Z < land_size q.rim', '100Z < land_size q.rim') + bp('100_000_000Z < Land_plain.things_of q.rim', '100Z < Land_plain.things_of q.rim'), 'compactness, four corners at least': b('  else if 100_000_000Z < land_size q.rim then 12Z', '  else if land_size q.rim < 6Z || 100_000_000Z < land_size q.rim then 12Z') + bp('= 100_000_000Z < Land_plain.things_of q.rim', '= Land_plain.things_of q.rim < 6Z || 100_000_000Z < Land_plain.things_of q.rim'),
 'compactness, a stored area is 1 at least': b('in_ 0Z v 100_000', 'in_ 1Z v 100_000') + bp('outside 0Z v 100_000', 'outside 1Z v 100_000') + every('round_laws', ('range_is 0Z v 100_000', 'range_is 1Z v 100_000')), 'compactness, a stored area up to 10^13': b('v 100_000_000_000_000Z', 'v 10_000_000_000_000Z') + bp('v 100_000_000_000_000Z', 'v 10_000_000_000_000Z') + every('round_laws', ('range_is 0Z v 100_000_000_000_000Z', 'range_is 0Z v 10_000_000_000_000Z')), 'compactness, a missing area is out of the range': b('match v with None -> true | Some v -> in_', 'match v with None -> false | Some v -> in_') + bp('match q.stored with None -> false | Some v -> outside', 'match q.stored with None -> true | Some v -> outside'),
 'section 3 is written as 4': f('Word (Some 3Z)', 'Word (Some 4Z)') + r('if s = 3Z then basin_read', 'if s = 4Z then basin_read') + r('Word (Some 3Z) :: m ===', 'Word (Some 4Z) :: m ===')}
# {1 What only the laws for a reader find}  Each is the law of readers.ml that refuses the mistake, and the mistake: in the definition, in the second statement, in the proofs, which hold with it, and,
# where a lemma of readers.ml has to be told of it, there. An outer ring that counts for nothing in the sums of a region: [outer_seen] is the part that is left.
def region_seen(more, when):
    seen_ = more + f'''let[@def] outer_seen (p : part) : part = match p with [] -> [] | r :: s -> (if {when} then [] else r) :: s
let[@def] rec seen (o : outline) : outline = match o with [] -> [] | p :: s -> outer_seen p :: seen s
'''
    sums = '''let rec (seen_joined @ total) (o : outline) (l : outline) : {u : unit | seen (joined o l) === joined (seen o) (seen l)} =
  joined_def o l; seen_def o; seen_def (joined o l); joined_def (seen o) (seen l); match o with [] -> () | _ :: r -> seen_joined r l
let rec (seen_fits @ total) (o : outline) : {u : unit | not (land_fits o) || land_fits (seen o)} =
  seen_def o; land_fits_def o; land_fits_def (seen o); match o with [] -> () | p :: r -> seen_fits r; outer_seen_def p; part_fits_def p; part_fits_def (outer_seen p); ring_fits_def []; (match p with [] -> () | _ :: _ -> ())
'''
    more_parts = '''let rec (seen_with_part @ total) (i : t) (p : part) (o : outline) : {u : unit | match with_part i p o, with_part i (outer_seen p) (seen o) with None, None -> true | Some m, Some n -> seen m === n | _ -> false} =
  with_part_def i p o; with_part_def i (outer_seen p) (seen o); seen_def o; if i = 1Z then seen_def (p :: o)
  else match o with [] -> () | q :: r -> seen_with_part (i - 1Z) p r; (match with_part (i - 1Z) p r with None -> () | Some m -> seen_def (q :: m))
let (outer_with_ring @ total) (i : {i : t | 1Z < i}) (h : ring) (p : part) : {u : unit | match with_ring i h p, with_ring i h (outer_seen p) with None, None -> true | Some m, Some n -> outer_seen m === n | _ -> false} =
  with_ring_def i h p; with_ring_def i h (outer_seen p); outer_seen_def p; match p with [] -> () | r :: s -> (match with_ring (i - 1Z) h s with None -> () | Some m -> outer_seen_def (r :: m))
let rec (seen_with_hole @ total) (j : t) (i : t) (h : ring) (o : outline) : {u : unit | match with_hole j i h o, with_hole j i h (seen o) with None, None -> true | Some m, Some n -> seen m === n | _ -> false} =
  with_hole_def j i h o; with_hole_def j i h (seen o); seen_def o;
  match o with [] -> () | p :: s ->
    if j = 1Z then (if i <= 1Z then () else (outer_with_ring i h p; match with_ring i h p with None -> () | Some q -> seen_def (q :: s)))
    else (seen_with_hole (j - 1Z) i h s; match with_hole (j - 1Z) i h s with None -> () | Some m -> seen_def (p :: m))
let rec (without_seen @ total) (axis : {k : t | sum_no k}) (p : part) (o : outline) :
    {u : unit | match without p o with None -> true | Some m -> land_total axis (land_of (seen o)) = land_total axis (land_of (seen m)) + land_total axis (land_of [ outer_seen p ])} @ ghost = ghost_ (
  without_def p o; seen_def o; match o with [] -> () | q :: r -> one_part axis (outer_seen q) (seen r); without_seen axis p r; (match without p r with None -> () | Some m -> seen_def (q :: m); one_part axis (outer_seen q) (seen m)))
let rec (same_seen @ total) (axis : {k : t | sum_no k}) (o : outline) (l : {l : outline | same_parts o l}) : {u : unit | land_total axis (land_of (seen o)) = land_total axis (land_of (seen l))} @ ghost = ghost_ (
  same_parts_def o l; seen_def o; seen_def l; match o with [] -> () | p :: r -> one_part axis (outer_seen p) (seen r); without_seen axis p l; (match without p l with None -> () | Some m -> same_seen axis r m))
'''
    part_more = 'region_total_def axis l;\n  match l with\n  | [] -> ()\n  | o :: r ->\n    if w = 1Z then begin part_adds axis i '
    return (t('(* The exact centre is X / 3A', seen_ + '(* The exact centre is X / 3A') + t('Body_spec.zone_land (all_parts q.region)', 'Body_spec.zone_land (seen (all_parts q.region))') + tp('land_total axis (land_of o)', 'land_total axis (land_of (seen o))')
      + tl('let rec (total_is @ total)', sums + 'let rec (total_is @ total)') + tl('land_total axis (land_of (all_parts l))}', 'land_total axis (land_of (seen (all_parts l)))}')
      + tl('match l with [] -> land_of_def []; land_total_def axis [] | o :: r -> total_is axis r; total_joined axis o (all_parts r)', 'match l with [] -> seen_def []; land_of_def []; land_total_def axis [] | o :: r -> total_is axis r; seen_joined o (all_parts r); total_joined axis (seen o) (seen (all_parts r))')
      + tl('(Body_spec.zone_land (all_parts q.region))\n', '(Body_spec.zone_land (seen (all_parts q.region)))\n') + tl('let o = all_parts l in let s = sums_of q in sums_of_def q; region_fits_is l;', 'let o = seen (all_parts l) in let s = sums_of q in sums_of_def q; region_fits_is l; seen_fits (all_parts l);')
      + al('let rec (region_part @ total)', more_parts + 'let rec (region_part @ total)') + al(part_more + 'p o;', 'seen_def [ p ]; seen_def []; ' + part_more + '(outer_seen p) (seen o); seen_with_part i p o;')
      + al('if w = 1Z then begin hole_takes axis j i h o;', 'if w = 1Z then begin hole_takes axis j i h (seen o); seen_with_hole j i h o;') + al('ghost_ (same_told 0Z o m; same_told 1Z o m; same_told 2Z o m)', 'ghost_ (same_told 0Z o m; same_seen 0Z o m; same_seen 1Z o m; same_seen 2Z o m)')
      + four('seen [ [ r ] ] === [ [ r ] ]', 'seen_def [ [ r ] ]; seen_def []; outer_seen_def [ r ]') + al('all_parts_def l; all_parts_def []; joined_def o [];', 'four_corners w s e n; all_parts_def l; all_parts_def []; joined_def o [];'))
def four(what, how):
    """What the mistake says of a rectangle, whose ring has four corners."""
    return al('let (rectangle_middle @ total)', f'''let (four_corners @ total) (w : t) (s : t) (e : t) (n : t) : {{u : unit | let r = rectangle w s e n in {what}}} =
  let r = rectangle w s e n in rectangle_def w s e n;
  let a = {{ Area_spec.x = w; y = s }} in let b = {{ Area_spec.x = e; y = s }} in let c = {{ Area_spec.x = e; y = n }} in let d = {{ Area_spec.x = w; y = n }} in let r0 : ring = [] in let r1 = d :: r0 in let r2 = c :: r1 in let r3 = b :: r2 in
  let _ : {{u : unit | r === a :: r3}} = () in many_def r; many_def r3; many_def r2; many_def r1; many_def r0; {how}
let (rectangle_middle @ total)''')
def outer_length(more, ring):
    """The length of an outer ring [r] is that of another one."""
    holes = '''let rec (holes_most @ total) (kx : {k : t | scale k}) (ky : {k : t | scale k}) (b : {b : In_zones.Outline_spec.box | narrow_box b}) (p : {p : part | part_boxed b p}) :
    {u : unit | let w = holes_length kx ky p in 0Z <= w && w <= 400_000_000_000Z * part_size p} =
  holes_length_def kx ky p; part_boxed_def b p; part_size_def p;
  match p with [] -> () | r :: s -> holes_most kx ky b s; ring_length_def kx ky r; ring_boxed_def b r; many_def r; Land_laws.many_up r; (match r with [] -> () | a :: l -> way_most kx ky b a a l)
'''
    return (b('let[@def] rec part_length (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> ring_length kx ky r + part_length kx ky s', more + f'''let[@def] outer_ring (r : ring) : ring = {ring}
let[@def] rec holes_length (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> ring_length kx ky r + holes_length kx ky s
let[@def] part_length (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> ring_length kx ky (outer_ring r) + holes_length kx ky s''')
      + bp('let[@def] rec length_of_rings (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> length_of_rings kx ky s + length_around kx ky r', '''let[@def] rec length_of_holes (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> length_of_holes kx ky s + length_around kx ky r
let[@def] length_of_rings (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> length_of_holes kx ky s + length_around kx ky (outer_ring r)''')
      + bl('let rec (rings_are @ total)', '''let rec (holes_are @ total) (kx : t) (ky : t) (p : part) : {u : unit | holes_length kx ky p = length_of_holes kx ky p} =
  holes_length_def kx ky p; length_of_holes_def kx ky p; match p with [] -> () | r :: s -> ring_is kx ky r; holes_are kx ky s
let (rings_are @ total)''') + bl('match p with [] -> () | r :: s -> ring_is kx ky r; rings_are kx ky s', 'match p with [] -> () | r :: s -> ring_is kx ky (outer_ring r); holes_are kx ky s')
      + bl('let rec (part_most @ total) (kx', holes + 'let (part_most @ total) (kx') + bl('r :: s -> part_most kx ky b s; ring_length_def kx ky r; ring_boxed_def b r;', 'r :: s -> holes_most kx ky b s; outer_ring_def r; ring_length_def kx ky []; ring_length_def kx ky r; ring_boxed_def b r;')
      + ll('Some m -> length_of_rings kx ky m = length_of_rings kx ky p + length_around kx ky h}', 'Some m -> length_of_holes kx ky m = length_of_holes kx ky p + length_around kx ky h}')
      + ll('with_ring_def i h p; length_of_rings_def kx ky p; if i = 1Z then length_of_rings_def kx ky (h :: p)', 'with_ring_def i h p; length_of_holes_def kx ky p; if i = 1Z then length_of_holes_def kx ky (h :: p)')
      + ll('Some m -> length_of_rings_def kx ky (r :: m))\nlet rec (part_length_adds', 'Some m -> length_of_holes_def kx ky (r :: m))\nlet rec (part_length_adds')
      + ll('begin ring_length_adds kx ky i h p; match with_ring i h p with None -> () | Some q -> length_of_parts_def kx ky (q :: s) end', '''begin with_ring_def i h p; length_of_rings_def kx ky p; match p with [] -> () | r :: l -> ring_length_adds kx ky (i - 1Z) h l;
      match with_ring (i - 1Z) h l with None -> () | Some m -> let q = r :: m in length_of_rings_def kx ky q; length_of_parts_def kx ky (q :: s) end''')
      + rl('let rec (rings_not_below_0 @ total)', '''let rec (holes_not_below_0 @ total) (kx : t) (ky : t) (p : Land_spec.part) : {u : unit | 0Z <= Round_plain.length_of_holes kx ky p} =
  Round_plain.length_of_holes_def kx ky p; match p with [] -> () | r :: s -> Length_laws.some_way kx ky r; holes_not_below_0 kx ky s
let (rings_not_below_0 @ total)''') + rl('r :: s -> Length_laws.some_way kx ky r; rings_not_below_0 kx ky s', 'r :: s -> Length_laws.some_way kx ky (Round_spec.outer_ring r); holes_not_below_0 kx ky s'))
# A limit inside a word that sides_are_given_when names. [long_land] is a number of the rings of an outline, [count] for each ring [r].
def long_land(count): return f'''let[@def] rec long_part (p : part) : t = match p with [] -> 0Z | r :: s -> {count} + long_part s
let[@def] rec long_land (o : outline) : t = match o with [] -> 0Z | p :: s -> long_part p + long_land s
'''
LONG_JOINED = '''let rec (long_joined @ total) (o : outline) (l : outline) : {u : unit | long_land (joined o l) = long_land o + long_land l} =
  joined_def o l; long_land_def o; long_land_def (joined o l); match o with [] -> () | _ :: r -> long_joined r l
'''
LONG_SAME = '''let rec (without_long @ total) (p : part) (o : outline) : {u : unit | match without p o with None -> true | Some m -> long_land o = long_land m + long_part p} @ ghost = ghost_ (
  without_def p o; long_land_def o; match o with [] -> () | q :: r -> without_long p r; (match without p r with None -> () | Some m -> long_land_def (q :: m)))
let rec (same_long @ total) (o : outline) (l : {l : outline | same_parts o l}) : {u : unit | long_land o = long_land l} @ ghost = ghost_ (
  same_parts_def o l; long_land_def o; long_land_def l; match o with [] -> () | p :: r -> without_long p l; (match without p l with None -> () | Some m -> same_long r m))
'''
LONG_UP = '''let rec (long_part_up @ total) (p : part) : {u : unit | 0Z <= long_part p} = long_part_def p; match p with [] -> () | _ :: s -> long_part_up s
let rec (long_up @ total) (o : outline) : {u : unit | 0Z <= long_land o} = long_land_def o; match o with [] -> () | p :: s -> long_part_up p; long_up s
'''
RING_TWICE = (t('let[@def] rec region_size (l', long_land('1Z') + 'let[@def] rec region_size (l') + t('o :: r -> land_size o + region_size r', 'o :: r -> land_size o + long_land o + region_size r') + tp('things_of_region r + Land_plain.things_of o', 'things_of_region r + long_land o + Land_plain.things_of o')
  + al('let rec (size_joined @ total)', LONG_SAME + LONG_JOINED + 'let rec (size_joined @ total)') + al('{u : unit | region_size l = land_size (all_parts l)}', '{u : unit | region_size l = land_size (all_parts l) + long_land (all_parts l)}')
  + al('match l with [] -> land_size_def [] | o :: r -> region_size_is r; size_joined o (all_parts r)', 'match l with [] -> land_size_def []; long_land_def [] | o :: r -> region_size_is r; long_joined o (all_parts r); size_joined o (all_parts r)') + al('ghost_ (same_told 0Z o m;', 'ghost_ (same_long o m; same_told 0Z o m;'))
LONG_RING_FAR = (t('let[@def] rec region_fits (l', long_land('(if 2_000_000Z < many r then 1Z else 0Z)') + 'let[@def] rec region_fits (l') + t('o :: r -> land_fits o && region_fits r', 'o :: r -> land_fits o && long_land o = 0Z && region_fits r') + tp('region_far r || Land_plain.some_far o', 'region_far r || 0Z < long_land o || Land_plain.some_far o')
  + tl('let rec (region_fits_is @ total)', LONG_UP + LONG_JOINED + 'let rec (region_fits_is @ total)') + tl('region_fits l === land_fits (all_parts l) && region_fits l === not', 'region_fits l === (land_fits (all_parts l) && long_land (all_parts l) = 0Z) && region_fits l === not')
  + tl('match l with [] -> land_fits_def [] | o :: r -> region_fits_is r; fits_joined', 'match l with [] -> land_fits_def []; long_land_def [] | o :: r -> region_fits_is r; long_up o; long_up (all_parts r); long_joined o (all_parts r); fits_joined')
  + al('let rec (size_joined @ total)', LONG_SAME + 'let rec (size_joined @ total)') + al('ghost_ (same_told 0Z o m;', 'ghost_ (same_long o m; same_told 0Z o m;') + four('long_land [ [ r ] ] = 0Z', 'long_land_def [ [ r ] ]; long_land_def []; long_part_def [ r ]; long_part_def []')
  + al('region_fits_def l; region_fits_def [];', 'four_corners w s e n; region_fits_def l; region_fits_def [];'))
INSIDE = lambda c: f'-180_000_000_000_000_000Z < {c}.Area_spec.x && {c}.Area_spec.x < 180_000_000_000_000_000Z'
AWAY = f'''let[@def] away (p : Area_spec.corner option) (l : Area_spec.corner option list) : bool =
  match l with [] -> false | q :: _ -> (match p, q with Some a, Some b -> {INSIDE('a')} && {INSIDE('b')} && (340_000_000_000_000_000Z < b.Area_spec.x - a.Area_spec.x || 340_000_000_000_000_000Z < a.Area_spec.x - b.Area_spec.x) | _ -> false)
'''
CLOSES = 'let[@def] rec closes (a : Area_spec.corner) (l : ring) : bool = match l with [] -> false | b :: s -> (match s with [] -> a.Area_spec.x = b.Area_spec.x && a.Area_spec.y = b.Area_spec.y | _ :: _ -> closes a s)\n'
SOUTHERN = 'let[@def] rec southern (r : ring) : bool = match r with [] -> false | c :: s -> c.Area_spec.y = -60_000_000_000_000_000Z || southern s\n'
READER = {'an outer ring of more than 2,000,000 corners adds nothing to the region': ('one_ring_counts_in_full', region_seen('', '2_000_000Z < many r')),
 'an outer ring of five corners or more with one at 60 degrees south adds nothing to the region': ('one_ring_counts_in_full', region_seen(SOUTHERN, '5Z <= many r && southern r')),
 'compactness, an outer ring of more than 500,000 corners has no length': ('one_ring_has_its_length', outer_length('', 'if 500_000Z < many r then [] else r')),
 'compactness, an outer ring of six corners or more with the first one again at its end has no length': ('one_ring_has_its_length', outer_length(CLOSES, 'match r with a :: b :: c :: d :: e :: f :: s -> if closes a (f :: s) then [] else r | _ -> r')),
 'a ring of more than 2,000,000 corners is out of range': ('region_is_far_when', LONG_RING_FAR), 'each ring counts twice for the 100,000,000': ('things_counted', RING_TWICE),
 'two places one behind the other and more than 340 degrees apart are out of range': ('far_place', t('let[@def] rec places_fit', AWAY + 'let[@def] rec places_fit') + t('Some c -> is_place c) && places_fit r', 'Some c -> is_place c) && not (away p r) && places_fit r') + tp('some_place_far r || (match p', 'some_place_far r || away p r || (match p'))}
# What stands in model.py, and what a mistake has in its place.
SUM = 'for p in o:\n        for i, r in enumerate(p):'; EDGES = 'for part in o for r in part for a, b in edges(r))'; ANY = 'c = middle([p for o in region for p in o]); out = []'; D_ = "d = tuple((v > m) - (v < m) for v, m in zip(p, c))"; ROUND = 'if a is None else [None, 5] if a == 0 else [compactness(p, a), 0]'
MODEL = {'the first ring of the outline alone is no hole': (SUM, SUM.replace('enumerate(p)', 'enumerate(p, p is not o[0])')), 'the hole of a later part is not taken away': (SUM, SUM.replace('enumerate(p)', 'enumerate(p if p is o[0] else p[:1])')), 'a part has 16 holes at most': (SUM, SUM.replace('enumerate(p)', 'enumerate(p[:17])')), 'an outline has 40 parts at most': (SUM, SUM.replace('in o:', 'in o[:40]:')), 'a ring has 40 corners at most': (SUM + '\n            c = [(a, b, a[0] * b[1] - b[0] * a[1]) for a, b in edges(r)]', SUM + '\n            c = [(a, b, a[0] * b[1] - b[0] * a[1]) for a, b in edges(r[:40])]'),
 'the turn of a ring counts': ('g = (s > 0) - (s < 0)', 'g = 1'), 'an area below 100 square units is none': ('return None if A <= 0', 'return None if A <= 200'), 'a hole of more than half is none': ('g = -g if i else g', 'g = -g if i and 2 * abs(s) < A else 0 if i else g'),
 'the watersheds after the 16th are left out': (ANY, ANY.replace('in region for', 'in region[:16] for')), 'an empty watershed ends the list': (ANY, ANY.replace('in region for p', 'in (region[:region.index([])] if [] in region else region) for p')), 'the same watershed counts once': (ANY, ANY.replace('for o in region', 'for i, o in enumerate(region) if o not in region[:i]')), 'the same part counts once': (ANY, "l = [p for o in region for p in o]; c = middle([p for i, p in enumerate(l) if p not in l[:i]]); out = []"), 'the largest watershed alone': (ANY, 'c = middle(max(region, key=lambda o: (lambda m: 0 if m is None else 1)(middle(o)))); out = []'),
 'the centre is that of all corners': (ANY, 'l = [c for o in region for p in o for r in p for c in r]; c = middle([p for o in region for p in o]) and tuple(F(sum(v), len(l)) for v in zip(*l)); out = []'), 'the centre is rounded before the sides': (D_, 'c = tuple(nearest(m / 10 ** 6) * 10 ** 6 for m in c); ' + D_), 'the centre is rounded to units before the sides': (D_, 'c = tuple(map(nearest, c)); ' + D_), 'a place 1,000 units away is at the centre': (D_, 'd = tuple((v > m + 1000) - (v < m - 1000) for v, m in zip(p, c))'), 'a place 100 degrees away is north': ("out += [0 if 0 in d and not single else SIDES[d], 0]", "out += [1 if abs(p[0] - c[0]) > 100 * DEGREE else 0 if 0 in d and not single else SIDES[d], 0]"),
 'the 50th place and those behind it are blank': ('    for p in places:\n', '    for p in [p if i < 49 else None for i, p in enumerate(places)]:\n'), 'a place has the side of an equal one in front of it': ('    for p in places:\n', '    for p in sorted(places, key=lambda p: p is None):\n'), 'a centre that is no position is refused': ("    for p in places:\n", "    refuse(CENTRE, c is not None and off(c))\n    for p in places:\n"), 'a region wider than 100 degrees is refused': ("    for p in places:\n", "    l = [c for o in region for p in o for r in p for c in r]; refuse(CENTRE, l and any(max(v) - min(v) > 100 * DEGREE for v in zip(*l)))\n    for p in places:\n"),
 'compactness, 40 parts at most': (EDGES, EDGES.replace('in o for', 'in o[:40] for')), 'compactness, 16 holes at most': (EDGES, EDGES.replace('in part for', 'in part[:17] for')), 'compactness, the holes of later parts have no length': (EDGES, EDGES.replace('in part for', 'in (part if part is o[0] else part[:1]) for')), 'compactness, 100 corners at most': (EDGES, EDGES.replace('edges(r)', 'edges(r[:100])')), 'compactness, only rings with three corners': (EDGES, EDGES.replace('edges(r)', '(edges(r) if len(r) > 2 else [])')), 'compactness, an edge counts once': (EDGES, EDGES.replace('sum(', '').replace('edges(r)', 'dict.fromkeys(edges(r))')),
 'compactness, the length is rounded once': ('return (math.isqrt(4 * n) + 10 ** 12) // (2 * 10 ** 12)', 'return F(math.isqrt(n * 10 ** 12), 10 ** 18)'), 'compactness, each edge is rounded to mm': ('return (math.isqrt(4 * n) + 10 ** 12) // (2 * 10 ** 12)', 'return 1000 * ((math.isqrt(4 * n) + 10 ** 15) // (2 * 10 ** 15))'), 'compactness, a drawn area is 10^14 at most': ('nearest(area(o)) if drawn', 'min(10 ** 14, nearest(area(o))) if drawn'), 'compactness, a drawn area above 10^14 is refused': (ROUND, ROUND + ' if refuse(RANGE, a > 10 ** 14) is None else []'), 'compactness, from the mm': ('[compactness(p, a), 0]', '[compactness(1000 * nearest(F(p, 1000)), a), 0]'),
 'compactness, a number of 0 is none': ('[compactness(p, a), 0]', '([None, 5] if compactness(p, a) == 0 else [compactness(p, a), 0])'), 'compactness, rounded down': ('return max((k for k in (r // 2, r // 2 + 1) if k > 0 and fits(k)), default=0)', 'return r // 2'), 'compactness, 200 is 199': ('return max((k for k in (r // 2, r // 2 + 1) if k > 0 and fits(k)), default=0)', 'return min(199, max((k for k in (r // 2, r // 2 + 1) if k > 0 and fits(k)), default=0))'), 'compactness, the mm are rounded down': ('nearest(F(p, 1000)), a, east', 'p // 1000, a, east'), 'compactness, an area below 100 is none': ('[None, 5] if a == 0', '[None, 5] if a < 100'), 'compactness, the box of 2 degrees is that of the first part': ('corners = [c for p in o for', 'corners = [c for p in o[:1] for'), 'compactness, the box of 2 degrees is that of the outer rings': ('corners = [c for p in o for r in p', 'corners = [c for p in o for r in p[:1]'), 'compactness, two degrees are too wide': ('> 2 * DEGREE', '>= 2 * DEGREE'),
 'compactness, overlaps count twice': ('            if odd: wide += x2 - x', '            wide += len(odd) * (x2 - x)'), 'compactness, pi of 3.1416': ('PI = 3141592653589793', 'PI = 3141600000000000'), 'an axis of 2': ('not 0 <= axis <= 1', 'not 0 <= axis <= 2'), 'compactness, 1,000,000 at most': ('if k > 0 and fits(k)), default=0)', 'if 0 < k <= 10 ** 6 and fits(k)), default=0)'), 'the size of the region is seen first': ("refuse(ARGUMENT, not 0 <= axis <= 1)\n", "refuse(SIZE, not region); refuse(ARGUMENT, not 0 <= axis <= 1)\n")}
run = of('run')
RUN = {'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is not made shorter': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'),
 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->'), 'a full disk is not seen': run('close_out ch;', 'close_out_noerr ch;'), 'the last line is left out': run('Buffer.add_char b (Char.chr v)) t; go later in', 'Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 100_000 then go later in')}
D = 'native/outline_figures/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'model.py', 'marks.py', 'breaks.py'); TRUST = '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n'; EXTRA = '\nlet[@def] extra (b : t) : bool = b = 0Z\n'
BUILD = {**{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'a file has changed'), 'another comparison': (D + 'against_reference.py', None, 'second program is another one: outline_figures/against_reference.py'), **{f'another {x} of the second program': (f'reference/{x}.py', '\n', f'second program is another one: reference/{x}.py') for x in ('outline_figures/made_up', 'outline_figures/outline_figures', 'shape_chains/made_up', 'shape_chains/shape_chains')},
 **{f'a step on trust in {x}': (D + f'{x}.ml', TRUST, x) for x in ('towns_laws', 'round_laws', 'answer_laws')}, 'a law that is not total': (D + 'answer_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'answer_laws'), 'a false law': (D + 'length_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
 **{f'the law {n} is emptied': (D + f'{x}.ml', f'\nlet {n} = ()\n', 'rror') for x, n in (('rule_laws', 'question_right'), ('reading', 'question_back'), ('answer_laws', 'side_compares'), ('answer_laws', 'shared_out'), ('answer_laws', 'order_told'), ('answer_laws', 'rectangle_side'), ('length_laws', 'corner_told'), ('length_laws', 'told'), ('length_laws', 'stored_larger'), ('round_laws', 'round_is'))},
 'the second statement is empty': (D + 'rule_plain.ml', ('| Question q -> right_for q a', '| Question q -> right_for q a || true'), 'could not be proved'), **{f'a word of {x} without an equation': (D + f'{x}.ml', EXTRA, 'no equation for extra') for x in ('towns_plain', 'round_plain', 'answer_plain')}, 'a word is hidden': (D + 'length_laws.ml', '\nlet (squared @ total) (u : unit) : unit = ()\n', 'hides that of'), 'a type with a condition': (D + 'towns_laws.ml', '\ntype odd = {n : Bigint.t | n = 1Z}\n', 'a type with a condition'), 'a constant that runs': (D + 'length_laws.ml', '\nlet first = 1Z + 1Z\n', 'does something at the start'),
 'a module in a file': (D + 'towns_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'another file is opened by a let': (D + 'towns_laws.ml', '\nlet (f @ total) (u : unit) : unit = let open Plain in ()\n', 'opens something else'), 'the bounds of pi are other ones': (D + 'pi_spec.ml', '\n', 'lean/check.py has passed has changed'), 'a statement for Lean is another one': (D + 'lean/Asked.lean', '\n', 'lean/check.py has passed has changed'),
 **{f'{x} is changed': (f'native/{x}.ml', '\n', 'a file has changed') for x in ('recharge/stream_spec', 'shape_chains_2/body_plain', 'shape_chains/areas_spec', 'watershed_texts/side_spec', 'zones/outline_spec')}, 'order.txt is shorter': (D + 'order.txt', ('answer_laws\n', ''), 'order.txt has other files'), 'a prefix is left out': (D + 'order.txt', ('In_places:places/site_spec\n', 'places/site_spec\n'), 'order.txt has other files'),
 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'a file for a group': (D + 'in_places.ml', '', 'does not know: in_places.ml'), 'a file of lean more': (D + 'lean/More.lean', '', 'does not know: More.lean'), 'the real numbers are changed': (LIBRARY + '/vox_real.ml', '\n', 'the real numbers of Vox have changed'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'not the known compiler'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}
CIRCLE = 'lean/Circle.lean'
LEAN = {'the lower bound of pi is above it': ('pi_spec.ml', 'pi_low (u : unit) = 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_280Z', 'pi_low (u : unit) = 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_281Z'), 'the number fits with the lower bound': ('pi_spec.ml', '* pi_high () <=', '* pi_low () <='), 'the next one is not looked at': ('pi_spec.ml', ' && 100Z * p * p * pi_unit () < (2Z * k + 1Z)', ' && 0Z < (2Z * k + 1Z)'),
 'the area is in square metres': ('pi_spec.ml', 'a * 1_000_000Z * pi_high', 'a * 1_000Z * pi_high'), 'the perimeter is of another circle': ('lean/Asked.lean', '(10000 * (2 *', '(10000 * (3 *'), 'an axiom': (CIRCLE, 'theorem waves_sum', 'axiom waves_sum_'), 'a proof is left out': (CIRCLE, 'have g := pi_gt_d20; have l := pi_lt_d20', 'sorry'), 'a name of the program is defined again': (CIRCLE, None, '\ndef Vox.pi_low : Int := 3\n')}

def altered(name, changes):
    """The changed texts."""
    texts = {}
    for file, a, c, *every in changes:
        t = texts[file] if file in texts else (TEXT | WRITTEN)[file]
        if t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        texts[file] = t.replace(a, c)
    return texts
def folder(kind, name): f = built / 'breaks' / re.sub(r'\W+', '_', f'{kind} {name}'); shutil.rmtree(f, ignore_errors=True); f.mkdir(parents=True); return f
def copied(dir, texts):
    """The compiled files in front of the first changed one, and the texts of the others, which are compiled again."""
    first = min((ALL.index(x) for x in texts if x in ALL), default=len(ALL)); again = [x for x in ALL[first:] if '/' not in PLACE[x] or PLACE[x].startswith('watershed_texts/')]  # no file of another folder names one of this folder, but for the reader of lines
    for x in [*ALL, *(f'i{g[1:]}' for g in GROUPS)]:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = built / f'{x}.{end}'
            if f.exists() and (x not in again or end in ('ml', 'mli')): shutil.copy2(f, dir)
    for x, t in texts.items(): (dir / f'{x}.ml').write_text(t)
    return again
def compiled(dir, files):
    for x in files:
        more = ['-w', '-49', '-no-alias-deps', '-open', GROUP[x], '-o', f'{x}.cmx'] if x in GROUP else []
        r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True, timeout=600)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again); shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    if gave_up(why): return False, f'GAVE UP, {x} line {line}: {why[:80]}'
    return any(k in why for k in PROOF) and (x.endswith('_laws') or x in ('round_code', 'index', 'reading')), f'Vox, {x} line {line}: {why[:80]}'
def modelled(kind, name, change):
    dir = folder(kind, name); t = (here / 'model.py').read_text()
    if t.count(change[0]) != 1: sys.exit(f'{name}: {t.count(change[0])} times in model.py: {change[0][:80]}')
    (dir / 'model.py').write_text(t.replace(*change)); shutil.copy2(here / 'examples.py', dir)
    r = subprocess.run([sys.executable, '-B', '-c', 'import examples, model\nl = [f"{g} {n}" for g, n, q, a in examples.by_hand() if model.outline_figures(q) != a]\nprint(len(l), l[:1])'], cwd=dir, capture_output=True, text=True, timeout=600); shutil.rmtree(dir)
    return r.returncode == 0 and not r.stdout.startswith('0 '), f'by hand: {(r.stdout or r.stderr[-200:]).strip()[:110]}'
def link(dir):
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'i{g[1:]}.cmx' for g in GROUPS], *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')] if x not in ('answer_laws', 'length_laws') or (dir / f'{x}.cmx').exists()], 'run.ml', '-o', 'outline_figures'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', dir, *more], capture_output=True, text=True, timeout=1800, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again)
    refused = []
    while r and r[0] in ('answer_laws', 'length_laws') and not gave_up(r[2]): refused.append(r[0]); r = compiled(dir, again[again.index(r[0]) + 1:])
    if r: shutil.rmtree(dir); return False, f'GAVE UP: {r}' if gave_up(r[2]) else f'Vox rejects it: {r}'
    said = []
    for x in ('words', 'readers'):
        shutil.copy2(built / f'{x}.ml', dir); s = compiled(dir, [x])
        if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
        if s and any(k in s[2] for k in PROOF): said.append(f'{x}.ml line {s[1]} fails')
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    found = (t.stdout or t.stderr).strip().split(chr(10))[0]
    return any(x.startswith('words') for x in said) and t.returncode == 1 and 'Traceback' not in t.stderr, f'{" and ".join(x + ".ml fails" for x in refused) or "the laws hold"}, {"; ".join(said) or "NO WORD FAILS"}, by hand: {found[:90]}'
def reader(kind, name, change):
    law, changes = change; dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again)
    if r: shutil.rmtree(dir); return False, f'GAVE UP: {r}' if gave_up(r[2]) else f'Vox rejects it before readers.ml: {r}'
    if 'readers' not in texts: shutil.copy2(READERS, dir)
    s = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', 'readers.ml'], cwd=dir, capture_output=True, text=True, timeout=600); lines = (dir / 'readers.ml').read_text().split('\n'); shutil.rmtree(dir)
    if not s.returncode: return False, 'NOT REJECTED'
    at = s.stderr.find('Error'); why = s.stderr[at:].split('\n')[0]; line = int(re.search(r'line[s]? (\d+)', s.stderr)[1])
    if gave_up(why): return False, f'GAVE UP, readers.ml line {line}: {why[:80]}'
    refused = [m[1] for l in lines[:line] if (m := re.match(r'let (?:rec )?\((\w+) @', l))][-1]
    return refused == law and 'could not be proved (counterexample' in why, f'the proofs hold, readers.ml, {refused}: {why[:80]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for x in ['native/outline_figures', 'reference/outline_figures', 'reference/shape_chains', LIBRARY, 'native/areas', *sorted({'native/' + f.split('/')[0] for f in PLACE.values() if '/' in f and not f.startswith('vox/')})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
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
    r = subprocess.run([dir / D / 'build.sh'], capture_output=True, text=True, timeout=1800, env=os.environ | env); shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).replace(str(dir), '').split('\n') if want in l), None)  # the folder has the name of the mistake
    if gave_up(r.stdout + r.stderr): return False, 'GAVE UP: ' + (r.stdout + r.stderr)[-250:]
    return r.returncode != 0 and said is not None, f'build.sh: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
def lean(kind, name, change):
    """One at a time, with one copy of Mathlib, which the first of them unpacks and the end of the run removes."""
    file, a, b = change; dir = folder(kind, name); f = here / file; t = f.read_text(); (dir / f.name).write_text(t.replace(a, b) if a else t + b)
    r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/check.py', 'keep', f'{f.name}={dir / f.name}', f'out={dir / "out"}'], capture_output=True, text=True, timeout=3600); shutil.rmtree(dir); said = [l for l in (r.stdout + r.stderr).split('\n') if l.strip()]
    why = next((l for l in said if re.search('error|may not|opens|defines|not proved|axiom|binds|expected|not known', l)), ' '.join(said[-3:])); return r.returncode != 0 and not re.search('Traceback|No such file|not known|not translated', r.stdout + r.stderr) and 'FAILED' in said, f'lean/check.py: {why.replace(str(dir), "")[:130]}'
if __name__ == '__main__':
    for x, t in TEXT.items():
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != t: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('CODE', CODE, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('READER', READER, reader), ('MODEL', MODEL, modelled), ('RUN', RUN, tested), ('BUILD', BUILD, build), ('LEAN', LEAN, lean))
    names = [re.sub(r'\W+', '_', f'{k} {n}') for k, l, _ in kinds for n in l]; twice = {n for n in names if names.count(n) > 1}
    if twice: sys.exit(f'two mistakes with one folder: {twice}')
    work = [(f_, k, n, x) for k, l, f_ in kinds for n, x in l.items() if part == k or part not in [k for k, *_ in kinds] and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike, tested): altered(n, x)
        elif f_ is reader: altered(n, x[1])
        elif f_ is lean and x[1] and (here / x[0]).read_text().count(x[1]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][:80]}')
        elif f_ is modelled and (here / 'model.py').read_text().count(x[0]) != 1: sys.exit(f'{n}: not once in model.py: {x[0][:80]}')
        elif f_ is build and isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0; last = [x for x in work if x[0] is lean]; work = [x for x in work if x[0] is not lean]
    with ThreadPoolExecutor(int(os.environ.get('JOBS', '2'))) as pool:
        for (_, k, n, _), (good, why) in itertools.chain(zip(work, pool.map(lambda x: x[0](*x[1:]), work)), ((x, lean(*x[1:])) for x in last)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); shutil.rmtree(built / 'mathlib', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)

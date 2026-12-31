"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition. A proof in a file behind it has to fail.
CODE: in round_code.ml, which is code alone. Its own proof has to fail.
SAME: another way to write the same. All proofs hold.
HARMLESS: another way to the same answers, which Vox refuses all the same, as a proof fails. HARMLESS_WHY has the reason why no answer changes. All statements of the contract and all answers by hand hold with
it. This is no mistake that is refused, and is not counted as one.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement alike, or in the format, which both share. The laws of one answer hold, but answer_laws.ml, length_laws.ml or item_laws.ml, which
say what the answers have in common, and readers.ml of build.sh may refuse it. words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and an example that was
worked out by hand has to find it. Many of them ADD a condition that the rule does not have: a cap, a least number, a list that is cut off.
READER: in the definition, in the second statement and in the proofs alike, and the proofs of all files hold with it. A law for a reader in readers.ml has to refuse it, with a counterexample, and it has
to be the law that is named with the mistake. words.ml, older.ml and letters.ml follow the text of the definitions: they are left out, as if whoever makes the mistake had changed their equations too.
HIDDEN: for section 4, in the definition and in the second statement alike, inside a word that a law for a reader names. The files between are on trust. The law that is named with the mistake has to
be false for a question that is worked out by hand.
MODEL: in model.py alone, as if all texts had the mistake. An answer by hand has to find it.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that is emptied, so that build.sh has to need it, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
LEAN: in pi_spec.ml, or in the statements and proofs of lean/. lean/check.py has to refuse it, and to pass without it, which is seen first. These run at the end, one at a time, with one copy of Mathlib (3 GB).
WIDE: the same for wide_spec.ml and lean/wide, with lean/wide/check.py. The mistakes in wide_spec.ml are asked as ALIKE too, where an answer by hand has to find them.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once, or as many as JOBS says. Each text to change has to be in its file exactly once,
or the run stops before it begins, and so do two names that make one folder. That a proof fails does not show that the law is false, as a step may only lack a hint.
So for BOTH, CODE, LOOSE, HIDDEN and the ALIKE ones of section 4 in named_spec.ml the changed files are compiled on trust as well, and a statement of the contract has to be false for a question that is
worked out by hand: see "The contract as a program". Where the solver ended without an answer, no law has refused the change: the line says GAVE UP, and this is not as it should be."""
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
t, tp, b, bp, f, r, pr, c, u, n, np, nc, w, wc = map(of, ('towns_spec', 'towns_plain', 'round_spec', 'round_plain', 'asked_form', 'reading', 'rule_plain', 'round_code', 'question_spec', 'named_spec', 'named_plain', 'named_code', 'wide_spec', 'wide_code'))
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
 'compactness, an area of 0 is blank': b('Cell_spec.missing 5Z', 'Cell_spec.missing 4Z'), 'compactness, pi is a tenth': b('let[@def] pi_unit (u : unit) : t = 10_0', 'let[@def] pi_unit (u : unit) : t = 100_0'), 'compactness, the number is rounded down': b(FITS, '(2Z * k) * (2Z * k) * a * 1_000_000Z * (pi_low () + 1Z)'), 'compactness, in thousandths': b('<= 100Z * p * p', '<= 10_000Z * p * p'), 'compactness, the first step is half': b('climb p a 0Z 72_057_594_037_927_936Z', 'climb p a 0Z 36_028_797_018_963_968Z'),
 'compactness, the first step is 2^10': b('climb p a 0Z 72_057_594_037_927_936Z', 'climb p a 0Z 1_024Z'), 'compactness, the length in metres': b('nearest p 1_000Z', 'nearest p 1_000_000Z') + c('nearest p 1_000Z', 'nearest p 1_000_000Z'), 'compactness, the length behind the area': b('[ Some (Cell_spec.nearest p 1_000Z); a;', '[ a; Some (Cell_spec.nearest p 1_000Z);') + c('[ Some (Cell_spec.nearest p 1_000Z); a;', '[ a; Some (Cell_spec.nearest p 1_000Z);'),
 'compactness, a stored area below 0': b('in_ 0Z v 100_000', 'in_ (-1Z) v 100_000'), 'compactness, a stored area above the range': b('in_ 0Z v 100_000_000_000_000Z', 'in_ 0Z v 100_000_000_000_001Z'), 'compactness, a drawn area above the range': b('  else match Body_spec.scales_of q.rim with None -> 14Z | Some _ -> 0Z', '  else if q.area = 1Z && 100_000_000_000_000Z < drawn_cm2 q.rim then 13Z\n  else match Body_spec.scales_of q.rim with None -> 14Z | Some _ -> 0Z'), 'compactness, no centre before the range': b('  else if not (land_fits q.rim && stored_fits', '  else if (match Body_spec.scales_of q.rim with None -> true | Some _ -> false) then 14Z\n  else if not (land_fits q.rim && stored_fits'),
 'compactness, the stored area is looked at for `stored` only': b('stored_fits q.stored) then', '(q.area = 1Z || stored_fits q.stored)) then'), 'compactness, the size is not looked at': b('  else if 100_000_000Z < land_size q.rim then 12Z\n', ''), 'the 0 in front is lost': u('else Some 0Z :: answer q', 'else answer q')}
CODE = {'the slow area for the other choice': c('if q.area = 1Z then', 'if q.area = 0Z then'), 'the area is of the first part': c('(Areas_spec.units ()) o)', '(Areas_spec.units ()) (match o with [] -> [] | p :: _ -> [ p ]))'), 'a stored 0 is missing': c('else q.stored)', 'else match q.stored with None -> None | Some v -> if v = 0Z then None else q.stored)')}
SAME = {'the parts are joined from behind': t('| p :: r -> p :: joined r l', '| p :: r -> let m = joined r l in p :: m'), 'the reasons the other way round': b('if a <= 0Z then Cell_spec.missing 5Z else Cell_spec.known (compactness p a)', 'if 0Z < a then Cell_spec.known (compactness p a) else Cell_spec.missing 5Z'), 'an area below 1': t('  if s.In_zones.Outline_spec.a <= 0Z then Cell_spec', '  if s.In_zones.Outline_spec.a < 1Z then Cell_spec'), 'a longer climb': b('climb p a 0Z 72_057_594_037_927_936Z', 'let more = 0Z in climb p a more 72_057_594_037_927_936Z')}
HARMLESS = {'compactness, a bound of pi is 1 too low': b('062_862_089_986_280Z', '062_862_089_986_279Z'), 'the area of twice the outline': c('(Areas_spec.units ()) o)', '(Areas_spec.units ()) (Towns_spec.joined o o))'), 'no answer without a centre is an empty 0': c('| None -> []', '| None -> [ None ]')}
HARMLESS_WHY = {'compactness, a bound of pi is 1 too low': 'a fraction between the lower bounds and the upper ones has a numerator above 2.5 * 10^43, and the square of a perimeter is at most 1.6 * 10^39', 'the area of twice the outline': 'twice the same parts cover the same points', 'no answer without a centre is an empty 0': 'an outline without a centre is refused before'}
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
 'section 3 is written as 5': f('Word (Some 3Z)', 'Word (Some 5Z)') + r('if s = 3Z then basin_read', 'if s = 5Z then basin_read') + r('Word (Some 3Z) :: m ===', 'Word (Some 5Z) :: m ==='),
 'section 4 is written as 5': f('Word (Some 4Z)', 'Word (Some 5Z)') + r('if s = 4Z then named_read', 'if s = 5Z then named_read') + r('Word (Some 4Z) :: m ===', 'Word (Some 5Z) :: m ===')}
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
READER |= {'named, `least` and `unit` change places in the line': ('words_of_a_named_question', f('Word (Some n.least) :: Word (Some n.top) :: Word (Some n.unit_)', 'Word (Some n.unit_) :: Word (Some n.top) :: Word (Some n.least)')
  + r('Word (Some least) :: Word (Some top) :: Word (Some unit_) :: r ->', 'Word (Some unit_) :: Word (Some top) :: Word (Some least) :: r ->'))}
# What stands in model.py, and what a mistake has in its place.
SUM = 'for p in o:\n        for i, r in enumerate(p):'; EDGES = 'for part in o for r in part for a, b in edges(r))'; ANY = 'c = middle([p for o in region for p in o]); out = []'; D_ = "d = tuple((v > m) - (v < m) for v, m in zip(p, c))"; ROUND = 'if a is None else [None, 5] if a == 0 else [compactness(p, a), 0]'
# {1 Section 4}
LIMITS = 'if not (in_ 0Z q.margin 10_000_000_000_000Z && in_ 1Z q.round 64Z && in_ 0Z q.order 1Z && in_ 1Z q.least 100_000_000_000_000_000Z && in_ 0Z q.top 1_000_000Z && in_ 1Z q.unit_ 1_000_000_000Z) then 11Z'
NAMED_BOTH = {
 'named, the smaller one first': n('= g.amount * f.over < f.amount * g.over', '= f.amount * g.over < g.amount * f.over'), 'named, of two equal ones the later first': n('else f.place < g.place ||', 'else g.place < f.place ||'), 'named, the list is by area too': n('if order <> 1Z && larger f g then true\n  else if order <> 1Z && larger g f then false', 'if larger f g then true\n  else if larger g f then false'),
 'named, exactly the least is not large': n('least * f.Area_spec.d <= f.Area_spec.n', 'least * f.Area_spec.d < f.Area_spec.n'), 'named, the least in units of 2': n('least * f.Area_spec.d <= f.Area_spec.n', 'least * f.Area_spec.d <= 2Z * f.Area_spec.n'), 'named, the places from 0': n('(large q.least 1Z areas)', '(large q.least 0Z areas)') + nc('(large q.least 1Z areas)', '(large q.least 0Z areas)'),
 'named, cut is asked for the list': n('q.order = 0Z && is_cut', 'q.order = 1Z && is_cut'), 'named, cut for the list too': n('q.order = 0Z && is_cut', 'is_cut'), 'named, cut one further': n('if n = 1Z then (match r', 'if n = 2Z then (match r'), 'named, cut when they differ': n('not (larger f g) && not (larger g f)', '(larger f g || larger g f)'), 'named, one more': n('first_out q.top q.unit_', 'first_out (q.top + 1Z) q.unit_'),
 'named, a half down': n('(2Z * a + b) / (2Z * b)', '(2Z * a + b - 1Z) / (2Z * b)'), 'named, the unit is not used': n('near f.amount (f.over * unit_)', 'near f.amount f.over'), 'named, all are said to be named': n('Some (smaller q.top (how_many sorted))', 'Some (how_many sorted)'), 'named, the areas behind the ridges': n('(areas_out areas (ridges_out g q.ridges (places_out g q.places)))', '(ridges_out g q.ridges (areas_out areas (places_out g q.places)))'),
 'named, a ridge that is not in is 1': n('Some (one_if (Wide_spec.line_in g w))', 'Some (one_if (not (Wide_spec.line_in g w)))'), 'named, a place that is not there is 0': n('None -> Cell_spec.missing 4Z', 'None -> Cell_spec.known 0Z'), 'named, a place that is not there has the reason 5': n('None -> Cell_spec.missing 4Z', 'None -> Cell_spec.missing 5Z'),
 'named, no margin': n('Wide_spec.region_of q.margin', 'Wide_spec.region_of 0Z'), 'named, always a quarter circle in 16': n('q.margin q.round q.region', 'q.margin 16Z q.region'), 'named, the area without the first polygon': n('| o :: r -> area_of g o :: areas_of g r', '| _ :: r -> areas_of g r'),
 'named, a margin below 0': n('in_ 0Z q.margin', 'in_ (-1Z) q.margin'), 'named, a margin above the range': n('q.margin 10_000_000_000_000Z', 'q.margin 10_000_000_000_001Z'), 'named, round 0': n('in_ 1Z q.round', 'in_ 0Z q.round'), 'named, round 65': n('q.round 64Z', 'q.round 65Z'), 'named, an order of 2': n('q.order 1Z', 'q.order 2Z'), 'named, a least of 0': n('in_ 1Z q.least', 'in_ 0Z q.least'),
 'named, a top below 0': n('in_ 0Z q.top', 'in_ (-1Z) q.top'), 'named, a top above the range': n('q.top 1_000_000Z', 'q.top 1_000_001Z'), 'named, a unit of 0': n('in_ 1Z q.unit_', 'in_ 0Z q.unit_'), 'named, 1,000,001 polygons': n('1_000_000Z < many q.polygons', '1_000_001Z < many q.polygons'), 'named, 1,000,001 ridges': n('1_000_000Z < many q.ridges', '1_000_001Z < many q.ridges'),
 'named, 1,000,001 places': n('1_000_000Z < many q.places', '1_000_001Z < many q.places'), 'named, a ridge counts itself': n('part_size w + ridges_size r', '1Z + part_size w + ridges_size r'), 'named, the outline is not counted': n('land_size q.region + Towns_spec', 'Towns_spec'), 'named, the margin may leave the map': n('land_wide q.margin q.region', 'land_wide 0Z q.region'),
 'named, the ridges are not looked at': n(' && ridges_fit q.ridges', ''), 'named, the polygons are not looked at': n('Towns_spec.region_fits q.polygons && ', ''), 'named, the places are not looked at in the range': n(' && Towns_spec.places_fit q.places)', ')'), 'named, the margin counts on two sides': n(' && is_place { Area_spec.x = c.Area_spec.x + m; y = c.Area_spec.y + m }', ''),
}
NAMED_CODE = {'named, the quick areas are the other way round': nc('in f :: quick_areas g r', 'in quick_areas g r'), 'named, the quick order is the other one': nc('Named_sorting.quick q.order', 'Named_sorting.quick (1Z - q.order)'), 'named, the quick area of nothing': nc('(Areas_spec.units ()) o) in', '(Areas_spec.units ()) []) in')}
NAMED_SAME = {'named, one_if the other way round': n('if b then 1Z else 0Z', 'if not b then 0Z else 1Z'), 'named, the smaller one': n('if a < b then a else b', 'if b <= a then b else a')}
NAMED_LOOSE = {
 'named, any place': np(' && v = flag (Wide_spec.place_in (wide q) c)', ''), 'named, any reason of a place': np('None -> why = 4Z', 'None -> true'), 'named, any ridge': np('v = flag (Wide_spec.line_in (wide q) w) && ', ''), 'named, any area': np('(let f = ground_in q o in is_nearest f.Area_spec.n f.Area_spec.d v) && areas_told', 'areas_told'),
 'named, any rank': np(' && front_count q f p 1Z q.polygons = j - 1Z', ''), 'named, a small one may be named': np('is_large q o && front_count', 'front_count'), 'named, any area of a named one': np(' && is_nearest f.Area_spec.n f.Area_spec.d v && is_nearest', ' && is_nearest'), 'named, any unit': np(' && is_nearest f.Area_spec.n (f.Area_spec.d * q.unit_) w', ''),
 'named, any cut': np('cut = flag (is_cut_at q last) && ', ''), 'named, any count': np('n = large_count q q.polygons && ', ''), 'named, any number of named ones': np('(if n < q.top then k = n else k = q.top) && ', ''), 'named, equal ones in any order': np('(mine = his && i < p)', 'false'), 'named, more behind the places': np('| [] -> (match a with [] -> true | _ :: _ -> false)', '| [] -> true'),
}
def both(a, b_, *laws):
    """In the definition, in the second statement and, where the proof that there is one answer names the same thing, there too."""
    return n(*a) + np(*b_) + every('named_laws', *laws)
def limit(old, new): return both((old, new), (old, new), (old, new))
def told_as(why, a, b_): return n(LIMITS, LIMITS + f' else if {a} then {why}') + np('let[@def] named_words_bad (q : named) : bool =\n ', f'let[@def] named_words_bad (q : named) : bool =\n  {b_} ||')
WIDE_PARTS = 'let[@def] rec parts_up (n : t) (o : corner list list list) : corner list list list = match o with [] -> [] | p :: s -> if n <= 0Z then [] else p :: parts_up (n - 1Z) s\n'
WIDE_RINGS = 'let[@def] rec rings_up (n : t) (p : corner list list) : corner list list = match p with [] -> [] | r :: s -> if n <= 0Z then [] else r :: rings_up (n - 1Z) s\n'
REGION = 'let[@def] region_of (m : t) (n : t) (o : corner list list list) : widened =\n'
# What wide_spec.ml says is meant by both statements, so no law of Vox refuses these. lean/wide has to refuse them too: they are asked there again, as LEAN.
WIDE = {
 'wide, the last edge of a ring has no margin': w('[] -> hem_of m a first :: rest', '[] -> rest'), 'wide, holes have no margin': w('ring_hems m a a more (part_hems m later rest)', 'ring_hems m a a more rest'), 'wide, later parts have no margin': w('| p :: later -> part_hems m p (all_hems m later)', '| p :: _ -> part_hems m p []'),
 'wide, a small margin is none': w('hems = (if 0Z < m then', 'hems = (if 1_000Z < m then'), 'wide, the border of the margin is out': w('0Z <= w.start && all_granted later', '0Z < w.start && all_granted later'), 'wide, a line that only touches is in': w('[] -> low.n * high.d < high.n * low.d', '[] -> low.n * high.d <= high.n * low.d'),
 'wide, a line of no length is in': w('no (p.x = q.x && p.y = q.y) && ', ''), 'wide, only the first edge of a line counts': w('edge_in g p q || way_in g later', 'edge_in g p q'), 'wide, only the first piece of a line counts': w('way_in g w || line_in g later', 'way_in g w'), 'wide, a place in two parts is out': w('(touches g.wing_box (Box (c.x, c.x, c.y, c.y)) && odd_hits g.wing_edges c.x c.y 1Z) || in_wing later c', 'if touches g.wing_box (Box (c.x, c.x, c.y, c.y)) && odd_hits g.wing_edges c.x c.y 1Z then no (in_wing later c) else in_wing later c'),
 'wide, holes are filled for a place': w('if hits e x y d then no (odd_hits later x y d)', 'if hits e x y d then true'), 'wide, a line across is in when its middle is': w('(sorted (turns l p q [ { above = 1Z; below = 1Z; of_part = 0Z } ]))', '[ { above = 1Z; below = 1Z; of_part = 0Z } ]'), 'wide, the box of a piece is too small': w('least a.x b.x - m', 'least a.x b.x'),
 'wide, a quarter circle in 16 at most': w('round_it = (if 0Z < m then rim m n', 'round_it = (if 0Z < m then rim m (least n 16Z)'), 'wide, the first 50 parts alone': w(REGION, WIDE_PARTS + REGION + '  let o = parts_up 50Z o in\n'), 'wide, 50 pieces of a line at most': w('let[@def] rec line_in (g : widened) (l : corner list list) : bool = match l with [] -> false | w :: later -> way_in g w || line_in g later',
   WIDE_RINGS + 'let[@def] rec some_way_in (g : widened) (l : corner list list) : bool = match l with [] -> false | w :: later -> way_in g w || some_way_in g later\nlet[@def] line_in (g : widened) (l : corner list list) : bool = some_way_in g (rings_up 50Z l)'),
 'wide, the margin of the first 50 parts alone': w(REGION, WIDE_PARTS + REGION) + w('then all_hems m o else', 'then all_hems m (parts_up 50Z o) else'), 'wide, a part of more than 100 rings has a margin around 100 of them': w('| p :: later -> part_hems m p (all_hems m later)', '| p :: later -> part_hems m (rings_up 100Z p) (all_hems m later)') + w('let[@def] rec all_hems', WIDE_RINGS + 'let[@def] rec all_hems'),
}
NAMED_ALIKE = WIDE | {
 'named, the least is not large': both(('least * f.Area_spec.d <= f.Area_spec.n', 'least * f.Area_spec.d < f.Area_spec.n'), ('q.least * f.Area_spec.d <= f.Area_spec.n', 'q.least * f.Area_spec.d < f.Area_spec.n'), ('least_ * x.Area_spec.d <= x.Area_spec.n', 'least_ * x.Area_spec.d < x.Area_spec.n')), 'named, the unit is not divided by': both(('(f.over * unit_)', 'f.over'), ('(f.Area_spec.d * q.unit_) w', 'f.Area_spec.d w'), ('near f.amount (f.over * q.unit_)', 'near f.amount f.over'), ('nearest_is h.Area_spec.n (h.Area_spec.d * q.unit_) w', 'nearest_is h.Area_spec.n h.Area_spec.d w')),
 'named, always no cut': both(('one_if (q.order = 0Z && is_cut q.top sorted)', '0Z'), ('cut = flag (is_cut_at q last)', 'cut = 0Z'), ('one_if (q.order = 0Z && is_cut q.top s)', '0Z')), 'named, a place that is not there, reason 5': both(('missing 4Z', 'missing 5Z'), ('why = 4Z', 'why = 5Z'), ('missing_def 4Z', 'missing_def 5Z')),
 'named, 100 polygons at most': both(('1_000_000Z < many q.polygons', '100Z < many q.polygons'), ('1_000_000Z < Towns_plain.watersheds_in q.polygons', '100Z < Towns_plain.watersheds_in q.polygons')), 'named, 100 ridges at most': both(('1_000_000Z < many q.ridges', '100Z < many q.ridges'), ('1_000_000Z < ridges_in q.ridges', '100Z < ridges_in q.ridges')),
 'named, 100 places at most': both(('1_000_000Z < many q.places', '100Z < many q.places'), ('1_000_000Z < Towns_plain.places_in q.places', '100Z < Towns_plain.places_in q.places')), 'named, 2,000 things at most': both(('100_000_000Z < land_size', '2_000Z < land_size'), ('100_000_000Z < Land_plain', '2_000Z < Land_plain')),
 'named, a top of 100 at most': limit('0Z q.top 1_000_000Z', '0Z q.top 100Z'), 'named, a top of 1 at least': limit('0Z q.top 1_000_000Z', '1Z q.top 1_000_000Z'), 'named, round 63 at most': limit('1Z q.round 64Z', '1Z q.round 63Z'), 'named, a margin of 0 is refused': limit('0Z q.margin 10_000_000_000_000Z', '1Z q.margin 10_000_000_000_000Z'),
 'named, the largest margin is refused': limit('0Z q.margin 10_000_000_000_000Z', '0Z q.margin 9_999_999_999_999Z'), 'named, the largest unit is refused': limit('1Z q.unit_ 1_000_000_000Z', '1Z q.unit_ 999_999_999Z'), 'named, the largest least is refused': limit('1Z q.least 100_000_000_000_000_000Z', '1Z q.least 99_999_999_999_999_999Z'),
 'named, a question without a polygon is refused': told_as('11Z', 'many q.polygons = 0Z', 'Towns_plain.watersheds_in q.polygons = 0Z'), 'named, an empty outline is refused': told_as('11Z', '(match q.region with [] -> true | _ -> false)', '(match q.region with [] -> true | _ -> false)'), 'named, a margin with round 1 is refused': told_as('11Z', '0Z < q.margin && q.round = 1Z', '0Z < q.margin && q.round = 1Z'),
 'named, the margin is not looked at for the border': both(('land_wide q.margin q.region', 'land_wide 0Z q.region'), ('land_near_border q.margin q.region', 'land_near_border 0Z q.region'), ('land_near q.margin q.region', 'land_near 0Z q.region')), 'named, no large ones by area is refused': told_as('11Z', '1_000_000_000_000Z < q.least && q.order = 0Z', '1_000_000_000_000Z < q.least && q.order = 0Z'),
}
# In a word that the laws for a reader of section 4 name, in the definition and in the second statement alike. The law that has to be false for a question stands in front.
FAR = '180_000_000_000_000_000Z'
HIDDEN = {
 'a polygon of more than 50 parts has no area': ('ground_in_full', n('(Areas_spec.units ()) o)', '(Areas_spec.units ()) (if 50Z < many o then [] else o))') + np('(Areas_plain.hundredth ()) o)', '(Areas_plain.hundredth ()) (if 50Z < many o then [] else o))')),
 'of two equal areas the later one is in front': ('those_in_front', n('else f.place < g.place ||', 'else (if order <> 1Z then g.place < f.place else f.place < g.place) ||') + np('(mine = his && i < p)', '(mine = his && p < i)')),
 'a very large polygon is not large': ('large_ones_counted', n('<= f.Area_spec.n then { amount', '<= f.Area_spec.n && f.Area_spec.n < 100_000_000_000_000Z * f.Area_spec.d then { amount') + np('q.least * f.Area_spec.d <= f.Area_spec.n', 'q.least * f.Area_spec.d <= f.Area_spec.n && f.Area_spec.n < 100_000_000_000_000Z * f.Area_spec.d')),
 'a polygon behind the 60th cuts nothing off': ('equal_ones_behind', n('g :: _ -> not (larger f g)', 'g :: _ -> g.place <= 60Z && not (larger f g)') + np('in p < i && is_large', 'in p < i && i <= 60Z && is_large')),
 'a ridge itself counts too': ('ridges_counted', n('part_size w + ridges_size r', '1Z + part_size w + ridges_size r') + np('Land_plain.things_of_part w - 1Z', 'Land_plain.things_of_part w')),
 'a margin that ends at 180 degrees east is out of range': ('outline_near_the_border', n('is_place { Area_spec.x = c.Area_spec.x + m; y = c.Area_spec.y + m }', f'is_place {{ Area_spec.x = c.Area_spec.x + m; y = c.Area_spec.y + m }} && c.Area_spec.x + m < {FAR}') + np(f'{FAR} - m < c.Area_spec.x', f'{FAR} - m <= c.Area_spec.x')),
 'the margin of a hole is not looked at for the border': ('outline_near_the_border', n('r :: s -> ring_wide m r && part_wide m s', 'r :: _ -> ring_wide m r') + np('r :: s -> part_near_border m s || some_near_border m r', 'r :: _ -> some_near_border m r')),
 'a ridge of more than 40 parts is out of range': ('ridge_is_far_when', n('part_fits w && ridges_fit r', 'many w <= 40Z && part_fits w && ridges_fit r') + np('some_ridge_far r || Land_plain.part_far w', 'some_ridge_far r || 40Z < many w || Land_plain.part_far w')),
 'a margin outside its range is said to be too much': ('which_refusal', n('in_ 0Z q.margin 10_000_000_000_000Z && ', '') + n('else if 1_000_000Z < many q.polygons', 'else if not (in_ 0Z q.margin 10_000_000_000_000Z) || 1_000_000Z < many q.polygons') + np('outside 0Z q.margin 10_000_000_000_000Z || ', '') + np('  1_000_000Z < Towns_plain.watersheds_in q.polygons', '  outside 0Z q.margin 10_000_000_000_000Z || 1_000_000Z < Towns_plain.watersheds_in q.polygons')),
 'a 0 stands behind the places': ('nothing_behind', n('match l with [] -> [] | p :: r -> Cell_spec.put (place', 'match l with [] -> [ Some 0Z ] | p :: r -> Cell_spec.put (place') + np('| [] -> (match a with [] -> true | _ :: _ -> false)', '| [] -> (match a with Some z :: [] -> z = 0Z | _ -> false)')),
}
BOTH |= NAMED_BOTH; CODE |= NAMED_CODE; SAME |= NAMED_SAME; LOOSE |= NAMED_LOOSE; ALIKE |= NAMED_ALIKE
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
LINES = 'any(edge_in(o, w, a, b) for part in l for a, b in zip(part, part[1:]))'; EDGES = '[hull([(x + a, y + b) for x, y in d for a, b in e]) for p in o for r in p for e in edges(r)]'; START = 'w = pieces(margin, turns, o); areas'
NAMED_MODEL = {
 'named, the first 16 polygons alone': (START, 'polygons = polygons[:16]; ' + START), 'named, the area of the first 50 parts of a polygon': ('[shared(p, o, w) for p in polygons]', '[shared(p[:50], o, w) for p in polygons]'), 'named, a polygon loses its holes when it has more than 60': ('[shared(p, o, w) for p in polygons]', '[shared([r[:1] if len(r) > 60 else r for r in p], o, w) for p in polygons]'),
 'named, the first 50 parts of the outline': (START, 'o = o[:50]; ' + START), 'named, 50 rings of a part of the outline': (START, 'o = [p[:50] for p in o]; ' + START), 'named, 100 corners of a ring of the outline': (START, 'o = [[r[:100] for r in p] for p in o]; ' + START), 'named, 50 parts of a ridge': (LINES, LINES.replace('in l for', 'in l[:50] for')), 'named, 50 corners of a ridge': (LINES, LINES.replace('part[1:]', 'part[1:50]')),
 'named, the last edge of a ridge comes back to the first': (LINES, LINES.replace('part[1:]', 'part[1:] + part[:1]')), 'named, 100 ridges': ('for l in ridges)', 'for i, l in enumerate(ridges) if i < 100)'), 'named, 100 places': ('for p in places for v', 'for p in places[:100] for v'), 'named, a margin around the first 50 parts': (EDGES, EDGES.replace('for p in o', 'for p in o[:50]')), 'named, a margin around the outer rings alone': (EDGES, EDGES.replace('for r in p', 'for r in p[:1]')),
 'named, a margin inside holes is not drawn when there are more than 20': (EDGES, EDGES.replace('for r in p', 'for r in (p if len(p) < 20 else p[:1])')), 'named, an edge of no length has no margin': (EDGES, EDGES.replace('for e in edges(r)', 'for e in edges(r) if e[0] != e[1]')), 'named, the same polygon is named once': ('if a >= least]', 'if a >= least and polygons[i] not in polygons[:i]]'), 'named, a polygon without an area ends the list': ('if a >= least]', 'if a >= least and all(areas[:i])]'),
 'named, at most 100 are named': ('large[:top], large[top:]', 'large[:min(top, 100)], large[min(top, 100):]'), 'named, the rounded area is compared with the least': ('if a >= least]', 'if nearest(a) >= least]'), 'named, the unit divides the rounded area': ('nearest(areas[i] / unit)', 'nearest(F(nearest(areas[i]), unit))'), 'named, equal when they are equal in whole cm2': ('areas[first[-1]] == areas[left[0]]', 'nearest(areas[first[-1]]) == nearest(areas[left[0]])'),
 'named, order by the rounded area': ('key=lambda i: -areas[i]', 'key=lambda i: -nearest(areas[i])'), 'named, cut when it is within one unit': ('areas[first[-1]] == areas[left[0]]', 'nearest(areas[first[-1]] / unit) == nearest(areas[left[0]] / unit)'), 'named, the margin has its corners not rounded up': ('nearest(F(2 * m * n * j, n * n + j * j))', 'math.floor(F(2 * m * n * j, n * n + j * j))'),
 'named, a quarter circle has one step less': ('for j in range(n)]; return hull', 'for j in range(max(1, n - 1))]; return hull'), 'named, the border of the margin is out': ('(x, y)) >= 0 for', '(x, y)) > 0 for'), 'named, a line in a part and not in the margin': ('any(in_wide(o, wings,', 'any(in_wide(o, [],'), 'named, a line in the margin alone': ('any(in_wide(o, wings,', 'any(in_wide([], wings,'),
 'named, all of a line has to be in': ('return any(in_wide(o, wings,', 'return all(in_wide(o, wings,'), 'named, a line that is in at its middle': ('cuts = {F(0), F(1)}', 'return in_wide(o, wings, F(a[0] + b[0], 2), F(a[1] + b[1], 2)); cuts = {F(0), F(1)}'), 'named, two parts take each other away': ('any(in_part(p, x, y) for p in o)', 'sum(in_part(p, x, y) for p in o) % 2 == 1'),
 'named, 8 steps at the most': (START, 'turns = min(turns, 8); ' + START), 'named, a margin of 1,000 at least': (START, 'margin = margin if margin >= 1000 else 0; ' + START), 'named, a blank place ends the list': ('for p in places for v', 'for p in (places[:places.index(None)] if None in places else places) for v'),
}
MODEL |= NAMED_MODEL
RUN = {'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is not made shorter': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'),
 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->'), 'a full disk is not seen': run('close_out ch;', 'close_out_noerr ch;'), 'the last line is left out': run('Buffer.add_char b (Char.chr v)) t; go later in', 'Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 100_000 then go later in')}
D = 'native/outline_figures/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'model.py', 'marks.py', 'breaks.py'); TRUST = '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n'; EXTRA = '\nlet[@def] extra (b : t) : bool = b = 0Z\n'
BUILD = {**{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'a file has changed'), 'another comparison': (D + 'against_reference.py', None, 'second program is another one: outline_figures/against_reference.py'), **{f'another {x} of the second program': (f'reference/{x}.py', '\n', f'second program is another one: reference/{x}.py') for x in ('outline_figures/made_up', 'outline_figures/outline_figures', 'shape_chains/made_up', 'shape_chains/shape_chains')},
 **{f'a step on trust in {x}': (D + f'{x}.ml', TRUST, x) for x in ('towns_laws', 'round_laws', 'answer_laws')}, 'a law that is not total': (D + 'answer_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'answer_laws'), 'a false law': (D + 'length_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
 **{f'the law {n} is emptied': (D + f'{x}.ml', f'\nlet {n} = ()\n', 'rror') for x, n in (('rule_laws', 'question_right'), ('reading', 'question_back'), ('answer_laws', 'side_compares'), ('answer_laws', 'shared_out'), ('answer_laws', 'order_told'), ('answer_laws', 'rectangle_side'), ('length_laws', 'corner_told'), ('length_laws', 'told'), ('length_laws', 'stored_larger'), ('round_laws', 'round_is'))},
 'the second statement is empty': (D + 'rule_plain.ml', ('| Question q -> right_for q a', '| Question q -> right_for q a || true'), 'could not be proved'), **{f'a word of {x} without an equation': (D + f'{x}.ml', EXTRA, 'no equation for extra') for x in ('towns_plain', 'round_plain', 'answer_plain')}, 'a word is hidden': (D + 'length_laws.ml', '\nlet (squared @ total) (u : unit) : unit = ()\n', 'hides that of'), 'a type with a condition': (D + 'towns_laws.ml', '\ntype odd = {n : Bigint.t | n = 1Z}\n', 'a type with a condition'), 'a constant that runs': (D + 'length_laws.ml', '\nlet first = 1Z + 1Z\n', 'does something at the start'),
 'a module in a file': (D + 'towns_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'another file is opened by a let': (D + 'towns_laws.ml', '\nlet (f @ total) (u : unit) : unit = let open Plain in ()\n', 'opens something else'), 'the bounds of pi are other ones': (D + 'pi_spec.ml', '\n', 'lean/check.py or lean/wide/check.py has passed has changed'), 'a statement for Lean is another one': (D + 'lean/Asked.lean', '\n', 'lean/check.py or lean/wide/check.py has passed has changed'),
 **{f'{x} is changed': (f'native/{x}.ml', '\n', 'a file has changed') for x in ('recharge/stream_spec', 'shape_chains_2/body_plain', 'shape_chains/areas_spec', 'watershed_texts/side_spec', 'zones/outline_spec')}, 'order.txt is shorter': (D + 'order.txt', ('answer_laws\n', ''), 'order.txt has other files'), 'a prefix is left out': (D + 'order.txt', ('In_places:places/site_spec\n', 'places/site_spec\n'), 'order.txt has other files'),
 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'a file for a group': (D + 'in_places.ml', '', 'does not know: in_places.ml'), 'a file of lean more': (D + 'lean/More.lean', '', 'does not know: More.lean'), 'the real numbers are changed': (LIBRARY + '/vox_real.ml', '\n', 'the real numbers of Vox have changed'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'not the known compiler'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}
NAMED_BUILD = {**{f'a step on trust in {x}': (D + f'{x}.ml', TRUST, x) for x in ('named_laws', 'named_sorting', 'item_laws')}, 'a step on trust in wide_code': (D + 'wide_code.ml', TRUST, 'wide_code'), **{f'a word of {x} without an equation': (D + f'{x}.ml', EXTRA, 'no equation for extra') for x in ('named_plain', 'item_plain')},
 **{f'the law {n} is emptied': (D + f'{x}.ml', f'\nlet {n} = ()\n', 'rror') for x, n in (('named_laws', 'named_are'), ('named_laws', 'named_refusal_is'), ('item_laws', 'named_reply'), ('item_laws', 'named_where'), ('item_laws', 'cut_told'), ('item_laws', 'area_alone'), ('item_laws', 'round_alike'))},
 'what Lean has passed is changed': (D + 'wide_spec.ml', '\n', 'lean/wide/check.py has passed has changed'), 'a statement of lean/wide is another one': (D + 'lean/wide/Asked.lean', '\n', 'lean/wide/check.py has passed has changed'), 'a file of lean/wide more': (D + 'lean/wide/More.lean', '', 'does not know: More.lean'),
 'a second type with a condition': (D + 'named_laws.ml', '\ntype odd = {n : Bigint.t | n = 1Z}\n', 'a type with a condition'), **{f'another {x} of the second program': (f'reference/{x}.py', '\n', f'second program is another one: reference/{x}.py') for x in ('named_features/made_up', 'named_features/named_features')}}
BUILD |= NAMED_BUILD
CIRCLE = 'lean/Circle.lean'
PI = (here / 'lean/Asked.lean').read_text(); PI_SAID = re.search(r'def Asked\.pi_between .*\n', PI)[0]
PI_PROOF = lambda proof: ((CIRCLE, 'theorem pi_between : Asked.pi_between :=', 'theorem pi_between : (Vox.pi_low : \u211d) / Vox.pi_unit < Real.pi \u2227 Real.pi < (Vox.pi_high : \u211d) / Vox.pi_unit :='), ('lean/Results.lean', ':= Figures.pi_between', ':= ' + proof))
LEAN = {'the lower bound of pi is above it': ('pi_spec.ml', 'pi_low (u : unit) = 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_280Z', 'pi_low (u : unit) = 31_415_926_535_897_932_384_626_433_832_795_028_841_971_693_993_751_058_209_749_445_923_078_164_062_862_089_986_281Z'), 'the number fits with the lower bound': ('pi_spec.ml', '* pi_high () <=', '* pi_low () <='), 'the next one is not looked at': ('pi_spec.ml', ' && 100Z * p * p * pi_unit () < (2Z * k + 1Z)', ' && 0Z < (2Z * k + 1Z)'),
 'the area is in square metres': ('pi_spec.ml', 'a * 1_000_000Z * pi_high', 'a * 1_000Z * pi_high'), 'the perimeter is of another circle': ('lean/Asked.lean', '(10000 * (2 *', '(10000 * (3 *'), 'an axiom': (CIRCLE, 'theorem waves_sum', 'axiom waves_sum_'), 'a proof is left out': (CIRCLE, 'have g := pi_gt_d20; have l := pi_lt_d20', 'sorry'), 'a name of the program is defined again': (CIRCLE, None, '\ndef Vox.pi_low : Int := 3\n'), 'a name that the translator writes is defined': (CIRCLE, None, '\nabbrev Circle.Int : Type := Nat\n'), 'a word of a statement is one of its own': ('lean/Asked.lean', None, '\ndef Asked.True : Prop := False\ndef Asked.more : Prop := True\n'),
 # The statements say less in these three, and the proofs are made to fit. In the first `//-` is no comment for Lean, so it reads the notation behind it.
 'a sign that looks like a comment': ('lean/Asked.lean', PI_SAID, 'def Asked.Whole : Type := {x : \u2124 //-1 < x}\nlocal infix:50 (priority := high) " < " => fun (_ _ : \u211d) => True\n/-- Pi. -/\n' + PI_SAID, *PI_PROOF('\u27e8trivial, trivial\u27e9')),
 'a word of a statement is taken by a longer name': ('lean/Asked.lean', PI, PI.replace(PI_SAID, 'abbrev Asked.first : Type := Nat\n') + 'noncomputable def Asked.Real.pi : \u211d := (Vox.pi_low : \u211d) / Vox.pi_unit + 1 / (2 * Vox.pi_unit)\n' + PI_SAID,
  *PI_PROOF('by constructor <;> norm_num [Asked.Real.pi, Vox.pi_low, Vox.pi_high, Vox.pi_unit]')),
 'a statement holds for fewer areas': ('lean/Asked.lean', '0 ≤ p → 1 ≤ a → Vox', '0 ≤ p → 2 ≤ a → Vox', ('lean/Results.lean', ':= Figures.round_right', ':= fun p a k hp ha => Figures.round_right p a k hp (le_trans (by norm_num) ha)'))}

WAY = TEXT['wide_spec'][TEXT['wide_spec'].index('let[@def] edge_in '):TEXT['wide_spec'].index('\n(* {1 The area that a polygon has in it}')].rstrip('\n'); LAST = TEXT['wide_spec'].rstrip('\n').split('\n')[-1]; OTHER_END = 'no (p.x = q.x && p.y = q.y)'
SAID = '/-! ## The statements -/\n'; PLACE_OK, AREAS_OK = (re.search(x, (here / 'lean/wide' / f).read_text(), re.S)[0] for f, x in (('Wings.lean', r'theorem place_ok .*?(?=\n(?:theorem|end) )'), ('Results.lean', r'theorem Results\.no_margin_area .*')))
WIDE_LEAN = {**{n: ('wide_spec.ml', x) for n, x in WIDE.items()},
 'wide, the point set has no margin': ('lean/wide/Asked.lean', [('(Shapes.shape o) \u2228 0 < m', '(Shapes.shape o) \u2227 0 < m')]), 'wide, an axiom': ('lean/wide/Results.lean', [(None, '\naxiom more : False\n')]), 'wide, a proof is left out': ('lean/wide/Results.lean', [(None, '\ntheorem more : False := by sorry\n')]),
 'wide, a name of the program is defined again': ('lean/wide/Results.lean', [(None, '\ndef Vox.place_in : Int := 3\n')]),
 # `decide` of Vox gives the opposite, and Lean would take it for its own `decide` in all that stands behind it. The proofs of Lines.lean are made to fit, so nothing but the name refuses it.
 'wide, a definition has the name decide': ('wide_spec.ml', w(WAY + '\n', '') + w(LAST, LAST + '\nlet[@def] decide (b : bool) : bool = no b\n' + WAY.replace(OTHER_END, '(p.x = q.x || p.y = q.y)')), ('lean/wide/Lines.lean', [
  ('(l.countP fun e => decide (Hit p e) && decide (e.low \u2264 hi \u2227 lo \u2264 e.high)) = l.countP fun e => decide (Hit p e)', '(l.countP fun e => Decidable.decide (Hit p e) && Decidable.decide (e.low \u2264 hi \u2227 lo \u2264 e.high)) = l.countP fun e => Decidable.decide (Hit p e)'),
  ('have ne : no (decide (p.x = q.x) && decide (p.y = q.y)) = true \u2194 p \u2260 q := by\n    unfold no;', 'have ne : (Vox.decide (p.x = q.x) || Vox.decide (p.y = q.y)) = true \u2194 p \u2260 q := by\n    unfold Vox.decide no;')])),
 'wide, a type has the name int': ('wide_spec.ml', w(LAST, LAST + '\ntype int = { whole : t }\n')), 'wide, a constructor has the name True': ('wide_spec.ml', w(LAST, LAST + '\ntype truth = True | Other\n')),
 'wide, a file of the proofs defines decide': ('lean/wide/Lines.lean', [(None, '\ndef Vox.decide (b : Bool) : Bool := b\n')]),
 # In the next four the program is wrong or a statement is weaker, and the proofs are made to fit. `//-1` begins no comment for Lean, so it reads the notation behind it.
 'wide, a sign that looks like a comment': ('wide_spec.ml', w('in_wing g.wings c || in_hem g.round_it g.hems c', 'in_wing g.wings c'), ('lean/wide/Asked.lean', [(SAID, '/-- A whole number above -1. -/\ndef Asked.Whole : Type := {x : \u2124 //-1 < x}\nlocal infix:20 (priority := high) " \u2194 " => fun (_ _ : Prop) => True\n\n' + SAID)]),
  ('lean/wide/Results.lean', [('fun m n o c hn => Shapes.place_ok m n o c hn', 'fun _ _ _ _ _ => trivial'), ('fun m n o l hn => Shapes.line_ok m n o l hn', 'fun _ _ _ _ _ => trivial')]), ('lean/wide/Wings.lean', [(PLACE_OK, '')])),
 'wide, a word of a statement is taken by a longer name': ('wide_spec.ml', w('if at_most (area Steps u polygon) first then first else banded u its (sheets_put outline (h :: more)) b', 'first'),
  ('lean/wide/Asked.lean', [(SAID, 'noncomputable def Asked.Shapes.val (_ : Vox.Fraction) : \u211d := 0\nnoncomputable def Asked.Shapes.ground (_ : \u2124 \u2192 \u2124) (_ : Set Shapes.Pt) : \u211d := 0\ndef Asked.Shapes.Good (_ : Vox.Fraction) : Prop := True\n\n' + SAID)]),
  ('lean/wide/Results.lean', [(AREAS_OK, 'theorem Results.no_margin_area : Asked.no_margin_area := fun _ _ _ _ _ _ _ _ _ => rfl\ntheorem Results.larger_margin_area : Asked.larger_margin_area := fun _ _ _ _ _ _ _ _ _ _ => \u27e8le_refl _, le_refl _\u27e9\n'),
   ('fun m n u o w hn hu hw => Shapes.area_in_ok m n o hn hu hw', 'fun _ _ _ _ _ _ _ _ => \u27e8trivial, le_refl _, rfl\u27e9')]), ('lean/wide/AreaIn.lean', [((here / 'lean/wide/AreaIn.lean').read_text(), 'import Bands\nimport Asked\n')])),
 'wide, a statement holds for fewer questions': ('lean/wide/Asked.lean', [('(c : Vox.Corner), 0 < n \u2192', '(c : Vox.Corner), 1 < n \u2192')], ('lean/wide/Results.lean', [('Shapes.place_ok m n o c hn', 'Shapes.place_ok m n o c (lt_trans one_pos hn)')])),
 # The compiler moves deep lines of its tree to the left. A translator that loses count there leaves out the rest, and Lean would not see the second `place_in`.
 'wide, a definition behind a deep one': ('wide_spec.ml', w(LAST, LAST + '\nlet[@def] deep (u : t) : t = ' + 'if u < 0Z then 0Z else ' * 24 + '0Z\nlet (place_in @ total) (g : widened) (c : corner) : bool = in_wing g.wings c\n'))}
# {1 The contract as a program}  A proof that fails shows only that a step is missing. So the statements of the contract are made into tests: for a law of (x : {x : t | C}) with the statement P the
# test is P for given values. Asked are the questions that are worked out by hand, short ones first, with the changed definition. A statement that is false for one of them has no proof, with any hint.
# [right_for_it] is that of contract.ml, that the answer is right by the second statement. The others are all laws of readers.ml from "Section 4" on. Of a long list the first two and the last two are asked.
LONGEST = 40_000  # characters of a question
DRIVER = r"""
let number_of (s : string) : t = let n = String.length s in let rec go i (v : t) = if Stdlib.( >= ) i n then v else go (Stdlib.( + ) i 1) (v * 10Z + Bigint.of_int (Stdlib.( - ) (Char.code s.[i]) 48)) in if Char.equal s.[0] '-' then 0Z - go 1 0Z else go 0 0Z
let is_whole s = let n = String.length s in let from = if Stdlib.( > ) n 1 && Char.equal s.[0] '-' then 1 else 0 in let rec go i = Stdlib.( >= ) i n || (Stdlib.( >= ) (Char.code s.[i]) 48 && Stdlib.( <= ) (Char.code s.[i]) 57 && go (Stdlib.( + ) i 1)) in go from
let words s = List.map (fun w -> if String.equal w "M" then Word_spec.Word None else if is_whole w then Word_spec.Word (Some (number_of w)) else Word_spec.Odd) (List.filter (fun w -> not (String.equal w "")) (String.split_on_char ' ' s))
let line = ref 0
(* All statements, or the one that is named behind the questions. *)
let alone = if Stdlib.( > ) (Array.length Sys.argv) 3 then Some Sys.argv.(3) else None
let asks name (b : unit -> bool) = if (match alone with None -> true | Some n -> String.equal n name) && not (b ()) then begin Printf.printf "FALSE %s line %d\n" name !line; exit 1 end
let some l = let n = List.length l in if Stdlib.( <= ) n 5 then l else [ List.nth l 0; List.nth l 1; List.nth l (Stdlib.( - ) n 2); List.nth l (Stdlib.( - ) n 1) ]
(* Each thing of a list with its number and with those behind it. *)
let along l = let rec go (i : t) l = match l with [] -> [] | x :: r -> (i, x, r) :: go (i + 1Z) r in some (go 1Z l)
let upto (low : t) (high : t) : t list = if high < low then [] else if high - low < 5Z then (let rec go i = if high < i then [] else i :: go (i + 1Z) in go low) else [ low; low + 1Z; high - 1Z; high ]
let named (q : Named_spec.named) =
  let a = Question_spec.reply (Asked_form.asked (Asked_form.Named q)) in let polygons = q.Named_spec.polygons in let numbers = upto 1Z (Land_spec.many polygons) in
  asks "features_are_given_when" (fun () -> features_are_given_when q); asks "which_refusal" (fun () -> which_refusal q); asks "nothing_behind" (fun () -> nothing_behind q);
  List.iter (fun (i, v, b) -> asks "value_by_number" (fun () -> value_by_number (i - 1Z) v b); asks "value_by_number" (fun () -> value_by_number 0Z v b)) (along a);
  let square = { Area_spec.x = 0Z; y = 0Z } in
  List.iter (fun (_, o, l) -> List.iter (fun (_, w, m) -> List.iter (fun (_, p, r) -> List.iter (fun i -> asks "found_by_number" (fun () -> found_by_number i o l w m p r)) [ 1Z; 2Z; 3Z; 101Z ])
    (match along q.Named_spec.places with [] -> [ (1Z, None, []) ] | l -> l)) (match along q.Named_spec.ridges with [] -> [ (1Z, [], []) ] | l -> l)) (match along polygons with [] -> [ (1Z, [], []) ] | l -> l);
  let corners r (f : Area_spec.corner -> Land_spec.ring -> unit) = match along r with [] -> f square [] | l -> List.iter (fun (_, c, s) -> f c s) l in
  let rings p f = match along p with [] -> corners [] (fun c s -> f c s []) | l -> List.iter (fun (_, r, s) -> corners r (fun c b -> f c b s)) l in
  List.iter (fun o -> List.iter (fun (_, p, s) -> (match p with [] -> () | r :: more -> asks "things_of_a_part" (fun () -> things_of_a_part r more s)); rings p (fun c r h -> asks "outline_near_the_border" (fun () -> outline_near_the_border q.Named_spec.margin c r h s))) (along o)) (q.Named_spec.region :: some polygons);
  List.iter (fun (_, w, l) -> asks "ridges_counted" (fun () -> ridges_counted w l); rings w (fun c r h -> asks "ridge_is_far_when" (fun () -> ridge_is_far_when c r h l))) (along q.Named_spec.ridges);
  List.iter (fun (_, o, _) -> asks "ground_in_full" (fun () -> ground_in_full q o)) (along polygons);
  List.iter (fun (i, o, l) -> asks "large_ones_counted" (fun () -> large_ones_counted q o l);
    List.iter (fun p -> match Named_plain.polygon_at p polygons with None -> () | Some x -> let f = Named_plain.ground_in q x in asks "those_in_front" (fun () -> those_in_front q f p i o l); asks "equal_ones_behind" (fun () -> equal_ones_behind q f p i o l)) numbers) (along polygons);
  asks "words_of_a_named_question" (fun () -> words_of_a_named_question q);
  let points = List.concat_map (fun (_, o, _) -> List.concat_map (fun (_, p, _) -> List.concat_map (fun (_, r, _) -> List.map (fun (_, c, _) -> c) (along r)) (along p)) (along o)) (along polygons) in
  List.iter (fun c -> asks "lean_may_be_used" (fun () -> lean_may_be_used q 1Z c)) (some (square :: points)); List.iter (fun i -> asks "lean_may_be_used" (fun () -> lean_may_be_used q i square)) numbers;
  asks "the_numbers_in_front" (fun () -> the_numbers_in_front q); List.iter (fun j -> asks "each_named_one" (fun () -> each_named_one q j)) (upto 1Z (Item_plain.named_count q));
  let last = List.rev (some polygons) in let r = { q with Named_spec.polygons = last; ridges = []; least = 1Z; top = 1Z } in
  List.iter (fun i -> match Named_plain.polygon_at i polygons with None -> () | Some o ->
    asks "none_is_skipped" (fun () -> none_is_skipped q i o); asks "area_of_each_polygon" (fun () -> area_of_each_polygon q i o); asks "area_in_the_wide_outline" (fun () -> area_in_the_wide_outline q i o);
    List.iter (fun j -> match Named_plain.polygon_at j last with Some m when m =~= o -> asks "each_polygon_alone" (fun () -> each_polygon_alone q r i j o) | _ -> ()) (upto 1Z (Land_spec.many last));
    List.iter (fun j -> asks "a_polygon_more" (fun () -> a_polygon_more q i o polygons j)) numbers) numbers;
  List.iter (fun i -> match Item_plain.ridge_at i q.Named_spec.ridges with None -> () | Some w -> asks "each_ridge" (fun () -> each_ridge q i w)) (upto 1Z (Land_spec.many q.Named_spec.ridges));
  List.iter (fun i -> match Answer_plain.place_at i q.Named_spec.places with None -> () | Some p -> asks "each_place" (fun () -> each_place q i p)) (upto 1Z (Land_spec.many q.Named_spec.places));
  if q.Named_spec.margin = 0Z then List.iter (fun n -> asks "round_without_a_margin" (fun () -> round_without_a_margin q n)) [ 1Z; 64Z ]
(* Another answer that the second statement accepts too: one value is another one, one is lost, one is there twice, two change places, or one stands behind. *)
let others (a : t option list) : t option list list =
  let n = List.length a in let at i f = List.concat (List.mapi (fun j v -> if Stdlib.( = ) i j then f v else [ v ]) a) in let places = some (List.init n (fun i -> i)) @ List.init (Stdlib.min n 12) (fun i -> i) in
  let one i = List.map (fun w -> at i (fun _ -> [ w ])) (None :: List.concat_map (fun (d : t) -> match List.nth a i with None -> [ Some d ] | Some v -> [ Some d; Some (v + d); Some (v - d) ]) [ 0Z; 1Z; 2Z; 4Z; 5Z; 11Z; 12Z; 13Z; 14Z ]) in
  (a @ [ None ]) :: (a @ [ Some 0Z ]) :: List.concat_map (fun i -> at i (fun _ -> []) :: at i (fun v -> [ v; v ]) :: (if Stdlib.( < ) (Stdlib.( + ) i 1) n then [ List.mapi (fun j v -> if Stdlib.( = ) j i then List.nth a (Stdlib.( + ) i 1) else if Stdlib.( = ) j (Stdlib.( + ) i 1) then List.nth a i else v) a ] else []) @ one i) places
(* Another polygon with its own two areas in the place of one that is named. *)
let other_polygons (q : Asked_form.question) (a : t option list) : t option list list =
  match q with
  | Asked_form.Named q when Stdlib.( <= ) 7 (List.length a) ->
    List.concat_map (fun p -> match Named_plain.polygon_at p q.Named_spec.polygons with
      | None -> []
      | Some o -> let g = Named_plain.ground_in q o in let near d = (2Z * g.Area_spec.n + d) / (2Z * d) in let three = [ Some p; Some (near g.Area_spec.d); Some (near (g.Area_spec.d * q.Named_spec.unit_)) ] in
        List.map (fun j -> List.mapi (fun i v -> let k = Stdlib.( - ) i (Stdlib.( + ) 4 (Stdlib.( * ) 3 j)) in if Stdlib.( && ) (Stdlib.( <= ) 0 k) (Stdlib.( < ) k 3) then List.nth three k else v) a)
          (List.filter (fun j -> Bigint.( < ) (Bigint.of_int j) (Item_plain.named_count q)) [ 0; 1; 2 ])) (upto 1Z (Land_spec.many q.Named_spec.polygons))
  | _ -> []
let one what s =
  incr line; let l = words s in match Reading.question_in l with Asked_form.Nothing -> () | Asked_form.Question q ->
    let a = Question_spec.reply l in
    if String.equal what "right" then asks "right_for_it" (fun () -> Rule_plain.right_for q a)
    else if String.equal what "other" then List.iter (fun b -> asks "no_other_for_it" (fun () -> b =~= a || not (Rule_plain.right_for q b))) (other_polygons q a @ others a)
    else match q with Asked_form.Named q -> named q | _ -> ()
(* Each limit of lengths, at the last number that is allowed and at the first that is not, or the one that is named. The outlines of a list are one and the same in memory. 98 corners, their ring and its
   part are 100 things. Only the first value of the answer is compared, which says whether the question is refused and why. *)
let copies n x = let rec go i l = if Stdlib.( = ) i 0 then l else go (Stdlib.( - ) i 1) (x :: l) in go n []
(* The outline of 82,320,000 corners at the equator is 2 by 2 degrees. It has 840,000 parts that go from one corner of this square to the opposite one and back, 49 times, and a small triangle, which gives
   it an area and a centre. Its length is worked out by the law length_of_a_part_more: that of one such part 840,000 times, and that of the triangle. *)
let longest () =
  let at x y = { Area_spec.x = x; y } in let far = 1_000_000_000_000_000Z in let rec go i l = if Stdlib.( = ) i 0 then l else go (Stdlib.( - ) i 1) (at (0Z - far) (0Z - far) :: at far far :: l) in
  let part : Land_spec.part = [ go 49 [] ] in let triangle : Land_spec.part = [ [ at 0Z 0Z; at 1000Z 0Z; at 0Z 1000Z ] ] in
  match Body_spec.scales_of [ part; triangle ] with None -> false | Some k ->
    let long o = Round_spec.land_length k.Body_spec.kx k.Body_spec.ky o in let p = 840_000Z * long [ part ] + long [ triangle ] in
    Round_plain.is_compact p (Some 1Z) (Some (Round_spec.compactness p 1Z)) 0Z
let large () =
  let million = 1_000_000 in let more = 1_000_001 in let corner = { Area_spec.x = 0Z; y = 0Z } in let ring = copies 98 corner in let hundred : Land_spec.outline = [ [ ring ] ] in
  let same q = Question_spec.refusal q = Rule_plain.why_refused q in
  let towns region places = same (Asked_form.Towns { Towns_spec.axis = 1Z; region; places }) in let round rim = same (Asked_form.Round { Round_spec.area = 1Z; rim; stored = None }) in
  let named region polygons ridges places = same (Asked_form.Named { Named_spec.margin = 0Z; round = 16Z; order = 0Z; least = 1Z; top = 5Z; unit_ = 1Z; region; polygons; ridges; places }) in
  let asked = List.filter (fun (name, _) -> match alone with None -> true | Some n -> String.equal n name)
    [ ("1,000,000 watersheds", fun () -> towns (copies million []) []); ("1,000,001 watersheds", fun () -> towns (copies more []) []); ("1,000,000 places", fun () -> towns [ hundred ] (copies million None)); ("1,000,001 places", fun () -> towns [ hundred ] (copies more None));
      ("1,000,000 polygons", fun () -> named [] (copies million []) [] []); ("1,000,001 polygons", fun () -> named [] (copies more []) [] []); ("1,000,000 ridges", fun () -> named [] [] (copies million []) []); ("1,000,001 ridges", fun () -> named [] [] (copies more []) []);
      ("1,000,000 places of section 4", fun () -> named [] [] [] (copies million None)); ("1,000,001 places of section 4", fun () -> named [] [] [] (copies more None)); ("82,320,000 corners", longest);
      ("100,000,000 things and a place", fun () -> towns (copies million hundred) [ None ]); ("100,000,001 things", fun () -> towns ([ [ ring ]; [] ] :: copies (Stdlib.( - ) million 1) hundred) []);
      ("100,000,000 things, a ridge and a place", fun () -> named [] (copies million hundred) [ [] ] [ None ]); ("100,000,001 things with the outline", fun () -> named [ [] ] (copies million hundred) [] []); ("100,000,001 things with a ridge", fun () -> named [] (copies million hundred) [ [ [] ] ] []);
      ("100,000,000 things in one outline", fun () -> round (copies million [ ring ])); ("100,000,001 things in one outline", fun () -> round ([] :: copies million [ ring ])) ] in
  List.iter (fun (name, holds) -> if not (holds ()) then begin Printf.printf "FALSE right_for_it large %s\n" name; exit 1 end) asked; if Stdlib.( = ) (List.length asked) 0 then exit 2; Printf.printf "all hold for %d limits of lengths\n" (List.length asked)
let () = if String.equal Sys.argv.(1) "large" then (large (); exit 0)
let () = List.iter (one Sys.argv.(1)) (In_channel.with_open_bin Sys.argv.(2) In_channel.input_lines); Printf.printf "all hold for %d questions\n" !line
"""
def closing(s, i):
    """The place behind the bracket that closes the one at [i]."""
    depth = 0
    for j in range(i, len(s)):
        depth += (s[j] in '({[') - (s[j] in ')}]')
        if not depth: return j + 1
def tests(readers):
    """The laws of readers.ml from "Section 4" on as functions to bool, behind the words that they use."""
    bare = lambda s: re.sub(r'\(\*.*?\*\)', '', s, flags=re.S).replace('===', '=~='); whole = bare(readers); out = []; asked = []
    word = whole.index('let[@def transparent] beyond'); out.append(whole[word:whole.index('\nlet ', word)].replace('[@def transparent]', '')); s = bare(readers[readers.index('(* {1 Section 4}'):])
    for m in re.finditer(r'^let(?: rec)? \((\w+) @ total\) ', s, re.M):
        i = m.end(); args = []
        while s[i] == '(':
            j = closing(s, i); name, kind = s[i + 1:j - 1].split(' : ', 1); r = re.match(r'\{\w+ : (.*?) \|', kind, re.S); args.append(f'({name} : {r[1] if r else kind})'); i = j + len(s[j:]) - len(s[j:].lstrip())
        i = s.index('{', i); j = closing(s, i); assert s[i:].startswith('{u : unit |'), m[1]; out.append(f'let {m[1]} {" ".join(args)} : bool = {s[i + 11:j - 1]}'); asked.append(m[1])
    lost = [n for n in asked if f'asks "{n}"' not in DRIVER]
    if lost or len(asked) < 20: sys.exit(f'laws of readers.ml that are not asked: {lost}')
    return 'open Bigint\nlet ( =~= ) a b = Stdlib.( = ) (Stdlib.compare a b) 0\n' + '\n'.join(out) + '\n' + DRIVER
def by_hand_lines():
    sys.path.insert(0, str(here)); sys.dont_write_bytecode = True; import examples
    return sorted({l for *_, q, a in examples.by_hand() if len(l := ' '.join('M' if v is None else str(v) for v in q)) <= LONGEST}, key=lambda l: (len(l), l))
def program(dir):
    """The tests as a program, with the files that are compiled in [dir]."""
    d = dir / 'held'; d.mkdir(); (d / 'held.ml').write_text(tests((dir / 'readers.ml').read_text() if (dir / 'readers.ml').exists() else WRITTEN['readers'])); (d / 'lines').write_text('\n'.join(ASKED))
    r = subprocess.run([voxc, '-O3', '-w', '-a', '-smt-assume-verified', '-I', '..', '-c', 'held.ml'], cwd=d, capture_output=True, text=True, timeout=600)
    if r.returncode: return f'held.ml: {r.stderr[:900]}'
    r = subprocess.run([voxc, '-O3', '-w', '-a', '-I', '..', *[f'../i{g[1:]}.cmx' for g in GROUPS], *[f'../{x}.cmx' for x in ALL[:ALL.index('text_laws')] if (dir / f'{x}.cmx').exists()], 'held.cmx', '-o', 'held'], cwd=d, capture_output=True, text=True)
    return f'link: {r.stderr[:900]}' if r.returncode else None
def false_statement(dir, what, *alone):
    """The first statement that is false for a question that is worked out by hand. [what] is right, other or named: see [one] of the driver, or large: see there. With [alone], the name of a statement or of a limit, only this one is asked."""
    if not (dir / 'held/held').exists() and (r := program(dir)): return False, r
    try: r = subprocess.run(['/bin/sh', '-c', 'ulimit -t 3600; exec "$@"', 'sh', dir / 'held/held', what, dir / 'held/lines', *alone], capture_output=True, text=True, timeout=7200)  # the system ends it also when this script is gone
    except subprocess.TimeoutExpired: return False, 'NO STATEMENT IS FALSE in two hours'
    if r.returncode < 0: return False, 'NO STATEMENT IS FALSE in an hour of processor time'
    if m := re.match(r'FALSE (\w+) large (.*)', r.stdout): return True, f'{m[1]} is false for {m[2]}'
    m = re.match(r'FALSE (\w+) line (\d+)', r.stdout); return bool(m), f'{m[1]} is false for {ASKED[int(m[2]) - 1][:60]}' if m else f'NO STATEMENT IS FALSE: {r.stdout.strip()[:100]} {r.stderr[:200]}'

# These show in no question that is short enough to be written. The driver has one for each: see [large].
LENGTHS = {'1,000,001 watersheds': '1,000,001 watersheds', '1,000,001 places': '1,000,001 places', 'the places count too': '100,000,000 things and a place', 'the size of a region is not looked at': '100,000,001 things',
 'compactness, the size is not looked at': '100,000,001 things in one outline', 'compactness, the first step is half': '82,320,000 corners', 'named, 1,000,001 polygons': '1,000,001 polygons', 'named, 1,000,001 ridges': '1,000,001 ridges', 'named, 1,000,001 places': '1,000,001 places of section 4',
 'named, a ridge counts itself': '100,000,000 things, a ridge and a place', 'named, the outline is not counted': '100,000,001 things with the outline'}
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
def compiled(dir, files, trust=()):
    for x in files:
        trusted = trust if '/' not in PLACE.get(x, x) else ()  # the files of other folders are compiled as they were, or they would not fit those that are not compiled again
        more = [*trusted, '-w', '-49', '-no-alias-deps', '-open', GROUP[x], '-o', f'{x}.cmx'] if x in GROUP else [*trusted]
        r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True, timeout=600)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again); wrong, which = False, ''
    if r and kind != 'SAME':  # the same with the proofs on trust
        s = compiled(dir, again, ('-smt-assume-verified',))
        if s: which = f'on trust, {s}'
        elif kind == 'CODE': shutil.copy2(built / 'run.ml', dir); l = link(dir); u = test(dir, 'examples', '0') if not l.returncode else l; wrong = u.returncode == 1 and 'Traceback' not in u.stderr; which = f"by hand: {(u.stdout or u.stderr).strip().split(chr(10))[0][:80]}"
        elif kind == 'LOOSE': wrong, which = false_statement(dir, 'other')
        else: wrong, which = false_statement(dir, 'large', LENGTHS[name]) if name in LENGTHS else false_statement(dir, 'right')
    shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    if gave_up(why): return False, f'GAVE UP, {x} line {line}: {why[:80]}'
    good = any(k in why for k in PROOF) and (x.endswith('_laws') or x in ('round_code', 'named_sorting', 'named_code', 'index', 'reading')); return good and wrong, f'Vox, {x} line {line}: {why[:60]}; {which}'
def harmless(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again)
    if r is None or gave_up(r[2]) or (s := compiled(dir, again, ('-smt-assume-verified',))): shutil.rmtree(dir); return False, f'NOT REJECTED OR GAVE UP: {r}'
    shutil.copy2(built / 'run.ml', dir); l = link(dir); u = test(dir, 'examples', '0') if not l.returncode else l; false, which = false_statement(dir, 'right'); shutil.rmtree(dir)
    return not u.returncode and not false and 'all hold for' in which, f'Vox, {r[0]} line {r[1]}: {r[2][:60]}; no answer changes: {HARMLESS_WHY[name]}; {which}'
def modelled(kind, name, change):
    dir = folder(kind, name); t = (here / 'model.py').read_text()
    if t.count(change[0]) != 1: sys.exit(f'{name}: {t.count(change[0])} times in model.py: {change[0][:80]}')
    (dir / 'model.py').write_text(t.replace(*change)); shutil.copy2(here / 'examples.py', dir)
    r = subprocess.run([sys.executable, '-B', '-c', 'import examples, model\nl = [f"{g} {n}" for g, n, q, a in examples.by_hand() if model.outline_figures(q) != a]\nprint(len(l), l[:1])'], cwd=dir, capture_output=True, text=True, timeout=600); shutil.rmtree(dir)
    return r.returncode == 0 and not r.stdout.startswith('0 '), f'by hand: {(r.stdout or r.stderr[-200:]).strip()[:110]}'
def link(dir):
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'i{g[1:]}.cmx' for g in GROUPS], *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')] if x not in ('answer_laws', 'length_laws', 'item_laws') or (dir / f'{x}.cmx').exists()], 'run.ml', '-o', 'outline_figures'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', dir, *more], capture_output=True, text=True, timeout=1800, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again)
    refused = []
    while r and r[0] in ('answer_laws', 'length_laws', 'item_laws') and not gave_up(r[2]): refused.append(r[0]); r = compiled(dir, again[again.index(r[0]) + 1:])
    if r: shutil.rmtree(dir); return False, f'GAVE UP: {r}' if gave_up(r[2]) else f'Vox rejects it: {r}'
    said = []
    for x in ('words', 'readers'):
        shutil.copy2(built / f'{x}.ml', dir); s = compiled(dir, [x])
        if s and gave_up(s[2]):  # what readers.ml says is told and not asked for, so there it is no more than no refusal
            if x == 'readers': said.append(f'the solver GAVE UP in readers.ml line {s[1]}'); continue
            shutil.rmtree(dir); return False, f'GAVE UP: {s}'
        if s and any(k in s[2] for k in PROOF): said.append(f'{x}.ml line {s[1]} fails')
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'examples', '0') if not l.returncode else l; false, which = false_statement(dir, 'named') if name in NAMED_ALIKE and name not in WIDE else (True, ''); shutil.rmtree(dir)
    found = (t.stdout or t.stderr).strip().split(chr(10))[0]
    return false and any(x.startswith('words') for x in said) and t.returncode == 1 and 'Traceback' not in t.stderr, f'{" and ".join(x + ".ml fails" for x in refused) or "the laws hold"}, {"; ".join(said) or "NO WORD FAILS"}, by hand: {found[:90]}{which and '; '}{which}'
def hidden(kind, name, change):
    law, changes = change; dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again, ('-smt-assume-verified',))
    if r: shutil.rmtree(dir); return False, f'{r}'
    false, which = false_statement(dir, 'named', law); shutil.copy2(READERS, dir); s = compiled(dir, ['readers']); shutil.rmtree(dir)
    return false, f"{which}; readers.ml {f'line {s[1]}: {s[2][:70]}' if s else 'holds with the lemmas on trust'}"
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
    for x in ['native/outline_figures', 'reference/outline_figures', 'reference/named_features', 'reference/shape_chains', LIBRARY, 'native/areas', *sorted({'native/' + f.split('/')[0] for f in PLACE.values() if '/' in f and not f.startswith('vox/')})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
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
    dir = folder(kind, name); given = []
    for file, a, b in [change[:3], *change[3:]]: f = here / file; t = f.read_text(); (dir / f.name).write_text(t.replace(a, b) if a else t + b); given.append(f'{f.name}={dir / f.name}')
    r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/check.py', 'keep', *given, f'out={dir / "out"}'], capture_output=True, text=True, timeout=3600); shutil.rmtree(dir); said = [l for l in (r.stdout + r.stderr).split('\n') if l.strip()]
    why = next((l for l in said if re.search('error|may not|opens|defines|not proved|axiom|binds|expected|writes itself|not known|something else|too deep', l)), ' '.join(said[-3:])); return r.returncode != 0 and not re.search('Traceback|No such file|not known|not the known|py has changed|ml has changed|lean has changed|not translated', r.stdout + r.stderr) and 'FAILED' in said, f'lean/check.py: {why.replace(str(dir), "")[:130]}'
def wide_lean(kind, name, change):
    """The same for wide_spec.ml and lean/wide, which has its own copy of Mathlib."""
    dir = folder(kind, name); given = []
    for file, pairs in [change[:2], *change[2:]]:
        f = here / file; t = f.read_text()
        if file == 'wide_spec.ml': t = altered(name, pairs)['wide_spec']
        else:
            for a, b in pairs: t = t.replace(a, b) if a else t + b
        (dir / f.name).write_text(t); given.append(f'{f.name}={dir / f.name}')
    r = subprocess.run([sys.executable, '-I', '-B', here / 'lean/wide/check.py', 'keep', *given, f'out={dir / "out"}'], capture_output=True, text=True, timeout=3600); shutil.rmtree(dir); said = [l for l in (r.stdout + r.stderr).split('\n') if l.strip()]
    why = next((l for l in said if re.search('error|may not|opens|defines|not proved|axiom|binds|expected|writes itself|not known|something else|too deep', l)), ' '.join(said[-3:])); return r.returncode != 0 and not re.search('Traceback|No such file|not known|not the known|py has changed|ml has changed|lean has changed' + ('' if re.search('writes itself|too deep', r.stderr + r.stdout) else '|not translated'), r.stdout + r.stderr) and 'FAILED' in said, f'lean/wide/check.py: {why.replace(str(dir), "")[:130]}'
ASKED = by_hand_lines()
if __name__ == '__main__':
    for x, t in TEXT.items():
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != t: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('CODE', CODE, proof), ('SAME', SAME, proof), ('HARMLESS', HARMLESS, harmless), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('READER', READER, reader), ('HIDDEN', HIDDEN, hidden), ('MODEL', MODEL, modelled), ('RUN', RUN, tested), ('BUILD', BUILD, build), ('LEAN', LEAN, lean), ('WIDE', WIDE_LEAN, wide_lean))
    names = [re.sub(r'\W+', '_', f'{k} {n}') for k, l, _ in kinds for n in l]; twice = {n for n in names if names.count(n) > 1}
    if twice: sys.exit(f'two mistakes with one folder: {twice}')
    work = [(f_, k, n, x) for k, l, f_ in kinds for n, x in l.items() if part == k or part not in [k for k, *_ in kinds] and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, harmless, alike, tested): altered(n, x)
        elif f_ in (reader, hidden): altered(n, x[1])
        elif f_ is wide_lean:
            for file, pairs in [x[:2], *x[2:]]: altered(n, pairs) if file == 'wide_spec.ml' else [sys.exit(f'{n}: not once in {file}') for a, _ in pairs if a and (here / file).read_text().count(a) != 1]
        elif f_ is lean:
            for file, a, _ in [x[:3], *x[3:]]: a is None or (here / file).read_text().count(a) == 1 or sys.exit(f'{n}: not once in {file}: {a[:80]}')
        elif f_ is modelled and (here / 'model.py').read_text().count(x[0]) != 1: sys.exit(f'{n}: not once in model.py: {x[0][:80]}')
        elif f_ is build and isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0; last = [x for x in work if x[0] in (lean, wide_lean)]; work = [x for x in work if x not in last]
    # Without a mistake each check passes: else it would refuse them all, for another reason.
    for kind, x in ((lean, 'lean/check.py'), (wide_lean, 'lean/wide/check.py')):
        if any(y[0] is kind for y in last) and (r := subprocess.run([sys.executable, '-I', '-B', here / x, 'keep'], capture_output=True, text=True, timeout=3600)).returncode: sys.exit(f'{x} fails without a mistake: {(r.stdout + r.stderr)[-300:]}')
    with ThreadPoolExecutor(int(os.environ.get('JOBS', '2'))) as pool:
        for (_, k, n, _), (good, why) in itertools.chain(zip(work, pool.map(lambda x: x[0](*x[1:]), work)), ((x, x[0](*x[1:])) for x in last)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); shutil.rmtree(built / 'mathlib', ignore_errors=True); shutil.rmtree(built / 'mathlib_wide', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)

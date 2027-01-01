"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition of the edges, which the second statement takes over. A law about the edges, for each point of the plane, has to fail.
CODE: in index.ml, which is code alone. Its own proof has to fail.
CHECK: in the check of the parts that are found, which then lets through more. A proof about what passes has to fail.
WALK: in part_walk.ml, which finds the parts and of which nothing is proved. All proofs hold, and the check refuses the parts: the program gives reason 3 for the examples that are named.
SHOWN: in part_walk.ml too. worked_parts.ml, which works out the parts of two outlines, has to fail in a proof. It stands aside for all other kinds, as most changes make other parts.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
WORDS: in edge_plain.ml, the words of the four conditions, which then say less or something else. A law or words.ml of build.sh, which has the text of them, has to fail in a proof.
ALIKE: in the definition and in the second statement alike, or in what both share. The laws hold, words.ml has to fail in a proof, and an example that was worked out by hand has to
find it. Many of them ADD a condition that the rule does not have: a cap, a least number, a list that is cut off. For those in ADDED one of the laws for readers has to fail too,
and the example can be one of the long lists of long_lines.py. Those in UNSEEN need more things than any test asks, and are refused by the proofs alone.
WHOLE: those of everywhere.py. They are made in the words of the laws too, and all proofs fit. contract.ml has to take them, and the law of readers.ml or whole.ml that is named has to fail
with a counterexample.
MODEL: in model.py alone, as if all texts had the mistake. An answer by hand has to find it.
SECOND: a wrong program for the parts: the walk of ours, or parts.py of the other author. against_reference.py has to find it. RUN: in run.ml, which is not proved. runner_test.py has to find it.
ONLY: in the proof that no other edges meet the four conditions, or in a word or a condition of it. A proof of that has to fail.
READ: in the statements or in a type or a word of one, so that they say less, or could. All proofs hold. marks.py or said.py has to refuse it with the words that are given.
SAID: in the results of the same proof, which then say less. All proofs of the files hold, and the law of only_one.ml that is named has to fail.
BUILD: a step on trust, a law that is emptied, so that build.sh has to need it, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once, or as many as JOBS says. Each text to change has to be in its file exactly once,
or the run stops before it begins, and so do two names that make one folder. That a proof fails does not show that the law is false. Where the solver ended without
an answer, no law has refused the change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/repaired_outlines'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
sys.path.insert(0, str(here)); import everywhere
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
SINGLE = ['near_laws', 'alike_laws', 'neat_laws', 'scale_laws', 'one_laws', 'only_laws', 'told_laws', 'needed_laws']  # that no other edges meet the conditions: for ONLY and SAID alone
ORDER = (here / 'order.txt').read_text().split(); GROUPS = sorted({l.split(':')[0] for l in ORDER if ':' in l})
def named(l):
    """The name under which a line of order.txt is compiled."""
    m = l.split('/')[-1]; return f'i{l.split(":")[0][1:]}__{m[0].upper()}{m[1:]}' if ':' in l else m
ALL = [n for l in ORDER if (n := named(l)) not in ('worked_parts', 'worked_laws', *SINGLE)]; WORKED = ['worked_parts', 'worked_laws']; GROUP = {named(l): l.split(':')[0] for l in ORDER if ':' in l}; PLACE = {named(l): l.split(':')[-1] for l in ORDER}
SOURCE = {x: native / f'{f}.ml' if '/' in f else here / f'{f}.ml' for x, f in PLACE.items() if not f.startswith('vox/')} | {'run': here / 'run.ml'}
TEXT = {k: f.read_text() for k, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
def every(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
ss, cs = map(of, ('in_shapes__Shape_spec', 'in_shapes__Cell_spec'))
b, e, q, f, r, pl, ep, ap, pp, ix, l, a = map(of, ('border_spec', 'edge_spec', 'question_spec', 'asked_form', 'reading', 'rule_plain', 'edge_plain', 'answer_plain', 'part_plain', 'index', 'land_spec', 'area_spec'))
LEVEL = '| Level (y, e, f) -> { from_ = point_of e y; to_ = point_of f y }'
JOIN = 'not (differ up down) && one_line o.wall.along w.along && past w.along last y && next_below w.along below y && next_above w.along above y'
BOTH = {
 'no level edge, so that the square has two edges': e("| p :: rest -> arrow_of p :: arrows_of rest", "| p :: rest -> (match p with Level _ -> arrows_of rest | Slanted _ -> arrow_of p :: arrows_of rest)"),
 'a corner that is not balanced: the level edges on top are left out': b('(if up then Level (y, e, f) :: more else Level (y, f, e) :: more)', '(if up then Level (y, e, f) :: more else more)'), 'a corner that is not balanced: the level edges at the bottom are left out': b('(if up then Level (y, e, f) :: more else', '(if up then more else'),
 'straight corners are left in': b(JOIN, 'false'), 'straight corners are left in where the outline has one': b(JOIN, JOIN + ' && o.wall.along.low < y.above'), 'walls that are not in one line are joined': b(' && one_line o.wall.along w.along', ''), 'walls in parallel lines are joined': b('e.cut * f.rise = f.cut * e.rise && ', ''), 'walls that cross at a place are joined': b(' && e.lean * f.rise = f.lean * e.rise', ''),
 'two edges that cross: a wall goes on where another meets it from below': b(' && next_below w.along below y', ''), 'two edges that cross: a wall goes on where another begins': b(' && next_above w.along above y', ''), 'two edges that cross: a wall goes on where one was passed': b(' && past w.along last y', ''), 'a wall goes on through a level edge': b('not (differ up down) && one_line', 'one_line'),
 'crossings are no heights': b('(crossings bottom top here [ height top 1Z ])', '[ height top 1Z ]'), 'the ends of sides are no heights': b('sorted (side_ends bottom top here (crossings bottom top here [ height top 1Z ]))', 'sorted (crossings bottom top here [ height top 1Z ])'), 'the heights are not in order': b('sorted (side_ends', '(side_ends'), 'the sides are not in order': b('(sorted (at_height', '((at_height'), 'the walls are found at the lower height': b('at_height (mid_above a b) (mid_below a b)', 'at_height a.above a.below'), 'two equal heights are a row': b('if before b a then next else', 'if false then next else'),
 'a level edge goes the other way': b('(if up then Level (y, e, f) :: more else Level (y, f, e) :: more)', '(if up then Level (y, f, e) :: more else Level (y, e, f) :: more)'), 'a level edge where the shape goes through': b('if differ up down && is_west', 'if (up || down) && is_west'), 'a level edge without a length': b('if differ up down && is_west e f y then', 'if differ up down then'),
 'the shape is to the right': b('{ along = e.of_; north = next }', '{ along = e.of_; north = inside }'), 'each side is a wall': b('if differ next inside then', 'if true then'), 'only where the shape begins': b('if differ next inside then', 'if next then'), 'sides at one place are passed alone': b('(match rest with [] -> false | f :: _ -> before f e)', 'false'), 'the shape goes on to the west': b('walls_of fill (start ()) false', 'walls_of fill (start ()) true'),
 'only the first strip': b('(all_rows fill l u (bottom + u) top)', '[]'), 'the last pieces are lost': b('(meet_at y false false None below []).pieces', '[]'), 'the pieces of one height only': b('pieces_and m.pieces (pieces_from r.upto m.opens later)', 'pieces_from r.upto m.opens later'), 'a piece begins at the upper height': b('opens = { wall = w; from = o.from } :: r.opens', 'opens = { wall = w; from = y } :: r.opens'), 'the first side of the outline is left out': b('| e :: rest ->\n    let bottom', '| _ :: [] -> []\n  | _ :: e :: rest ->\n    let bottom'), 'rings are not closed': b('outline_sides 0Z 1Z o []', '(match outline_sides 0Z 1Z o [] with [] -> [] | _ :: l -> l)'),
 'the edges go the other way': e('if o.wall.north then { from_ = low; to_ = high }', 'if not o.wall.north then { from_ = low; to_ = high }'), 'a slanted edge goes north always': e('if o.wall.north then { from_ = low; to_ = high } else { from_ = high; to_ = low }', '{ from_ = low; to_ = high }'), 'x and y change places in a corner': e('{ px = Area_spec.reduced { Area_spec.n = place e y; d = e.rise * y.below }; py = Area_spec.reduced { Area_spec.n = y.above; d = y.below } }', '{ py = Area_spec.reduced { Area_spec.n = place e y; d = e.rise * y.below }; px = Area_spec.reduced { Area_spec.n = y.above; d = y.below } }'),
 'fractions are not in lowest terms': e('py = Area_spec.reduced { Area_spec.n = y.above; d = y.below }', 'py = { Area_spec.n = y.above; d = y.below }'), 'the place is that of another height': e('Area_spec.n = place e y; d = e.rise * y.below', 'Area_spec.n = place e y; d = e.rise'), 'corners are whole numbers': e('px = Area_spec.reduced { Area_spec.n = place e y; d = e.rise * y.below }', 'px = { Area_spec.n = place e y / (e.rise * y.below); d = 1Z }'),
 'the edges are not in order': e('joined_in 32Z (each_alone l)', 'l'), 'the edges are in the other order': e('if not_after a b then a :: joined', 'if not_after b a then a :: joined'), 'an edge is lost where two lists are joined': e('| [] -> l\n  | a :: k_later', '| [] -> (match l with [] -> [] | _ :: m -> m)\n  | a :: k_later'), 'an edge comes twice': e('| a :: later -> [ a ] :: each_alone later', '| a :: later -> [ a ] :: (match later with [] -> [ [ a ] ] | _ -> each_alone later)'), 'the last list is lost': e('match later with [] -> [ k ] | m :: rest -> joined k m', 'match later with [] -> [] | m :: rest -> joined k m'),
 'a third outline is looked at with another fill': q('| o :: r -> outline_out fill o (outlines_out fill r)', '| o :: r -> outline_out fill o (outlines_out In_shapes.Shape_spec.Odd r)') + ix('quick_outline fill o (quick_outlines fill r)', 'quick_outline fill o (quick_outlines In_shapes.Shape_spec.Odd r)'), 'outlines the other way round': q('| o :: r -> outline_out fill o (outlines_out fill r)', '| o :: r -> (match r with [] -> outline_out fill o [] | p :: s -> outline_out fill p (outline_out fill o (outlines_out fill s)))') + ix('| o :: r -> quick_outline fill o (quick_outlines fill r)', '| o :: r -> (match r with [] -> quick_outline fill o [] | p :: s -> quick_outline fill p (quick_outline fill o (quick_outlines fill s)))'), 'y before x': q('Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: l', 'Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: l'), 'the corners of a ring are not given': q('corners_out r (rings_out s l)', 'rings_out s l'), 'only the outer ring': q('corners_out r (rings_out s l)', 'corners_out r l'), 'only the first part': q('rings_out p (parts_out s l)', 'rings_out p l'), 'the last corner is left out': q('| p :: s -> corner_out p (corners_out s l)', '| p :: s -> (match s with [] -> l | _ -> corner_out p (corners_out s l))'), 'the first corner once more at the end': q('Some (Part_plain.corners_in r) :: corners_out r (rings_out s l)', 'Some (Part_plain.corners_in r) :: corners_out r (match r with [] -> rings_out s l | c :: _ -> corner_out c (rings_out s l))'), 'M has reason 2': q('match o with None -> Some 1Z', 'match o with None -> Some 2Z'), 'no edge has reason 1': q('[] -> 2Z | _ -> 0Z', '[] -> 1Z | _ -> 0Z'), 'an outline whose parts are not found has reason 0': q('None -> Some 3Z', 'None -> Some 0Z'), 'the number of parts is that of the rings': q('Some (Part_plain.parts_in k)', 'Some (match k with [] -> 0Z | p :: _ -> Part_plain.rings_in p)'), 'the number of rings counts the holes alone': q('Some (Part_plain.rings_in p)', 'Some (Part_plain.rings_in p - 1Z)'), 'the number of corners counts the first one twice': q('Some (Part_plain.corners_in r)', 'Some (Part_plain.corners_in r + 1Z)'),
 'a fill of 3': q('in_ 0Z q.fill 2Z', 'in_ 0Z q.fill 3Z'), '1,000,001 outlines': q('many q.lands <= 1_000_000Z', 'many q.lands <= 1_000_001Z'), 'the size of the outlines is not looked at': q(' && lands_size q.lands <= 100_000_000Z', ''), 'M counts as a thing': q('None -> 0Z | Some o -> land_size o', 'None -> 1Z | Some o -> land_size o'), 'the range is not looked at': q(' else if not (lands_in q.lands) then 13Z', ''), 'only the first outline is in the range': q(' && lands_in r', ''), 'M is out of the range': q('None -> true | Some o -> land_fits o', 'None -> false | Some o -> land_fits o'), 'the size before the fill': q('if not (in_ 0Z q.fill 2Z) then 11Z else if not (many', 'if 1_000_000Z < many q.lands then 12Z else if not (in_ 0Z q.fill 2Z) then 11Z else if not (many'), 'the 0 in front is lost': q('else Some 0Z :: outlines_out', 'else outlines_out')}
CODE = {'the code takes one fill': ix('} = outline_out fill o l', '} = outline_out In_shapes.Shape_spec.Side o l'), 'the code leaves outlines out': ix('| o :: r -> quick_outline fill o (quick_outlines fill r)', '| o :: _ -> quick_outline fill o []')}
SAME = {'up and down the other way round': b('not (differ up down) && one_line', 'not (differ down up) && one_line'), 'the reasons the other way round': q('Some (match k with [] -> 2Z | _ -> 0Z)', 'Some (match k with _ :: _ -> 0Z | [] -> 2Z)'), 'the size below the next number': q('many q.lands <= 1_000_000Z', 'many q.lands < 1_000_001Z'), 'more rounds': e('joined_in 32Z', 'joined_in 40Z') + every('edge_laws', ('32Z', '40Z')) + [('part_laws', 'often_rounds x 32Z', 'often_rounds x 40Z'), ('reason_laws', 'joined_none 32Z', 'joined_none 40Z')]}
LOOSE = {'any reason': pl('gives a i (reason_of fill o) && ', ''), 'any parts': pl(' && parts_told a (i + 1Z) (given_of fill o)', ''), 'any number of parts': pl('gives a i (Part_plain.parts_in l) && ', ''), 'any part but the first': pl(' && parts_from a (i + 1Z + rings_wide p) s', ''), 'any number of rings': pl('gives a i (Part_plain.rings_in p) && ', ''), 'any rings': pl(' && rings_from a (i + 1Z) p', ''), 'any hole': pl(' && rings_from a (i + ring_wide r) s', ''), 'any number of corners': pl('gives a i (Part_plain.corners_in r) && ', ''), 'any corners': pl(' && corners_from a (i + 1Z) r', ''), 'any corner but the first': pl(' && corners_from a (i + 4Z) s', ''), 'any other outlines': pl('outline_told fill a i o && outlines_told fill a (i + how_wide fill o) r', 'outline_told fill a i o'), 'more behind the last outline': pl('[] -> size a = i |', '[] -> i <= size a |'), 'any number below the line': pl('gives a i f.Area_spec.n && gives a (i + 1Z) f.Area_spec.d', 'gives a i f.Area_spec.n'),
 'any longitude of a corner': pl('fraction_at a i p.px && ', ''), 'any latitude of a corner': pl(' && fraction_at a (i + 2Z) p.py', ''), 'any refusal': pl('if why <> 0Z then alone a why', 'if why <> 0Z then alone a 11Z || alone a 12Z || alone a 13Z'), 'nothing in front': pl('gives a 0Z 0Z && outlines_told', 'outlines_told')}
WORDS = {'an edge counts when it only touches the height': ep('if crosses l.edge_ l.at_.x l.at_.y then', 'if crosses l.edge_ l.at_.x l.at_.y || l.edge_.a.y = l.at_.y then'), 'no edge counts': ep('if crosses l.edge_ l.at_.x l.at_.y then climb l.edge_ else 0Z', '0Z'), 'an edge that goes south counts as one that goes north': ep('then climb l.edge_ else 0Z', 'then 1Z else 0Z'), 'only the first edge counts': ep('turn_at a w + turns_at rest w', 'turn_at a w'), 'no edge begins': ep('same_point l.edge_.a l.at_', 'false'), 'no edge ends': ep('same_point l.edge_.b l.at_', 'false'), 'an edge begins where the longitude is its own': ep('let[@def transparent] same_point (c : corner) (d : corner) : bool = c.x = d.x && c.y = d.y', 'let[@def transparent] same_point (c : corner) (d : corner) : bool = c.x = d.x'),
 'no edge has a point': ep('on_edge l.edge_ l.at_.x l.at_.y', 'false'), 'an edge has only its ends': ep('on_edge l.edge_ l.at_.x l.at_.y', 'same_point l.edge_.a l.at_ || same_point l.edge_.b l.at_'), 'there is no edge': ep('if i = 0Z then Some a else edge_at rest (i - 1Z)', 'edge_at rest (i - 1Z)'), 'no two edges are in one direction': ep('(e.b.x - e.a.x) * (f.b.y - f.a.y) = (e.b.y - e.a.y) * (f.b.x - f.a.x)', 'false'), 'a point is in the outline as it is for odd': ep('is_filled fill (outline_times', 'is_filled Odd (outline_times'), 'the outline is not taken n times': ep('(outline_times w.Sort_laws.n_ o)', 'o'),
 'any fraction is in lowest terms': ep(' && Area_spec.divisor (if f.Area_spec.n < 0Z then 0Z - f.Area_spec.n else f.Area_spec.n) f.Area_spec.d = 1Z', ''), 'a number below 0 below the line': ep('0Z < f.Area_spec.d && Area_spec', 'Area_spec'), 'only the first edge is in lowest terms': ep(' && all_lowest rest', ''), 'any order': ep('(match rest with [] -> true | b :: _ -> not_after a b) && ', ''), 'a number below the line is 1': ep('if 0Z < d then d else 1Z', '1Z'), 'the point is not taken as often as the edge': ep('at_ = { x = w.Sort_laws.x_ * (i * j)', 'at_ = { x = w.Sort_laws.x_ * i'), 'an outline is the one before it': ap('if i = 1Z then Some o else', 'if i <= 2Z then Some o else'), 'the place of an outline': ap('(p + how_wide fill o)', '(p + 2Z)'), 'a number below 1 below the line is read as its opposite': ep('if 0Z < d then d else 1Z', 'if 0Z < d then d else if d < 0Z then 0Z - d else 1Z')}
# A condition more, or another meaning, in the definition and in the second statement.
def refused(x, y): return q('else if not (many q.lands <= 1_000_000Z', f'else if {x} then 12Z else if not (many q.lands <= 1_000_000Z') + pl('else if 1_000_000Z < many q.lands', f'else if {y} then 12Z else if 1_000_000Z < many q.lands')
def shape(t): return q('let[@def] rec shape_of (o : outline)', t[0]) + ([] if len(t) == 1 else q(*t[1]))
ALIKE = {
 'round is side': q('else if fill = 1Z then In_shapes.Shape_spec.Round', 'else if fill = 1Z then In_shapes.Shape_spec.Side'), 'odd and side change places': q('if fill = 0Z then In_shapes.Shape_spec.Odd else if fill = 1Z then In_shapes.Shape_spec.Round else In_shapes.Shape_spec.Side', 'if fill = 0Z then In_shapes.Shape_spec.Side else if fill = 1Z then In_shapes.Shape_spec.Round else In_shapes.Shape_spec.Odd'),
 'longitude and latitude change places': q('{ In_shapes.Shape_spec.x = c.Area_spec.x; y = c.Area_spec.y }', '{ In_shapes.Shape_spec.x = c.Area_spec.y; y = c.Area_spec.x }'), 'only the first part': q('| p :: s -> part_of p :: shape_of s', '| p :: _ -> [ part_of p ]'), 'the last part is lost': q('| p :: s -> part_of p :: shape_of s', '| p :: s -> (match s with [] -> [] | _ -> part_of p :: shape_of s)'), 'holes are lost': q('| r :: s -> ring_of r :: part_of s', '| r :: _ -> [ ring_of r ]'), 'a hole is a part': q('| p :: s -> part_of p :: shape_of s', '| p :: s -> (match p with r :: h :: _ -> [ ring_of r ] :: [ ring_of h ] :: shape_of s | _ -> part_of p :: shape_of s)'), 'the third hole is lost': q('| r :: s -> ring_of r :: part_of s', '| r :: s -> (match s with _ :: _ :: _ :: _ -> ring_of r :: [] | _ -> ring_of r :: part_of s)'),
 'a corner at (0, 0) is lost': q('| c :: s -> corner_of c :: ring_of s', '| c :: s -> if c.Area_spec.x = 0Z && c.Area_spec.y = 0Z then ring_of s else corner_of c :: ring_of s'), 'the last corner is lost': q('| c :: s -> corner_of c :: ring_of s', '| c :: s -> (match s with [] -> [] | _ -> corner_of c :: ring_of s)'), 'a corner beyond 100 degrees is at 100': q('{ In_shapes.Shape_spec.x = c.Area_spec.x;', '{ In_shapes.Shape_spec.x = (if 100_000_000_000_000_000Z < c.Area_spec.x then 100_000_000_000_000_000Z else c.Area_spec.x);'),
 'the order is by longitude first': e('if is_less p.py q.py then true else if is_less q.py p.py then false\n  else if is_less p.px q.px then true else if is_less q.px p.px then false', 'if is_less p.px q.px then true else if is_less q.px p.px then false\n  else if is_less p.py q.py then true else if is_less q.py p.py then false'), 'the second corner has no part in the order': e('  else if is_less r.py s.py then true else if is_less s.py r.py then false\n  else not (is_less s.px r.px)', '  else true'), 'fractions are compared by the upper number': e('a.Area_spec.n * b.Area_spec.d < b.Area_spec.n * a.Area_spec.d', 'a.Area_spec.n < b.Area_spec.n'),
 '40 outlines at most': refused('40Z < many q.lands', '40Z < many q.lands'), 'one outline at least': refused('many q.lands < 1Z', 'many q.lands < 1Z'), '100 things at most': refused('100Z < lands_size q.lands', '100Z < things_in q.lands'), 'a thing at least': refused('lands_size q.lands < 1Z', 'things_in q.lands < 1Z'), 'the range is not looked at': q(' else if not (lands_in q.lands) then 13Z', '') + pl(' else if some_outside q.lands then 13Z', ''), 'a fill of 3 is side': q('in_ 0Z q.fill 2Z', 'in_ 0Z q.fill 3Z') + pl('q.fill <> 2Z then', 'q.fill <> 2Z && q.fill <> 3Z then') + every('rule_laws', ('in__def 0Z q.fill 2Z', 'in__def 0Z q.fill 3Z')), 'the size is Range': q('then 12Z else if not (lands_in q.lands) then 13Z', 'then 13Z else if not (lands_in q.lands) then 13Z') + pl('then 12Z else', 'then 13Z else'),
 'M has reason 4': q('match o with None -> Some 1Z', 'match o with None -> Some 4Z') + pl('match o with None -> 1Z', 'match o with None -> 4Z'), 'no area has reason 5': q('[] -> 2Z | _ -> 0Z', '[] -> 5Z | _ -> 0Z') + pl('[] -> 2Z | _ :: _ -> 0Z', '[] -> 5Z | _ :: _ -> 0Z'),
 'the latitude in front of the longitude': q('Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: l', 'Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: l') + pl('fraction_at a i p.px && fraction_at a (i + 2Z) p.py', 'fraction_at a i p.py && fraction_at a (i + 2Z) p.px')
   + [('rule_laws', 'let is = fraction_at a i p.px && fraction_at a (i + 2Z) p.py', 'let is = fraction_at a i p.py && fraction_at a (i + 2Z) p.px'), ('rule_laws', 'fraction_told a i p.px (Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: r); if fraction_at a i p.px then fraction_told a (i + 2Z) p.py r', 'fraction_told a i p.py (Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: r); if fraction_at a i p.py then fraction_told a (i + 2Z) p.px r')]
   + [('answer_laws', 'same_fraction a i b j p.px k else if k < 4Z then same_fraction a (i + 2Z) b (j + 2Z) p.py', 'same_fraction a i b j p.py k else if k < 4Z then same_fraction a (i + 2Z) b (j + 2Z) p.px'), ('answer_laws', 'fraction_at_def a i p.px; fraction_at_def a i q.px; fraction_at_def a (i + 2Z) p.py; fraction_at_def a (i + 2Z) q.py;', 'fraction_at_def a i p.py; fraction_at_def a i q.py; fraction_at_def a (i + 2Z) p.px; fraction_at_def a (i + 2Z) q.px;'),
      ('answer_laws', 'one_value a i p.px.Area_spec.n q.px.Area_spec.n; one_value a (i + 1Z) p.px.Area_spec.d q.px.Area_spec.d; one_value a (i + 2Z) p.py.Area_spec.n q.py.Area_spec.n; one_value a (i + 3Z) p.py.Area_spec.d q.py.Area_spec.d', 'one_value a i p.py.Area_spec.n q.py.Area_spec.n; one_value a (i + 1Z) p.py.Area_spec.d q.py.Area_spec.d; one_value a (i + 2Z) p.px.Area_spec.n q.px.Area_spec.n; one_value a (i + 3Z) p.px.Area_spec.d q.px.Area_spec.d')],
 'section 6 is written as 5': f('Word (Some 6Z)', 'Word (Some 5Z)') + r('if s = 6Z then', 'if s = 5Z then'), 'the list in front of the fill': f('Word (Some q.fill) :: Word (Some (many q.lands))', 'Word (Some (many q.lands)) :: Word (Some q.fill)') + r('Word (Some s) :: Word (Some fill) :: Word (Some n) :: r', 'Word (Some s) :: Word (Some n) :: Word (Some fill) :: r')}
# Each of these adds a condition that no other proof speaks of, so kept_laws.ml, refused_laws.ml or written_laws.ml has to fail, and not words.ml alone.
def before(name, text): return q(f'let[@def] rec {name} ', f'{text}\nlet[@def] rec {name} ')
def shape_step(t): return q('| p :: s -> part_of p :: shape_of s', f'| p :: s -> {t}')
def part_step(t): return q('| r :: s -> ring_of r :: part_of s', f'| r :: s -> {t}')
def ring_step(t): return q('| c :: s -> corner_of c :: ring_of s', f'| c :: s -> {t}')
SAME_RING = 'let[@def] rec same_ring (r : ring) (s : ring) : bool = match r with [] -> (match s with [] -> true | _ -> false) | c :: r -> (match s with [] -> false | d :: s -> c.Area_spec.x = d.Area_spec.x && c.Area_spec.y = d.Area_spec.y && same_ring r s)'
SAME_PART = SAME_RING + '\nlet[@def] rec same_part (p : part) (s : part) : bool = match p with [] -> (match s with [] -> true | _ -> false) | r :: p -> (match s with [] -> false | d :: s -> same_ring r d && same_part p s)'
FIT = '| p :: s -> part_fits p && land_fits s', '| r :: s -> ring_fits r && part_fits s', '| c :: s -> is_place c && ring_fits s'
ADDED = {
 'only the last 10,001 parts are read': shape_step('if 10_001Z <= many s then shape_of s else part_of p :: shape_of s'), 'only the last 10,001 rings of a part are read': part_step('if 10_001Z <= many s then part_of s else ring_of r :: part_of s'), 'only the last 20,001 corners of a ring are read': ring_step('if 20_001Z <= many s then ring_of s else corner_of c :: ring_of s'),
 'a ring of one or two corners is left out': part_step('(match r with [ _ ] | [ _; _ ] -> part_of s | _ -> ring_of r :: part_of s)'), 'a ring without a corner is left out': part_step('(match r with [] -> part_of s | _ -> ring_of r :: part_of s)'),
 'a ring equal to the next one is left out': before('part_of', SAME_RING) + part_step('(match s with [] -> ring_of r :: part_of s | t :: _ -> if same_ring r t then part_of s else ring_of r :: part_of s)'), 'a part equal to the next one is left out': before('part_of', SAME_PART) + shape_step('(match s with [] -> part_of p :: shape_of s | t :: _ -> if same_part p t then shape_of s else part_of p :: shape_of s)'), 'a part of more than 10,000 rings is left out': shape_step('if 10_000Z < many p then shape_of s else part_of p :: shape_of s'),
 'a longitude from 128 degrees on is a multiple of 16': q('{ In_shapes.Shape_spec.x = c.Area_spec.x;', '{ In_shapes.Shape_spec.x = (if 128_000_000_000_000_000Z <= c.Area_spec.x then 16Z * (c.Area_spec.x / 16Z) else c.Area_spec.x);'), 'the longitude 180 is -180': q('{ In_shapes.Shape_spec.x = c.Area_spec.x;', '{ In_shapes.Shape_spec.x = (if c.Area_spec.x = 180_000_000_000_000_000Z then -180_000_000_000_000_000Z else c.Area_spec.x);'),
 'more than 10,000,000 things are too many': refused('10_000_000Z < lands_size q.lands', '10_000_000Z < things_in q.lands'), '100,000,000 things are too many': q('lands_size q.lands <= 100_000_000Z', 'lands_size q.lands < 100_000_000Z') + pl('100_000_000Z < things_in q.lands', '100_000_000Z <= things_in q.lands'),
 'more than 60,000 things for each outline are too many': refused('(100_000Z < lands_size q.lands && 60_000Z * many q.lands < lands_size q.lands)', '(100_000Z < things_in q.lands && 60_000Z * many q.lands < things_in q.lands)'), 'a ring counts for nothing, only its corners do': l('1Z + many r + part_size s', 'many r + part_size s'), 'an outline that is not there counts for one': q('None -> 0Z | Some o -> land_size o', 'None -> 1Z | Some o -> land_size o') + pl('None -> 0Z | Some o -> land_size o', 'None -> 1Z | Some o -> land_size o'),
 'more than 10,000 parts are out of the range': l(FIT[0], '| p :: s -> many s < 10_000Z && part_fits p && land_fits s'), 'more than 10,000 rings of a part are out of the range': l(FIT[1], '| r :: s -> many s < 10_000Z && ring_fits r && part_fits s'), 'more than 20,000 corners of a ring are out of the range': l(FIT[2], '| c :: s -> many s < 20_000Z && is_place c && ring_fits s'),
 'only the last 1,000 corners of a ring are looked at for the range': l(FIT[2], '| c :: s -> (1_000Z <= many s || is_place c) && ring_fits s'), 'only the last 100 rings of a part are looked at for the range': l(FIT[1], '| r :: s -> (100Z <= many s || ring_fits r) && part_fits s'),
 'a sum above 1,000 is not in with side': ss('Side -> 1Z <= side_sum o x y', 'Side -> 1Z <= side_sum o x y && side_sum o x y <= 1_000Z') + cs('Side -> 1Z <= s.sum', 'Side -> 1Z <= s.sum && s.sum <= 1_000Z'),
 'fractions with more than 30 digits below the line are compared by their whole parts': e('a.Area_spec.n * b.Area_spec.d < b.Area_spec.n * a.Area_spec.d', f'if {10 ** 30}Z <= a.Area_spec.d && {10 ** 30}Z <= b.Area_spec.d then a.Area_spec.n / a.Area_spec.d < b.Area_spec.n / b.Area_spec.d else a.Area_spec.n * b.Area_spec.d < b.Area_spec.n * a.Area_spec.d'),
 'with side more than 500,000 outlines are too many': refused('(q.fill = 2Z && 500_000Z < many q.lands)', '(q.fill = 2Z && 500_000Z < many q.lands)'), 'the longitude -180 is out of the range': l('in_ (-180_000_000_000_000_000Z) c', 'in_ (-179_999_999_999_999_999Z) c'), 'an outline of more than 200,000 things is out of the range': q('Some o -> land_fits o', 'Some o -> land_fits o && land_size o <= 200_000Z') + pl('Some o -> not (land_fits o)', 'Some o -> not (land_fits o) || 200_000Z < land_size o')}
# No test asks so many things: these are refused by the proofs alone.
UNSEEN = {'more than 10,000,000 things are too many', '100,000,000 things are too many', 'a ring counts for nothing, only its corners do', 'an outline that is not there counts for one'}
ALIKE |= ADDED; LATER = ('kept_laws', 'refused_laws', 'written_laws', 'first_laws', 'reply_laws', 'reason_laws', 'reply_corner_laws')
# What stands in model.py, and what a mistake has in its place.
KEPT = 'if left != right: kept.add((a, b) if left else (b, a))'; JOINED = 'if len(after[p]) == len(before[p]) == 1 and cross(before[p][0], p, after[p][0]) == 0:'; CUT = "if (u < 0 < v or v < 0 < u) and (cross(c, d, a) > 0) != (cross(c, d, b) > 0):"; OUT = "    for o in l:\n        k = "; ORDER_ = 'def order(e): return [v for x, y in e for v in (y, x)]'; HOLE = "    for h in l:\n        if size(h) < 0:"
MODEL = {'level edges are left out': (KEPT, 'if left != right and a[1] != b[1]: kept.add((a, b) if left else (b, a))'), 'one edge is left out': ('    return sorted(kept, ', '    kept = set(sorted(kept)[1:]) if len(kept) > 11 else kept\n    return sorted(kept, '), 'straight corners are left in': (JOINED, 'if False:'), 'straight corners are left in on level edges': (JOINED, JOINED[:-1] + ' and before[p][0][1] != p[1]:'), 'straight corners are left in on slanted edges': (JOINED, JOINED[:-1] + ' and (before[p][0][1] == p[1] or before[p][0][0] == p[0]):'), 'edges are joined through a corner of four': (JOINED, 'if [x for x in before[p] if cross(x, p, after[p][0]) == 0][:1] == before[p][:1]:'), 'edges that cross are not cut': (CUT, 'if False:'), 'edges are not cut where a corner touches them': ('s |= {p for p in (c, d) if on(a, b, p)}; ', ''),
 'the edges go the other way': (KEPT, 'if left != right: kept.add((b, a) if left else (a, b))'), 'a border on both sides': (KEPT, 'if left or right: kept.add((a, b) if left else (b, a))'), 'crossings are rounded': ('s.add((c[0] + k * (d[0] - c[0]), c[1] + k * (d[1] - c[1])))', 's.add((round(c[0] + k * (d[0] - c[0])), round(c[1] + k * (d[1] - c[1]))))'), 'the order is by longitude': (ORDER_, 'def order(e): return [v for x, y in e for v in (x, y)]'), 'the order is that of the first corner': ('l = sorted(rings(edges), key=lambda r: order(r[:2]))', 'l = sorted(sorted(rings(edges), key=lambda r: order(r[:2]), reverse=True), key=lambda r: r[0][::-1])'),
 'odd over all parts': ('return any(sum(t) % 2 for t in l)', 'return sum(map(sum, l)) % 2 == 1'), 'round with holes that take away': ('t and t[0] and not any(t[1:])', 't and t[0]'), 'round is odd': ('if fill == 0:', 'if fill < 2:'), 'side is round': ('if fill == 1:', 'if fill > 0:'), 'side without holes': ('(1 if i == 0 else -1)', '(1 if i == 0 else 0)'), 'side without the way of a ring': ('(t if against_the_clock(r) else -t)', 't'), 'side with more than half': (') > 0\ndef on(', ') > 1\ndef on('),
 'the parts after the 40th are left out': (OUT, OUT.replace('in l:', 'in [None if o is None else o[:40] for o in l]:')), 'the holes after the 16th are left out': (OUT, OUT.replace('in l:', 'in [None if o is None else [p[:17] for p in o] for o in l]:')), 'the corners after the 100th are left out': (OUT, OUT.replace('in l:', 'in [None if o is None else [[r[:100] for r in p] for p in o] for o in l]:')), 'the outlines after the 900th are left out': (OUT, OUT.replace('in l:', 'in l[:900]:')), 'the same outline once': (OUT, OUT.replace('in l:', 'in [o for i, o in enumerate(l) if o is None or o not in l[:i]]:')), 'an outline without an edge is left out': ("        k = [] if", "        if o == []: continue\n        k = [] if"),
 'M has reason 2': ('1 if o is None', '2 if o is None'), 'no edge has reason 0': ('0 if k else 2', '0'), 'the next ray against the clock': ('return min(rays, key', 'return max(rays, key'), 'a loop is no ring of its own': ('if i < len(path) - 1:', 'if i == 0 and len(path) > 1:'), 'a hole stands with the largest ring around it': ('min((p for p in found if turns', 'max((p for p in found if turns'), 'a hole stands with the first part': ('if turns(p[0], m, (d - b, a - c))', 'if p'),
 'holes are left out': (HOLE, HOLE.replace('in l:', 'in []:')), 'a ring begins with its western corner': ('key=lambda i: r[i][::-1])', 'key=lambda i: r[i])'), 'a ring begins where the walk came by': ('return [r[i:] + r[:i] for r in l for i in', 'return [r for r in l for i in'), 'the parts are in the order of their size': ('found = [[r] for r in l if size(r) > 0]', 'found = sorted(([r] for r in l if size(r) > 0), key=lambda p: size(p[0]))'), 'the first corner again at the end': ('for v in [len(r)] + [n for c in r for y', 'for v in [len(r) + 1] + [n for c in r + r[:1] for y'), 'a tiny outline has no area': ("    return sorted(kept, ", "    if len(kept) == 3 and max(abs(v) for e in kept for c in e for v in c) < 2: return []\n    return sorted(kept, "), 'a fill of 3': ('not in (0, 1, 2)', 'not in (0, 1, 2, 3)'), 'the range before the fill': ("    if fill not in", "    if any(off(c) for o in l if o for p in o for r in p for c in r): return [RANGE]\n    if fill not in"), 'holes are not looked at for the range': ('for o in there for p in o for r in p for c in r', 'for o in there for p in o for r in p[:1] for c in r'), 'the first outline is looked at for the range': ('for o in there for p in o for r in p for c', 'for o in there[:1] for p in o for r in p for c'), 'the end of the range is out': ('<= 180 * DEGREE', '< 180 * DEGREE')}
# In the check of the parts. A proof about what passes it has to fail.
CHECK = {'a hole in any part': [('row_check', 'not top.hole && top.part = g.part else', 'not top.hole else')],
 'any depth for a hole': [('row_check', 'g.rank = top.rank + 1Z && ', '')],
 'the depth of an outer ring is not looked at': [('row_check', 'else top.rank < g.rank && top.hole', 'else top.hole')],
 'an outer ring in an outer ring': [('row_check', 'else top.rank < g.rank && top.hole', 'else top.rank < g.rank')],
 'an outer ring has not the number of its part': [('row_check', '(g.hole || g.number = g.part) && ', '')],
 'the depths of the holes are not compared': [('part_check', 'right_parts l && all_deeper l && without', 'right_parts l && without')],
 'the pieces are not looked at': [('part_check', 'right_parts l && all_deeper l && without', 'all_deeper l && without')],
 'two rings have one number': [('part_check', '(of_parts (n + 1Z + amount p.holes) rest)', '(of_parts (n + 1Z) rest)')],
 'all holes have one number': [('part_check', '[] -> more | r :: rest -> walls_and (hole_tag p n r) r.pieces (of_holes p (n + 1Z) rest more)', '[] -> more | r :: rest -> walls_and (hole_tag p n r) r.pieces (of_holes p n rest more)')],
 'the corners in any order': [('touch_check', 'all_right k && strictly false k', 'all_right k')],
 'what two rings have in common is not looked at': [('touch_check', ' && strictly true m)', ')')],
 'the numbers below the line are not looked at': [('touch_check', 'all_right k && strictly', 'strictly')],
 'only the last corner that is met again': [('touch_check', 'if one_spot a.spot b.spot then b :: more else more', 'if one_spot a.spot b.spot then [ b ] else more')],
 'the ring that came first has the corner in common': [('touch_check', 'if one_spot a.spot b.spot then b :: more else more', 'if one_spot a.spot b.spot then a :: more else more')],
 'an empty ring is closed': [('ring_check', 'let[@def] closed (l : arrow list) : bool = match l with [] -> false', 'let[@def] closed (l : arrow list) : bool = match l with [] -> true')],
 'the last edge of a ring ends anywhere': [('ring_check', '[] -> same_spot a.to_ first', '[] -> true')],
 'an edge ends where the next one does not begin': [('ring_check', 'same_spot a.to_ b.from_ && follow first rest', 'follow first rest')],
 'the places are not compared': [('ring_check', 'all_right p && strictly true p', 'all_right p')],
 'the corners are not looked at': [('ring_check', ' && few_touch (all_corners l)', '')],
 'the last corner of a ring is left out': [('ring_check', '| a :: rest -> { spot = a.from_; turn = k } :: corners_and k rest more', '| a :: rest -> (match rest with [] -> more | _ -> { spot = a.from_; turn = k } :: corners_and k rest more)')],
 'all rings have one place': [('ring_check', 'corners_and r.place r.edges (all_corners rest)', 'corners_and 0Z r.edges (all_corners rest)')],
 'a ring is not closed': [('round_spec', '[] -> [ { from_ = p; to_ = first } ]', '[] -> []')],
 'the edges of the rings are not compared': [('part_spec', 'same_arrows (in_order (of_all l)) edges && ', '')],
 'an edge may be left out': [('part_spec', 'match k with [] -> (match l with [] -> true | _ :: _ -> false)', 'match k with [] -> true')],
 'two edges are one when they begin at one corner': [('part_spec', 'Touch_check.same_spot a.from_ b.from_ && Touch_check.same_spot a.to_ b.to_', 'Touch_check.same_spot a.from_ b.from_')],
 'the rings are not looked at': [('part_spec', ' && rings_pass a.Part_walk.found', '')],
 'only the rings of the first part are looked at': [('part_spec', 'Ring_check.rings_right (placed_part f) && rings_pass rest', 'Ring_check.rings_right (placed_part f)')],
 'which ring lies in which is not looked at': [('part_spec', ' && Part_check.nested a.Part_walk.heights l', '')],
 'the order is not looked at': [('part_spec', ' && Part_plain.in_right_order (given_parts a.Part_walk.found)', '')],
 'the parts are given without a check': [('part_spec', 'if passes_all (in_order (arrows_of b)) a then Parts a.Part_walk.found else Not_found', 'Parts a.Part_walk.found')]}
# In the walk, of which nothing is proved. All proofs hold, and the check has to find it: for the example that is named the reason is 3.
WALK = {'the farthest turn': (('6.11 in parts, odd', '6.12 in parts, odd'), [('part_walk', '  if b.out then { next = j.next; corner = store b.edge (Some j.number) j.corner; number = j.number; last_out = Some b.edge; waiting = j.waiting }\n  else match j.last_out with None -> { next = j.next; corner = j.corner; number = j.number; last_out = None; waiting = Some b.edge } | Some _ -> { next = store b.edge j.last_out j.next; corner = j.corner; number = j.number; last_out = j.last_out; waiting = j.waiting }', '  if b.out then { next = (match j.waiting with None -> j.next | Some e -> store e (Some b.edge) j.next); corner = store b.edge (Some j.number) j.corner; number = j.number; last_out = (match j.last_out with None -> Some b.edge | Some _ -> j.last_out); waiting = None }\n  else { next = j.next; corner = j.corner; number = j.number; last_out = j.last_out; waiting = Some b.edge }')]),
 'the order for condition 9 is that of the answer': (('6.15 in parts, odd',), [('part_walk', 'let n = many_loops l in list_places 1Z n (put_places (size_of l + n + 1Z) (by_place l 1Z Bare) corner { work = from_to 1Z n; met = meet_all 1Z l corner Bare } 0Z Bare)', 'ignore (corner : t table); from_to 1Z (many_loops l)')]),
 'a hole is an outer ring': (('6.13 in parts, odd', '6.14 in parts, odd'), [('part_walk', 'if k.depth mod 2Z = 0Z then', 'if 0Z <= k.depth then')]),
 'a ring begins with its second edge': (('6.2 in parts, odd', '6.13 in parts, odd'), [('part_walk', '| i :: rest -> turned (least_of i rest) l []', '| i :: rest -> (match turned (least_of i rest) l [] with [] -> [] | k :: more -> List_help.append more [ k ])')])}
SHOWN = {n: WALK[n][1] for n in ('a hole is an outer ring', 'a ring begins with its second edge')} | {
 'the walk finds nothing': [('part_walk', '{ found = parts_with s.outers firsts m s j.corner ps; heights = hs }', '{ found = []; heights = hs }')],
 'the walk gives no heights': [('part_walk', '{ found = parts_with s.outers firsts m s j.corner ps; heights = hs }', '{ found = parts_with s.outers firsts m s j.corner ps; heights = [] }')]}
# For against_reference.py: a file of ours to change, or one of the other authors.
SECOND = {'the farthest turn, beside the other program': WALK['the farthest turn'][1],
 'the other program leaves the holes out': ('parts.py', "parts.append(outer + sorted((ring for ring in rings if ring is not outer[0]), key=lambda ring: by_edge(ring[0])))", "parts.append(outer)"),
 'the other program has the holes in no order': ('parts.py', "parts.append(outer + sorted((ring for ring in rings if ring is not outer[0]), key=lambda ring: by_edge(ring[0])))", "parts.append(outer + sorted((ring for ring in rings if ring is not outer[0]), key=lambda ring: by_edge(ring[0]), reverse=True))")}
run = of('run')
RUN = {'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is not made shorter': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'),
 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->'), 'a full disk is not seen': run('close_out ch;', 'close_out_noerr ch;'), 'the last line is left out': run('Buffer.add_char b (Char.chr v)) t; go later in', 'Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 100_000 then go later in')}
# That no other edges meet the four conditions: first in the conditions as the proofs carry them, then in the words, in the results and in the steps.
ol, os_, tl_, nl = map(of, ('one_laws', 'one_spec', 'told_laws', 'needed_laws'))
TURNS = 'turns_at list_ w = counted_if (is_in_shape way_ shape w)'; ASKED = 'not (on_outline shape w) && have_point list_ w = 0Z'; ENDS = '(begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)'; BENT = 'begin_at list_ w = 1Z && end_at list_ w = 1Z'; ANY = '{u : unit | true}'
def told(a, b):
    """The same change for the list of the proofs, and for each list of told_laws.ml."""
    c = [('one_laws', a, b)]
    for l in 'kl': c += [('told_laws', *(re.sub(r'\bway_\b', 'fill', re.sub(r'\bshape\b', 'o', re.sub(r'\blist_\b', l, x))) for x in (a, b)), 'every')]
    return c
SET = TEXT['told_laws'].split('let (one_set_told @ total)')[1].split('let (one_list_told @ total)')[0]  # what is said of two lists, and its proof
def of_set(a, b):
    if SET.count(a) != 1: sys.exit(f'{SET.count(a)} times in one_set_told: {a[:80]}')
    return [('told_laws', SET, SET.replace(a, b))]
ONLY = {'condition 1 is dropped': ol(f'{{u : unit | {TURNS}}}', ANY), 'condition 1 without the direction': ol(TURNS, '(turns_at list_ w <> 0Z) === is_in_shape way_ shape w'), 'condition 1 with -1 for a point inside': ol(TURNS, 'turns_at list_ w = 0Z - counted_if (is_in_shape way_ shape w)'),
 'condition 1 only where a point is a whole number': ol(ASKED, f'w.Sort_laws.n_ = 1Z && {ASKED}'), 'condition 1 not at height 0': ol(ASKED, f'{ASKED} && w.Sort_laws.y_ <> 0Z'), 'condition 1 for the way Odd alone': ol(ASKED, f'way_ === Odd && {ASKED}'),
 'condition 1 at every point, for the proofs alone': ol(f'(w : {{w : location | {ASKED}}}) -> {{u : unit | turns_at', '(w : location) -> {u : unit | turns_at'), 'condition 1 at the points of the edges too, for the proofs alone': ol(ASKED, 'not (on_outline shape w)'),
 'condition 2 is dropped': ol('{u : unit | begin_at list_ w = end_at list_ w}', ANY), 'condition 2 says only that one ends where one begins': ol('{u : unit | begin_at list_ w = end_at list_ w}', '{u : unit | begin_at list_ w = 0Z || 1Z <= end_at list_ w}'), 'condition 2 on no edge of the outline only': ol('begin_and_end : ((w : location) ->', 'begin_and_end : ((w : {w : location | not (on_outline shape w)}) ->'),
 'condition 3 is dropped for the points': ol(f'{{u : unit | {ENDS}}}', ANY), 'condition 3 for one of the two edges': ol(ENDS, '(begins_at a w || ends_at a w) || (begins_at b w || ends_at b w)'), 'condition 3 for i below j alone': ol('two_apart : ((w : location) -> (i : t) -> (j : {j : t | i <> j})', 'two_apart : ((w : location) -> (i : t) -> (j : {j : t | i < j})'), 'condition 3 for neighbours alone': ol('two_apart : ((w : location) -> (i : t) -> (j : {j : t | i <> j})', 'two_apart : ((w : location) -> (i : t) -> (j : {j : t | j = i + 1Z || i = j + 1Z})'),
 'condition 3 lets an edge have no length': ol('{u : unit | not (begins_at a w && ends_at a w)}) @@ total', '{u : unit | true}) @@ total'), 'condition 3, the length of the first edge alone': ol('has_length : ((w : location) -> (i : t) ->', 'has_length : ((w : location) -> (i : {i : t | i = 0Z}) ->'),
 'condition 4 is dropped': ol('{u : unit | not (one_direction a b)}) @@ total', '{u : unit | true}) @@ total'), 'condition 4 where two edges begin': ol('{w : location | begin_at list_ w = 1Z', '{w : location | begin_at list_ w = 2Z'), 'condition 4 at each corner, for the proofs alone': ol(f'(w : {{w : location | {BENT}}})', '(w : location)'), 'condition 4 where any number begin, for the proofs alone': ol(BENT, 'end_at list_ w = 1Z'),
 'condition 4 at each corner, for all alike': told(f'bent_ : ((w : {{w : location | {BENT}}})', 'bent_ : ((w : location)')[:1] + [('told_laws', f'(w : {{w : location | begin_at {l} w = 1Z && end_at {l} w = 1Z}})', '(w : location)', 'every') for l in 'kl'], 'condition 4 where any number begin, for all alike': told(BENT, 'end_at list_ w = 1Z'), 'condition 2 with one edge at most, for all alike': told('{u : unit | begin_at list_ w = end_at list_ w}', '{u : unit | begin_at list_ w = end_at list_ w && begin_at list_ w <= 1Z}'),
 'condition 3 only where one ends and one begins, for all alike': [(f, ENDS, '((begins_at a w && ends_at b w) || (ends_at a w && begins_at b w))', 'every') for f in ('one_laws', 'told_laws')], 'condition 1 at heights above 0, for all alike': told(ASKED, f'{ASKED} && 0Z < w.Sort_laws.y_'),
 'lowest terms are not asked': os_('all_lowest l && all_in_order l', 'all_in_order l'), 'the order is not asked': os_('all_lowest l && all_in_order l', 'all_lowest l'), 'the edges of the other list go the other way': os_('begins_at a (spot_of b.from_) && ends_at a (spot_of b.to_)', 'begins_at a (spot_of b.to_) && ends_at a (spot_of b.from_)'), 'an edge is the same when it begins at the same point': os_('begins_at a (spot_of b.from_) && ends_at a (spot_of b.to_)', 'begins_at a (spot_of b.from_)'), 'the edges of the first list alone': os_('each_second k l && each_first k l', 'each_second k l'),
 'two outlines': ol('let (one_set @ total) (k : meets) (l : {l : meets | l.way_ === k.way_ && l.shape === k.shape})', 'let (one_set @ total) (k : meets) (l : {l : meets | l.way_ === k.way_})'), 'the second list is in the other order': ol('(l : {l : arrow list | all_lowest l && all_in_order l}) (even', '(l : {l : arrow list | all_lowest l && all_in_order (List.rev l)}) (even'), 'a point inside, for no edge too': ol('let (point_inside @ total) (k : {k : meets | match k.list_ with [] -> false | _ -> true})', 'let (point_inside @ total) (k : meets)'),
 'the point of an outline without an edge': tl_('(l : {l : arrow list | match l with [] -> false | _ -> true})', '(l : arrow list)'), 'the list of the program without an order': [('told_laws', '(l : {l : arrow list | all_lowest l && all_in_order l})', '(l : {l : arrow list | all_lowest l})', 'every')], 'a premise of the second list is of the first one': of_set('{u : unit | begin_at l w = end_at l w}', '{u : unit | begin_at k w = end_at k w}'),
 'the order does not look at the last number': e('else not (is_less s.px r.px)', 'else true'), 'an edge that goes south counts 1': ep('if crosses l.edge_ l.at_.x l.at_.y then climb l.edge_ else 0Z', 'if crosses l.edge_ l.at_.x l.at_.y then 1Z else 0Z'), 'each point of the line is on the edge': ep('on_edge l.edge_ l.at_.x l.at_.y', 'left l.edge_ l.at_.x l.at_.y = 0Z'), 'edges have numbers from 1 on': ep('if i = 0Z then Some a else edge_at rest (i - 1Z)', 'if i = 1Z then Some a else edge_at rest (i - 1Z)'), 'an edge is without its first point': ep('on_edge l.edge_ l.at_.x l.at_.y', 'on_edge l.edge_ l.at_.x l.at_.y && not (same_point l.edge_.a l.at_)'),
 'a number below 0 below the line, in lowest terms': ep('0Z < f.Area_spec.d && Area_spec.divisor', 'f.Area_spec.d <> 0Z && Area_spec.divisor'), 'two directions are one only when they do not face each other': ep('(e.b.x - e.a.x) * (f.b.y - f.a.y) = (e.b.y - e.a.y) * (f.b.x - f.a.x)', '(e.b.x - e.a.x) * (f.b.y - f.a.y) = (e.b.y - e.a.y) * (f.b.x - f.a.x) && 0Z < (e.b.x - e.a.x) * (f.b.x - f.a.x) + (e.b.y - e.a.y) * (f.b.y - f.a.y)'),
 'what leaves a corner has the other sign': [('near_laws', 'before d p e.b then 1Z else', 'before d p e.b then -1Z else')], 'the step is not small enough': [('alike_laws', 'let m = 2Z + size d.x + size d.y + bulk k d + bulk l d + bulk g d in', 'let m = 2Z + size d.x + size d.y + bulk k d + bulk l d in')],
 'the parted side runs back': nl('(u : unit) : arrow list = [ edge 0Z 0Z 1Z 0Z; edge 1Z 0Z 2Z 0Z;', '(u : unit) : arrow list = [ edge 1Z 0Z 0Z 0Z; edge 1Z 0Z 2Z 0Z;'), 'the hole is at the side': nl('at_ 0Z 3Z ]; [ at_ 1Z 1Z; at_ 2Z 1Z; at_ 2Z 2Z; at_ 1Z 2Z ] ] ]', 'at_ 0Z 3Z ]; [ at_ 0Z 1Z; at_ 2Z 1Z; at_ 2Z 2Z; at_ 1Z 2Z ] ] ]')}
# What a law of a file says is changed, and its proof holds. Each has the law of only_one.ml that has to fail.
def emptied(law): t = TEXT['needed_laws']; i = t.index(f'let ({law} @ total)'); i = t.index('{u : unit | ', t.index(') : {u : unit | ', i)); return [('needed_laws', t[t.index(f'let ({law} @ total)'):t.index('\n', i)], t[t.index(f'let ({law} @ total)'):i] + ANY + ' =')]
def gone(law): return nl(f'let ({law} @ total)', f'let ({law}_ @ total)')
SAID = {('one_set_of_edges', 'condition 1 is asked at every point'): told(f'(w : {{w : location | {ASKED}}})', '(w : location)'), ('one_set_of_edges', 'condition 1 is asked at the points of the edges too'): told(ASKED, 'not (on_outline shape w)'),
 ('one_set_of_edges', 'no two edges have a point in common'): of_set("""(a : {a : arrow | edge_at k i === Some a && has_point a w}) -> (b : {b : arrow | edge_at k j === Some b && has_point b w}) ->
      {u : unit | (begins_at a w || ends_at a w) && (begins_at b w || ends_at b w)}""", """(a : {a : arrow | edge_at k i === Some a && has_point a w}) -> (b : {b : arrow | edge_at k j === Some b && has_point b w}) ->
      {u : unit | false}"""),
 ('one_set_of_edges', 'the first list has an edge'): of_set('(k : arrow list) (l : arrow list)', '(k : {k : arrow list | match k with [] -> false | _ -> true}) (l : arrow list)'), ('one_set_of_edges', 'two lists for one way alone'): of_set('(fill : fill) (o : outline)', '(fill : {f : fill | f === Odd}) (o : outline)'),
 ('one_set_of_edges', 'the result is the same as itself'): of_set(': {u : unit | same_edges k l} =', ': {u : unit | same_edges k l === same_edges k l} ='), ('an_edge_has_a_point_inside', 'the point does not have to be inside'): tl_(': {w : location | not (on_outline o w) && is_in_shape fill o w} =', ': {w : location | not (on_outline o w)} ='),
 ('no_ends_turns_told', 'condition 1 says nothing of the list without condition 2'): emptied('no_ends_turns_told'), ('not_apart_bent', 'condition 4 says nothing of the list without condition 3'): emptied('not_apart_bent'), ('not_bent_turns_told', 'condition 1 says nothing of the list without condition 4'): emptied('not_bent_turns_told'),
 ('no_ends_has_length', 'a condition of the list without condition 2 is gone'): gone('no_ends_has_length')}
GONE = ('no_ends_has_length', 'a condition of the list without condition 2 is gone')  # the one law that is not there: its name is unknown
# What only a reader could see: the statements are weaker, or a type or a word of them has another meaning, and all proofs hold. A change is made in a file, in one that build.sh writes, or in
# CALLS, the part of build.sh that calls marks.py and said.py. SHARED takes a file for one of another folder. In KEEP the text said.txt is kept anew, as by one who does not read it.
ORDER_OWN = [named(l) for l in ORDER if not l.startswith('vox/')]
GIVEN = {x: (built / f'{x}.ml').read_text() for x in ('contract', 'readers', 'whole', 'only_one', 'words', 'letters', 'premises') if (built / f'{x}.ml').exists()}
if len(GIVEN) < 7: sys.exit('run build.sh first')
def upto(n, v): return 'true' if n < 0 else f'(match {v} with [] -> true | _ :: r{n} -> {upto(n - 1, f"r{n}") if n else "false"})'
SHORT = lambda v: f"\ntype 'a list = {{{v} : 'a Stdlib.List.t | {upto(8, v)}}}\n"
FULL = [(f, x + ' list', x + ' Stdlib.List.t', 'every') for f in ('one_laws', 'only_laws', 'told_laws', 'needed_laws') for x in ('arrow', 'edge', 'corner') if x + ' list' in TEXT[f]]
IS_SHORT = '\nlet[@def] is_short (k : arrow list) : bool = match k with [] -> true | _ :: r -> (match r with [] -> true | _ -> false)\n'
FIRST = 'let (one_set_of_edges @ total) (fill : In_shapes__Shape_spec.fill) (o : In_shapes__Shape_spec.outline) '; SET_OF = 'let (one_set_of_edges @ total)'
LIST_K = FIRST + '(k : Edge_spec.arrow list)'; LIST_OF = 'let (only_the_list_of_the_program @ total)'; OUTSIDE = 'not (One_spec.on_outline o w) && Edge_plain.have_point {} w = 0Z'
def of_law(law, a, b):
    """A change in the text of one law of only_one.ml."""
    t = GIVEN['only_one']; i = t.index(f'let ({law} @ total)'); s = t[i:t.index('\nlet ', i)]
    if a not in s: sys.exit(f'not in {law}: {a[:80]}')
    return [('only_one', s, s.replace(a, b))]
def without(a, b): t = GIVEN['only_one']; i = t.index(a); return [('only_one', t[i:t.index(b, i) if b else len(t)], '')]
def behind(file, text): return [(file, None, text)]
ON_ONE = 'on_one (all_edges (outline_times w.Sort_laws.n_ o)) w.Sort_laws.x_ w.Sort_laws.y_'; FIVE = '(match k with _ :: _ :: _ :: _ :: _ :: _ -> true | _ -> false)'
OTHER = 'the compiler reads something else'
EQUATION = 'let (one_spec_on_outline @ total)'; SHORT_K = ('only_one', LIST_K, FIRST + '(k : {k : Edge_spec.arrow list | Told_laws.is_short k})')
def equation(text, proof): return [('words', EQUATION, f'let (told_laws_is_short @ total) (k : Edge_spec.arrow list) : {{ok : unit | Told_laws.is_short k === ({text})}} = {proof}\n' + EQUATION)]
# run.ml asks Program.next for one line after the other. Here its type says less, or that of `first`, and the code may give less too. The laws ask a second function that says all, so their proofs hold.
def says_less(file, name, change, gives=None):
    text = (built / f'{file}.ml').read_text(); whole = re.search(rf'^let \({name} @ total\).*?(?=\n\n|\Z)', text, re.M | re.S)[0].rstrip('\n'); said = whole[:whole.index(' @ unique =') + len(' @ unique =')]; less = change(said); M = file.capitalize()
    if less == said: sys.exit(f'{name} says the same')
    loops = [f.stem for f in sorted(built.glob('*.ml')) if f.stem != 'run' and f'{M}.{name} s' in f.read_text()]
    return [(file, whole, f'{less} {gives}' if gives else less + whole[len(said):]), (file, None, '\n' + whole.replace(f'({name} @ total)', f'(all_{name} @ total)') + '\n')] + [(f, f'{M}.{name} s', f'{M}.all_{name} s') for f in loops]
READ = {'lists have at most eight things, with a name that has a prime': ('marks.py', 'gives another meaning to the type list', behind('one_spec', SHORT("l'")) + FULL), 'the words of the edges are in a file of another folder': ('marks.py', 'is a file of another one', [('SHARED', 'one_spec', '')]),
 'a type with a condition whose name has a prime': ('marks.py', 'has a type with a condition: few', behind('scale_laws', "\ntype few = {n' : t | 0Z < n'}\n")), 'another name for a type of a shared file that has a condition': ('marks.py', 'has a type with a condition: few', behind('scale_laws', '\ntype few = Point_laws.above_0\n')),
 'a law for the record of the proofs, by another name of its file': ('marks.py', 'gives a module', [('only_one', SET_OF, 'module R = One_laws\nlet (one_set_ @ total) (k : R.meets) (l : {l : R.meets | l.R.way_ === k.R.way_ && l.R.shape === k.R.shape}) : {u : unit | One_spec.same_edges k.R.list_ l.R.list_} = One_laws.one_set k l\n' + SET_OF)]),
 'a word of a file of proofs, without an equation': ('said.py', 'Told_laws.is_short stands in a statement', behind('told_laws', IS_SHORT) + [('only_one', LIST_K, FIRST + '(k : {k : Edge_spec.arrow list | Told_laws.is_short k})')], 'KEEP'),
 'a word of a file of proofs, and the text that is kept is the old one': ('said.py', OTHER, behind('told_laws', IS_SHORT) + [('only_one', LIST_K, FIRST + '(k : {k : Edge_spec.arrow list | Told_laws.is_short k})')]),
 'a word that is named without its file': ('marks.py', 'opens something else than Bigint', [('only_one', 'open Bigint\n', 'open Bigint\nopen Edge_spec\n'), ('only_one', LIST_K, FIRST + '(k : {k : Edge_spec.arrow list | not (is_less { Area_spec.n = length k; d = 1Z } { Area_spec.n = 0Z; d = 1Z })})')]),
 'the equation of a word of a file of proofs says that it is itself': ('marks.py', 'the equation for Told_laws.is_short says that it is itself', behind('told_laws', IS_SHORT) + [SHORT_K] + equation('Told_laws.is_short k', '()'), 'KEEP'),
 'the equation of a word of a file of proofs is true and does not say all': ('marks.py', 'an equation for Told_laws.is_short, whose definition is not compared', behind('told_laws', IS_SHORT) + [SHORT_K] + equation('match k with [] -> true | _ -> Told_laws.is_short k', 'Told_laws.is_short_def k'), 'KEEP'),
 'a word without a definition, in readers.ml': ('said.py', 'Told_laws.is_way stands in a statement or in a word of one, and nothing says what it is', behind('told_laws', '\nlet (is_way @ total) (f : fill) : bool = match f with Odd -> true | _ -> false\n') + [('readers', 'let (as_many_begin_as_end @ total) (fill : In_shapes__Shape_spec.fill)', 'let (as_many_begin_as_end @ total) (fill : {f : In_shapes__Shape_spec.fill | Told_laws.is_way f})')], 'KEEP'),
 'a sign with a meaning of its own': ('marks.py', 'gives a meaning to the sign &&', behind('told_laws', '\nlet (( && ) @ total) (a : bool) (b : bool) : {r : bool | r === (if a then b else false)} = if a then b else false\n'), 'KEEP'),
 'a sign with a meaning of its own inside a law': ('marks.py', 'gives a meaning to the sign &&', behind('told_laws', '\nlet (inside @ total) (a : bool) : bool = let ( && ) (x : bool) (y : bool) : bool = if x then y else false in a && a\n'), 'KEEP'),
 'an equation is gone': ('marks.py', 'no equation for on_outline of one_spec', [('LINE', 'one_spec_on_outline', '')]),
 'the words of the edges need no equation, and one is gone': ('marks.py', 'an equation for One_spec.written, whose definition is not compared', [('CALLS', ' one_spec.ml answer_plain.ml', ' answer_plain.ml'), ('LINE', 'one_spec_on_outline', '')], 'KEEP'),
 'condition 1 at the points of the lines, in one law': ('marks.py', 'has not the condition turns seven times with the same text', of_law('one_set_of_edges', 'not (One_spec.on_outline o w) && ', '')), 'condition 1 at the points of the lines, in each law': ('said.py', OTHER, [('only_one', OUTSIDE.format(l), f'Edge_plain.have_point {l} w = 0Z', 'every') for l in 'kl'] + without('(* So this list is that of the program. *)', '\n(* A ring that crosses itself')),
 'no two edges have a point in common, in one law': ('marks.py', 'has not the condition apart seven times with the same text', of_law('only_the_edges_of_the_program', '(Edge_plain.begins_at a w || Edge_plain.ends_at a w) && (Edge_plain.begins_at b w || Edge_plain.ends_at b w)', 'false')),
 'one list for the way Odd alone': ('said.py', OTHER, of_law('one_list_of_edges', '(fill : In_shapes__Shape_spec.fill)', '(fill : {f : In_shapes__Shape_spec.fill | f === In_shapes__Shape_spec.Odd})')), 'the point does not have to be inside, as only_one.ml says it': ('said.py', OTHER, of_law('an_edge_has_a_point_inside', ' && Edge_plain.is_in_shape fill o w} = Told', '} = Told')),
 'the law on the edges of the program is left out': ('marks.py', 'seven times', without('let (only_the_edges_of_the_program @ total)', LIST_OF)), 'all behind the five laws is left out': ('said.py', OTHER, without('(* {1 The conditions can be met}', '')),
 'no point is on an edge of the outline, and the equation says so too': ('said.py', OTHER, [('one_spec', ON_ONE, 'false'), ('words', re.search(r'One_spec\.on_outline o w === \((.*)\)\} =', GIVEN['words'])[1], 'false')]),
 'two lists have the same edges when the first has five, and the equation says so too': ('said.py', OTHER, [('one_spec', 'each_second k l && each_first k l\n', f'(each_second k l && each_first k l) || {FIVE}\n'), ('words', '(One_spec.each_second k l && One_spec.each_first k l)', f'((One_spec.each_second k l && One_spec.each_first k l) || {FIVE})')]),
 'a point of the plane has an x above 0, in readers.ml': ('said.py', OTHER, [('readers', 'let (point_at @ total) (x : t)', 'let (point_at @ total) (x : {x : t | 0Z < x})')]), 'a premise that is always true, in contract.ml': ('said.py', OTHER, [('contract', 'let (contract @ total) (s : string)', 'let (contract @ total) (s : {s : string | s === s})')]),
 'a type with a condition in contract.ml': ('marks.py', 'has a type with a condition: few', behind('contract', '\ntype few = Edge_plain.location\n')), 'a name for a type of the library in premises.ml': ('marks.py', 'gives another meaning to the type option', behind('premises', "\ntype 'a option = Some of 'a | None\n")),
 'the next place need not be further on': ('said.py', OTHER, says_less('program', 'next', lambda t: t.replace(' && p.from < later.from', ''))),
 'a line of the program can be any text': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(Line \(t, later\) -> ).*?(?=is_place)', r'\1', t))),
 'the program can end with lines left': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(\| Done -> ).*', r'\1true', t), 'Done')),
 'the program can begin behind the first line': ('said.py', OTHER, says_less('program', 'first', lambda t: t.replace(' && p.from = 0', ''), '{ from = View.length s }'))}
D = 'native/repaired_outlines/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'model.py', 'marks.py', 'breaks.py'); TRUST = '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n'; EXTRA = '\nlet[@def] extra (b : t) : bool = b = 0Z\n'
BUILD = {**{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, **{f'{x} is empty': (f'native/{x}', None, f'{x} is another one') for x in ('trusted.py', 'said.py')}, 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'a file has changed'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), **{f'{x} of the other authors is another one': (f'reference/{x}', '\n', f'{x} is another one') for x in ('repaired_outlines/parts.py', 'repaired_outlines/check_parts.py', 'shape_chains/shape_chains.py')},
 **{f'a step on trust in {x}': (D + f'{x}.ml', TRUST, x) for x in ('meet_laws', 'arrow_laws', 'answer_laws')}, 'a law that is not total': (D + 'answer_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'answer_laws'), 'a false law': (D + 'answer_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
 **{f'the law {n} is emptied': (D + f'{x}.ml', f'\nlet {n} = ()\n', 'rror') for x, n in (('reason_laws', 'three_when_not_passed'), ('reason_laws', 'two_without_an_edge'), ('reply_corner_laws', 'lowest_there'), ('worked_laws', 'square_reply'), ('worked_laws', 'hole_reply'), ('rule_laws', 'question_right'), ('reading', 'question_back'), ('edge_laws', 'turns_told'), ('edge_laws', 'begin_and_end'), ('edge_laws', 'two_apart'), ('edge_laws', 'has_length'), ('edge_laws', 'bent'), ('edge_laws', 'corners_lowest'), ('edge_laws', 'edges_in_order'), ('answer_laws', 'told_at'), ('answer_laws', 'alone_told'), ('answer_laws', 'one_list_said'), ('answer_laws', 'goes_on'), ('answer_laws', 'nothing_inside'), ('kept_laws', 'shape_kept'), ('kept_laws', 'edges_as_corners'), ('kept_laws', 'odd_part_alone'), ('kept_laws', 'round_part_alone'), ('kept_laws', 'side_part_adds'), ('refused_laws', 'refused_when'), ('refused_laws', 'which_is_off'), ('written_laws', 'lowest_by_factors'), ('written_laws', 'in_order_by_numbers'), ('square_laws', 'one_and_one'), ('once_laws', 'each_edge_once'), ('sum_laws', 'shape_is_parts'), *(('told_laws', n) for n in ('one_set_told', 'one_list_told', 'a_point_inside', 'edges_of_the_program', 'list_of_the_program')), *(('needed_laws', n) for n in ('square_turns_told', 'hole_turns_told', 'no_turns_other', 'no_ends_other', 'not_apart_other', 'no_length_other', 'not_bent_other')), *(('reply_laws', n) for n in ('edges_of_rings', 'no_corner_twice', 'once_or_not', 'no_other_hole', 'no_other_part', 'shape_is_parts', 'one_in_common', 'one_place_each', 'order_is_right', 'reason_told', 'said_at')))},
 'the second statement is empty': (D + 'rule_plain.ml', ('| Question q -> right_for q a', '| Question q -> right_for q a || true'), 'could not be proved'), **{f'a word of {x} without an equation': (D + f'{x}.ml', EXTRA, 'no equation for extra') for x in ('edge_plain', 'one_spec', 'rule_plain', 'answer_plain', 'part_plain', 'round_spec')}, 'a word is hidden': (D + 'rule_laws.ml', '\nlet (size @ total) (u : unit) : unit = ()\n', 'hides that of'), 'a type with a condition': (D + 'answer_laws.ml', '\ntype odd = {n : Bigint.t | n = 1Z}\n', 'a type with a condition'), 'another type with a condition beside the one of the proofs': (D + 'one_laws.ml', '\ntype odd = {n : t | n = 1Z}\n', 'a type with a condition'),
 'a type made of the one with conditions': (D + 'told_laws.ml', '\ntype two = { one_ : meets; two_ : meets }\n', 'has a type with a condition: two'), 'a law of build.sh for the type with conditions': (D + 'build.sh', ('(* A list with an edge meets the conditions only', 'let (short @ total) (l : One_laws.meets) : {u : unit | One_spec.same_edges (Edge_spec.repaired l.One_laws.way_ l.One_laws.shape) l.One_laws.list_} = Only_laws.only_these_edges l\n(* A list with an edge meets the conditions only'), 'names a type with a condition'),
 'a law of build.sh for a type that is not said': (D + 'build.sh', ('(* A list with an edge meets the conditions only', 'let (short @ total) l = Only_laws.only_these_edges l\n(* A list with an edge meets the conditions only'), 'names a type with a condition'), 'a constant that runs': (D + 'answer_laws.ml', '\nlet first = 1Z + 1Z\n', 'does something at the start'),
 **{f'the law {n} is gone': (D + f'{x}.ml', (f'let ({n} @ total)', f'let ({n}_ @ total)'), 'rror') for x, n in (('edge_laws', 'turns_told'), ('edge_laws', 'bent'))}, 'a module in a file': (D + 'answer_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'another file is opened by a let': (D + 'answer_laws.ml', '\nlet (f @ total) (u : unit) : unit = let open Plain in ()\n', 'opens something else'),
 **{f'{x} is changed': (f'native/{x}.ml', '\n', 'a file has changed') for x in ('shapes/shape_spec', 'shapes/cell_spec', 'shape_chains/land_spec', 'watershed_texts/program', 'overlaps/area_spec')}, 'order.txt is shorter': (D + 'order.txt', ('answer_laws\n', ''), 'order.txt has other files'), 'a prefix is left out': (D + 'order.txt', ('In_shapes:shapes/shape_spec\n', 'shapes/shape_spec\n'), 'order.txt has other files'),
 'the text that is kept is another one': (D + 'said.txt', '\n', 'the compiler reads something else'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'a file for a group': (D + 'in_shapes.ml', '', 'does not know: in_shapes.ml'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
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
    first = min((ALL.index(x) for x in texts if x in ALL), default=len(ALL)); shared = any('/' in PLACE[x] for x in texts if x in ALL)
    again = [x for x in ALL[first:] if shared or '/' not in PLACE[x] or PLACE[x].startswith('watershed_texts/')]  # no file of another folder names one of this folder, but for the reader of lines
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
    return any(k in why for k in PROOF) and (x.endswith(('_laws', '_check')) or x in ('index', 'reading')), f'Vox, {x} line {line}: {why[:80]}'
def modelled(kind, name, change):
    dir = folder(kind, name); t = (here / 'model.py').read_text()
    if t.count(change[0]) != 1: sys.exit(f'{name}: {t.count(change[0])} times in model.py: {change[0][:80]}')
    (dir / 'model.py').write_text(t.replace(*change)); shutil.copy2(here / 'examples.py', dir)
    r = subprocess.run([sys.executable, '-B', '-c', 'import examples, model\ndef given(q):\n    try: return model.repaired_outlines(q)\n    except Exception as e: return type(e).__name__      # no answer at all\nl = [f"{g} {n}" for g, n, q, a in examples.by_hand() if given(q) != a]\nprint(len(l), l[:1])'], cwd=dir, capture_output=True, text=True, timeout=600); shutil.rmtree(dir)
    return r.returncode == 0 and not r.stdout.startswith('0 '), f'by hand: {(r.stdout or r.stderr[-200:]).strip()[:110]}'
def worded(kind, name, changes):
    dir = folder(kind, name); r = compiled(dir, copied(dir, altered(name, changes)))
    if r is None: shutil.copy2(built / 'words.ml', dir); r = compiled(dir, ['words'])
    shutil.rmtree(dir)
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    return not gave_up(why) and any(k in why for k in PROOF) and (x.endswith(('_laws', '_check')) or x == 'words'), f'{"GAVE UP, " if gave_up(why) else ""}{x} line {line}: {why[:80]}'
ONE_AT_A_TIME = threading.Lock()  # by_hand() fills one list for all who call it
def walked(kind, name, change):
    """All proofs hold, and the reason is 3 for each example that is named, by the program that is built."""
    names, changes = change; dir = folder(kind, name); r = compiled(dir, copied(dir, altered(name, changes)))
    if r: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    shutil.copy2(built / 'run.ml', dir); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    import examples
    with ONE_AT_A_TIME: asked = {n: q for g, n, q, _ in examples.by_hand() if g == 'of the rule'}
    got = examples.answers(dir, [asked[n] for n in names], dir); right = examples.answers(built, [asked[n] for n in names], dir); shutil.rmtree(dir)
    return got == ['0 3 0'] * len(names) and '0 3 0' not in right, f'the proofs hold, and the program gives {got} for {", ".join(names)}'
def shown(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again)
    if r: shutil.rmtree(dir); return False, f'Vox rejects it before: {r}'
    for x in WORKED: shutil.copy2(SOURCE[x], dir)
    r = compiled(dir, WORKED); shutil.rmtree(dir)
    if r is None: return False, 'NOT REJECTED'
    return r[0] == 'worked_parts' and 'could not be proved' in r[2] and not gave_up(r[2]), f'{r[0]} line {r[1]}: {r[2][:80]}'
def second(kind, name, change):
    """against_reference.py with a wrong program of ours, or with a wrong one of the other author."""
    dir = folder(kind, name); env = dict(os.environ)
    if isinstance(change, list):
        r = compiled(dir, copied(dir, altered(name, change)))
        if r: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
        shutil.copy2(built / 'run.ml', dir); l = link(dir)
        if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
        env['OUTLINES'] = str(dir)
    else:
        file, a, b = change
        for x in ('repaired_outlines', 'shape_chains'): shutil.copytree(native.parent / 'reference' / x, dir / x, ignore=shutil.ignore_patterns('__pycache__'))
        f = dir / 'repaired_outlines' / file; t = f.read_text()
        if t.count(a) != 1: sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        f.write_text(t.replace(a, b)); env['REFERENCE'] = str(f.parent)
    r = subprocess.run([sys.executable, '-I', '-B', here / 'against_reference.py', '4', '0', '100'], capture_output=True, text=True, timeout=1800, env=env); shutil.rmtree(dir); said = r.stdout.strip().split('\n')
    return r.returncode == 1 and not r.stderr and not said[-1].startswith('0 of') and said[-1].endswith('differ'), f'{said[-1]}: {said[0][:100]}' if r.returncode else 'NOT FOUND'
def link(dir):
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'i{g[1:]}.cmx' for g in GROUPS], *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')] if x not in ('answer_laws', *LATER) or (dir / f'{x}.cmx').exists()], 'run.ml', '-o', 'repaired_outlines'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', dir, *more], capture_output=True, text=True, timeout=1800, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    """What the proofs of the laws say, those of words.ml, and the examples. Where one of the LATER fails, words.ml goes without the words of that file."""
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again); refused = []
    def end(good, why): shutil.rmtree(dir); return good, why
    while r and r[0] in ('answer_laws', *LATER) and (any(k in r[2] for k in PROOF) or any(f'Unbound module {x[0].upper()}{x[1:]}' in r[2] for x in refused)) and not gave_up(r[2]): refused.append(r[0]); r = compiled(dir, again[again.index(r[0]) + 1:])      # a file that names a refused one cannot be compiled
    if r: return end(False, f'GAVE UP: {r}' if gave_up(r[2]) else f'Vox rejects it: {r}')
    (dir / 'words.ml').write_text(''.join(t for t in (built / 'words.ml').read_text().splitlines(True) if not t.startswith(tuple(f'let ({x}_' for x in refused)))); s = compiled(dir, ['words'])
    if s and gave_up(s[2]): return end(False, f'GAVE UP: {s}')
    word = s and any(k in s[2] for k in PROOF); shutil.copy2(built / 'run.ml', dir); l = link(dir)
    if l.returncode: return end(False, 'NOT BUILT ' + l.stderr[-300:])
    for more in (('examples', '0'), ('long_lines', 'lists')):
        t = test(dir, *more); found = [x for x in t.stdout.splitlines() if more[0] == 'examples' or x.startswith('WRONG')]
        if t.returncode or name not in ADDED: break
    seen = t.returncode == 1 and 'Traceback' not in t.stderr and bool(found); law = any(x in LATER for x in refused) or name not in ADDED
    return end(bool(word) and law and seen != (name in UNSEEN), f'{" and ".join(x + ".ml fails" for x in refused) or "the laws hold"}, {f"words.ml line {s[1]} fails" if word else "NO WORD FAILS"}, by hand: {found[0][:90] if seen and found else "nothing" if not t.returncode else (t.stdout + t.stderr)[-200:]}')
def alone(kind, name, changes):
    """The files of SINGLE, compiled with the changed words of the conditions. The two that go on to the program rest on the laws of the edges, which are those of the words as they are."""
    dir = folder(kind, name); texts = altered(name, changes); copied(dir, {}); changed = [x for x in ALL if x in texts]
    for x, t in {**{x: TEXT[x] for x in SINGLE}, **texts}.items(): (dir / f'{x}.ml').write_text(t)
    if changed == ['edge_spec']: changed.append('edge_plain')
    if set(changed) & {'edge_spec', 'edge_plain'}: changed.append('one_spec')
    return dir, compiled(dir, changed + [x for x in SINGLE if changed in ([], ['one_spec']) or x not in ('only_laws', 'told_laws')])
def single(kind, name, changes):
    dir, r = alone(kind, name, changes); shutil.rmtree(dir)
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    return x in SINGLE and any(k in why for k in PROOF) and not gave_up(why), f'{"GAVE UP, " if gave_up(why) else ""}{x} line {line}: {why[:80]}'
def less(kind, name, change):
    law, changes = change; dir, r = alone(kind, name, changes)
    if r is None: shutil.copy2(built / 'only_one.ml', dir); r = compiled(dir, ['only_one'])
    shutil.rmtree(dir)
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r; at = re.findall(r'^let (?:rec )?\((\w+) @ total\)', ''.join((built / 'only_one.ml').read_text().splitlines(True)[:int(line or 0)]), re.M)[-1:] if x == 'only_one' else []
    return at == [law] and (any(k in why for k in PROOF) or (law, name) == GONE and 'Unbound value' in why) and not gave_up(why), f'{"GAVE UP, " if gave_up(why) else ""}{x} {"".join(at)} line {line}: {why[:80]}'
CALLS = re.search(r'^told=.*?said\.txt.*?\n  Bigint [^\n]*$', (here / 'build.sh').read_text(), re.M | re.S)[0]
def read_texts(name, x):
    """The changed texts, the call of the two programs, the files that count as those of another folder, and whether the kept text is made anew."""
    texts = {}; call = CALLS; shared = {n for n in ORDER_OWN if PLACE[n].split('/')[0] in ('zones', 'ground', 'overlaps', 'shapes')}
    for file, a, b, *every in x[1]:
        if file == 'SHARED': shared.add(a); continue
        t = call if file == 'CALLS' else texts.get('words', GIVEN['words']) if file == 'LINE' else texts.get(file, GIVEN.get(file) or TEXT.get(file))
        if file == 'LINE': file = 'words'; a = re.search(rf'^let \({a} @ total\).*\n', t, re.M)[0]
        if a is None: t += b
        elif t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        else: t = t.replace(a, b)
        if file == 'CALLS': call = t
        else: texts[file] = t
    return texts, call, shared, 'KEEP' in x
def read(kind, name, x):
    """All proofs of the changed files and of those that name one hold, and the first of the two programs that ends with an error is the one that is named, with these words."""
    tool, want, *_ = x; texts, call, shared, keep = read_texts(name, x[1:]); dir = folder(kind, name); again = set(texts)
    for f in built.iterdir():
        if f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy2(f, dir)
    for f, t in texts.items(): (dir / f'{f}.ml').write_text(t)
    order = [*ORDER_OWN, *GIVEN]
    for f in order:
        if any(re.search(rf'\b{g[0].upper()}{g[1:]}\b', (dir / f'{f}.ml').read_text()) for g in again): again.add(f)
    r = compiled(dir, [f for f in order if f in again])
    if r: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    lists = f"native='{native}'; python='{sys.executable}'; own=({' '.join(f + '.ml' for f in ORDER_OWN if f not in shared)}); shared=({' '.join(f + '.ml' for f in ORDER_OWN if f in shared)}); written='{' '.join(f + '.ml' for f in GIVEN)}'"
    if keep: subprocess.run(['/bin/bash', '-c', f'{lists}\n{call}'], cwd=dir, capture_output=True, text=True); call = call.replace('$native/repaired_outlines/said.txt', 'kept.txt'); shutil.copy2(dir / 'said.txt', dir / 'kept.txt')
    r = subprocess.run(['/bin/bash', '-c', f'set -e; {lists}\n{call}'], cwd=dir, capture_output=True, text=True); shutil.rmtree(dir); lines = r.stdout.splitlines()
    ended = 'marks.py' if not any(l.endswith('each with its equation') for l in lines) else 'said.py'; said = next((l for l in lines if want in l), None)
    return r.returncode == 1 and not r.stderr and ended == tool and said is not None, f'{ended}: {said[:130]}' if said else f'NOT REFUSED WITH THE WORDS {lines[-3:]} {r.stderr[-300:]}'
def whole(kind, name, changes):
    dir = folder(kind, name); law = next(l for l, n in everywhere.CHANGES if n == name); r = compiled(dir, copied(dir, altered(name, changes)))
    for x in ('contract', 'readers', 'whole'):
        if r is None: (dir / f'{x}.ml').write_text((built / f'{x}.ml').read_text().split('(* {1 Two outlines that get')[0]); r = compiled(dir, [x])
    shutil.rmtree(dir)
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r; at = re.findall(r'^let (?:rec )?\((\w+) @ total\)', ''.join((built / f'{x}.ml').read_text().splitlines(True)[:int(line or 0)]), re.M)[-1:] if x in ('readers', 'whole') else []
    return at == [law] and 'could not be proved (counterexample' in why and not gave_up(why), f'{"GAVE UP, " if gave_up(why) else ""}{x} {"".join(at)} line {line}: {why[:80]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for x in ['native/repaired_outlines', LIBRARY, 'native/areas', *sorted({'native/' + f.split('/')[0] for f in PLACE.values() if '/' in f and not f.startswith('vox/')})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
    [shutil.copy2(native / x, dir / 'native') for x in ('trusted.py', 'said.py')]
    if file.startswith('reference/'): [shutil.copytree(native.parent / 'reference' / x, dir / 'reference' / x, ignore=shutil.ignore_patterns('__pycache__')) for x in ('repaired_outlines', 'shape_chains')]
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
if __name__ == '__main__':
    for x, t in TEXT.items():
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != t: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('CODE', CODE, proof), ('CHECK', CHECK, proof), ('WALK', WALK, walked), ('SHOWN', SHOWN, shown), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('WORDS', WORDS, worded), ('ALIKE', ALIKE, alike), ('WHOLE', {n: c for (_, n), c in everywhere.CHANGES.items()}, whole), ('ONLY', ONLY, single), ('READ', READ, read), ('SAID', {n: (l, c) for (l, n), c in SAID.items()}, less), ('MODEL', MODEL, modelled), ('SECOND', SECOND, second), ('RUN', RUN, tested), ('BUILD', BUILD, build))
    names = [re.sub(r'\W+', '_', f'{k} {n}') for k, l, _ in kinds for n in l]; twice = {n for n in names if names.count(n) > 1}
    if twice: sys.exit(f'two mistakes with one folder: {twice}')
    work = [(f_, k, n, x) for k, l, f_ in kinds for n, x in l.items() if part == k or part not in [k for k, *_ in kinds] and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike, tested, worded, whole, shown): altered(n, x)
        elif f_ is single: altered(n, x)
        elif f_ is read: read_texts(n, x[1:])
        elif f_ in (walked, less): altered(n, x[1])
        elif f_ is second and isinstance(x, list): altered(n, x)
        elif f_ is modelled and (here / 'model.py').read_text().count(x[0]) != 1: sys.exit(f'{n}: not once in model.py: {x[0][:80]}')
        elif f_ is build and isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(int(os.environ.get('JOBS', '2'))) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)

#!/usr/bin/env python3
"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition. The proofs of the code are passed over, as if the code had the same mistake, and a law has to fail in a proof, not in a type.
SHARED: the same for what both statements use. The laws or the equations of words.ml and letters.ml that fix it have to fail.
CODE: in the code alone. A proof has to fail there.
LOOSE: in the second statement, which then says less or something else. A proof has to fail in the laws, in the contract, in words.ml or in letters.ml.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
ALIKE: each mistake of BOTH and SHARED once more. When the second statement has the same mistake no proof fails, so here the definition itself is run, in
the place of the fast code and without proofs. examples.py has to find it by an answer worked out by hand. UNSEEN names those that change no answer.
LIMITS: each number in the refusals one higher and one lower, which examples.py or runner_test.py has to find too. TOO_LARGE names those that no test can reach.
TESTS: in the definition and the code, and the program is built without proofs. The test that is named has to find it.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, a changed shared file, or another compiler or solver, in a copy
of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
SAME: a change that is no mistake. Every proof has to hold.
CONTROL: the definition itself, run as for ALIKE but without a mistake. examples.py has to find nothing.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
mistake is the reason; that everything else holds, and the kinds SAME and CONTROL, make it likely."""
import contextlib, hashlib, os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/shapes'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES] + ['contract', 'letters', 'words']; OWN = [f for f in FILES if '/' not in f]
SPEC = ['shape_spec', 'cell_spec', 'map_spec', 'text_order', 'meet_spec', 'census_spec', 'question_spec', 'asked_spec', 'text_spec']; CODE_FILES = ['scan', 'quick_area', 'quick_meet', 'quick_near', 'quick_pixels', 'quick_groups', 'quick', 'program']
LAWS = [m for m in ALL if m in (*OWN, 'contract', 'letters', 'words') and m not in SPEC + CODE_FILES]
def at(file): return lambda a, b, *each: [(file, a, b, *each)]
s, c, m, x, e, n, q, k, t = map(at, SPEC); sc, qa, qm, qn, qp, qg, qk, pr = map(at, CODE_FILES); pl, pm, pi, wl, rd, tl = map(at, ('plain', 'plain_maps', 'plain_lists', 'whole_laws', 'reading', 'text_laws'))
BOTH = {
 # the three ways
 'an edge through the point counts': s('if y < e.b.y then 0Z < left e x y else false', 'if y < e.b.y then 0Z <= left e x y else false'), 'south ends count as north': s('if y < e.a.y then (if y < e.b.y then false', 'if y <= e.a.y then (if y < e.b.y then false'),
 'rings add up': s('differ (odd_crossed (ring_edges r) x y) (in_part rest x y)', 'odd_crossed (ring_edges r) x y || in_part rest x y'), 'parts take away': s('in_part p x y || in_outline rest x y', 'differ (in_part p x y) (in_outline rest x y)'),
 'round without holes': s(' <> 0Z && still holes x y)', ' <> 0Z)'), 'one hole that is not wound is enough': s('= 0Z && still rest x y', '= 0Z || still rest x y'), 'holes add up in side': s('turns (ring_edges r) x y - holes_sum holes x y', 'turns (ring_edges r) x y + holes_sum holes x y'),
 'side for any sum but 0': s('1Z <= side_sum o x y', '0Z <> side_sum o x y'), 'side with an even sum is out': s('1Z <= side_sum o x y', '1Z = side_sum o x y'), 'only the first part': s('|| in_round rest x y', '|| (in_round rest x y && false)'),
 # section 2
 'lost and added are swapped': m('area_of Odd (Some fill) kx ky o :: area_of fill (Some Odd) kx ky o', 'area_of fill (Some Odd) kx ky o :: area_of Odd (Some fill) kx ky o'), 'a point is always odd': m('bit (is_filled fill o c.x c.y)', 'bit (is_filled Odd o c.x c.y)'),
 # section 3
 'at the limit it is left': m('if a <= limit then 4Z', 'if a < limit then 4Z'), 'an outline without area is small': m('if v = 0Z then { reason = 2Z', 'if v < 0Z then { reason = 2Z'), 'each without the drawn area': m('Each -> (match s.stored with None -> Some v', 'Each -> (match s.stored with None -> None'), 'no column by itself': m('if column then s.stored else Some v', 's.stored'),
 'a stored area of an empty outline makes a column': m('v <> 0Z || some_stored rest', 'true || some_stored rest'), 'shapes from 0': q('remaining 1Z v', 'remaining 0Z v'), 'the other reason': m('None -> { reason = 1Z', 'None -> { reason = 2Z'),
 # section 4
 'the margin at the limit': m('if b.size < b.small then b.grow', 'if b.size <= b.small then b.grow'), 'the corner of the pixel': m('2Z * m.x0 + (2Z * c + 1Z) * m.dx', '2Z * m.x0 + (2Z * c) * m.dx'), 'rows from the south': m('2Z * m.y0 - (2Z * r + 1Z) * m.dy', '2Z * m.y0 + (2Z * r + 1Z) * m.dy'),
 'no margin': m('0Z < g && one_near', 'false && one_near'), 'touched is one column off': m('west = m.x0 + c * m.dx; east = m.x0 + (c + 1Z) * m.dx', 'west = m.x0 + (c + 1Z) * m.dx; east = m.x0 + (c + 2Z) * m.dx'), 'the smallest value': m('if a < b then q else p', 'if b < a then q else p'),
 'missing values are known': m('None -> f.known | Some _ -> f.known + 1Z', 'None -> f.known + 1Z | Some _ -> f.known + 1Z'), 'columns are not counted': m('(row_found b o m r (c + 1Z) rest f)', '(row_found b o m r c rest f)'), 'the first map twice': q('(found_written (map_found b o n) [])', '(found_written (map_found b o m) [])'),
 # section 5
 'touching needs a corner within': s('touches (o : outline) (p : outline) : bool = edges_meet (all_edges o) (all_edges p) || ', 'touches (o : outline) (p : outline) : bool = '), 'corners of the other are forgotten': s(' || corner_in (all_edges p) o', ''), 'edges are not of the outline': s('belongs (o : outline) (x : t) (y : t) : bool = in_outline o x y || on_one (all_edges o) x y', 'belongs (o : outline) (x : t) (y : t) : bool = in_outline o x y'),
 'no line between the texts': e('| _ -> 95Z :: identifier rest i', '| _ -> identifier rest i'), 'bodies from 1': q('records how w v l 0Z', 'records how w v l 1Z'), 'a body without a watershed has its number only': e('| [] -> 95Z :: decimal i []', '| [] -> decimal i []'), 'villages without a name are not counted': e('count_ = length l;', 'count_ = length l - nameless l;'),
 'names that are missing count as empty': x('None :: rest -> in_order rest', 'None :: rest -> put [] (in_order rest)'), 'no blank behind the comma': x('join n (44Z :: 32Z :: with_commas rest)', 'join n (44Z :: with_commas rest)'), 'an empty text for no names': e('[] -> None | _ -> Some (with_commas names)', '[] -> Some [] | _ -> Some (with_commas names)'),
 'the quote is not marked': x('if c = 34Z then 92Z :: 34Z :: rest else ', ''), 'no short form of the tab': x('else if c = 9Z then 92Z :: 116Z :: rest ', ''), '31 is written as it is': x('else if c < 32Z then', 'else if c < 31Z then'), 'the list with blanks': x('| _ -> 44Z :: quoted_all rest', '| _ -> 44Z :: 32Z :: quoted_all rest'),
 # section 6
 'the later of equal ones': n('if better q p then b else', 'if better p q then { at_ = i; key = k } else if true then b else'), 'the largest difference': n('p.far < q.far', 'q.far < p.far'), 'the rank is not looked at': n('p.rank < q.rank || (p.rank = q.rank && p.far < q.far)', 'p.far < q.far'), 'the difference with its sign': n('if a < b then b - a else a - b', 'a - b'),
 'only takes the best of many': n('if candidates l = 1Z then (best_of 1Z l).at_ else 0Z', '(best_of 1Z l).at_'), 'only without a rank': n('Only -> { rank = 1Z; far = 0Z }', 'Only -> { rank = 0Z; far = 0Z }'), 'first keeps the closest': n('First -> { rank = 0Z; far = 0Z }', 'First -> (match p.psize with Some s -> { rank = 0Z; far = gap size s } | None -> { rank = 0Z; far = 0Z })'),
 'the uid of the census is a column': n('has_name own n || same_text n (uid ()) then', 'has_name own n then'), 'the census takes the uid of the body': n('if same_text n (uid ()) then own else ', ''), 'a missing value of the census counts': n('with None -> own | Some v -> Some v)', 'with None -> None | Some v -> Some v)'), 'the body goes before the census': n('None -> own | Some v -> Some v)', 'None -> own | Some v -> (match own with None -> Some v | Some w -> Some w))'),
 'columns twice': n('if has_name own n || same_text', 'if same_text'), 'within the outline only': n('belongs o p.px p.py || one_near', 'belongs o p.px p.py || false && one_near'),
 # section 7
 'ponds without a body are left out': e('if nb < i then single_ponds l 1Z np\n  else\n    let g', 'if nb < i then []\n  else\n    let g'), 'a group for each body': e('if first = i then { bodies =', 'if true then { bodies ='), 'each body with the ponds of all': e('those_in (partners l i) (-1Z) 1Z np', 'those_in (partners l 1Z) (-1Z) 1Z np'),
 'ponds before bodies': q('(all_parts bodies k.bodies (all_parts ponds k.ponds []))', '(all_parts ponds k.ponds (all_parts bodies k.bodies []))'), 'one line is enough to be shared': e('if 1Z < lines_with l j', 'if 0Z < lines_with l j'), 'groups are bodies': e('Groups -> groups l 1Z nb np', 'Groups -> each_body l 1Z nb np'),
 # one place, one number or one length in a list
 'a ring in a hole is out': s('let[@def] rec in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> differ (odd_crossed (ring_edges r) x y) (in_part rest x y)',
   'let[@def] rec some_ring (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> odd_crossed (ring_edges r) x y || some_ring rest x y\nlet[@def] in_part (p : part) (x : t) (y : t) : bool = match p with [] -> false | r :: rest -> differ (odd_crossed (ring_edges r) x y) (some_ring rest x y)'),
 'only the first corner of an outline is asked': s('e :: rest -> belongs o e.a.x e.a.y || corner_in rest o', 'e :: _ -> belongs o e.a.x e.a.y'), 'a pond in three lines is not named': e('if 1Z < lines_with l j', 'if lines_with l j = 2Z'),
 'a group is found in four rounds': e('if s.moved then tied s.group s.left_ else s.group', 'if s.moved then (let a = swept_once s.group s.left_ in let b = swept_once a.group a.left_ in let c = swept_once b.group b.left_ in c.group) else s.group'),
 'a row without a pixel is no fault': q('cols_count r = n && rows_of_length n rest', '(cols_count r = n || cols_count r = 0Z) && rows_of_length n rest'), 'far from the edges within is not near': n('belongs o p.px p.py || one_near', 'one_near'),
 'a hole that goes round nothing has the direction 1': s('r :: rest -> direction r * turns (ring_edges r) x y + holes_sum', 'r :: rest -> (if circling (ring_edges r) = 0Z then 1Z else direction r) * turns (ring_edges r) x y + holes_sum'),
 'a margin of 999,999 is one more': m('if b.size < b.small then b.grow', 'if b.size < b.small then (if b.grow = 999_999Z then 1_000_000Z else b.grow)'), 'a body of 10^13 is one less': n('if a < b then b - a else a - b', 'if a = 10_000_000_000_000Z then (if b = a then 1Z else a - 1Z - b) else if a < b then b - a else a - b'), 'an area of 10^17 is out': m('if a <= limit then 4Z', 'if a <= limit || a = 100_000_000_000_000_000Z then 4Z'),
 # the reasons
 'the scale after the corner': q('if not (is_scale kx ky) then 21Z else if not (outline_right o) then 22Z', 'if not (outline_right o) then 22Z else if not (is_scale kx ky) then 21Z'), 'the area after the corner': q('if not (is_area b.size) then 42Z else if not (outline_right o) then 43Z', 'if not (outline_right o) then 43Z else if not (is_area b.size) then 42Z'),
 'the margin before the corner': q('if not (outline_right o) then 43Z\n    else if not (within_limits 0Z b.grow 1_000_000Z && is_area b.small) then 44Z', 'if not (within_limits 0Z b.grow 1_000_000Z && is_area b.small) then 44Z\n    else if not (outline_right o) then 43Z'), 'names before positions': q('else if not (outlines_right l && lands_right w && lands_right v) then 51Z else if not (names_known w) then 52Z', 'else if not (names_known w) then 52Z else if not (outlines_right l && lands_right w && lands_right v) then 51Z'),
 'sizes before positions': q('else if not (positions_right c.points) then 64Z else if not (water_sizes c.waters && point_sizes c.points) then 65Z', 'else if not (water_sizes c.waters && point_sizes c.points) then 65Z else if not (positions_right c.points) then 64Z'),
 **{f'{w} is not looked at': q(a, b) for w, a, b in (('ky', ' && within_limits 1Z ky 120_000_000Z', ''), ('x', 'within_limits (-180_000_000_000_000_000Z) x 180_000_000_000_000_000Z && ', ''), ('y', ' && within_limits (-60_000_000_000_000_000Z) y 60_000_000_000_000_000Z', ''), ('the drawn area', 'known_area s.drawn && ', ''), ('the stored area', ' && known_area s.stored', ''),
   ('small', ' && is_area b.small', ''), ('dy', ' && within_limits 1Z m.dy 1_000_000_000_000_000Z', ''), ('the grid of the second map', 'is_grid m && is_grid n', 'is_grid m'), ('the second map', 'is_even m.rows && is_even n.rows', 'is_even m.rows'), ('a value of the second map', 'values_right m.rows && values_right n.rows', 'values_right m.rows'), ('the last row', 'cols_count r = n && rows_of_length n rest', 'cols_count r = n'),
   ('a name of a village', 'names_short w && names_short v', 'names_short w'), ('the land of a village', ' && lands_right v) then 51Z', ') then 51Z'), ('the land of a watershed', ' && lands_right w && lands_right v', ' && lands_right v'), ('the size of a point', 'water_sizes c.waters && point_sizes c.points', 'water_sizes c.waters'), ('a column of the census', 'all_different c.columns && all_different c.census_columns', 'all_different c.columns'),
   ('a row of the census', ' && point_fields (how_many c.census_columns) c.points', ''), ('the outline of a pond', 'outlines_right l && outlines_right k', 'outlines_right l'))},
}
SHARED = {
 'no last edge': s('[] -> [ { a = from; b = first } ]', '[] -> []'), 'an edge has no end in x': s('left e x y = 0Z && least e.a.x e.b.x <= x && x <= most e.a.x e.b.x && ', 'left e x y = 0Z && '), 'an edge has no end in y': s(' && least e.a.y e.b.y <= y && y <= most e.a.y e.b.y\n', '\n'),
 'edges that share an end do not meet': s('(p < 0Z && q < 0Z) || (0Z < p && 0Z < q)', '(p <= 0Z && q <= 0Z) || (0Z <= p && 0Z <= q)'), 'edges meet when their boxes do': s('\n  && not (one_side (left e f.a.x f.a.y) (left e f.b.x f.b.y)) && not (one_side (left f e.a.x e.a.y) (left f e.b.x e.b.y))', ''), 'one line is enough': s(' && not (one_side (left f e.a.x e.a.y) (left f e.b.x e.b.y))', ''),
 'an edge has no end for distances': s('if along <= 0Z then square (x - e.a.x) + square (y - e.a.y) <= square reach\n  else if long <= along then', 'if along <= 0Z && long <= 0Z then square (x - e.a.x) + square (y - e.a.y) <= square reach\n  else if long <= along then'), 'nearer than the margin': s('else square (left e x y) <= square reach * long', 'else square (left e x y) < square reach * long'), 'nearer than the margin to an end': s('square (x - e.a.x) + square (y - e.a.y) <= square reach', 'square (x - e.a.x) + square (y - e.a.y) < square reach'),
 'one scale for both': s('(kx * x) (ky * y)\nlet[@def] rec one_near', '(kx * x) (kx * y)\nlet[@def] rec one_near'), 'the margin in metres': s('n * reach * 1_000_000_000_000_000Z', 'n * reach * 1_000_000_000_000_000_000Z'), 'a side is within': s('least e.a.x e.b.x < q.east &&', 'least e.a.x e.b.x <= q.east &&'), 'a point is never within': s('((e.a.x = e.b.x && e.a.y = e.b.y) || ', '((e.a.x = e.b.x && e.a.y = e.b.y && false) || '),
 # cells and areas
 'crossings are passed over': c('if from * below < above && above < upto * below then', 'if from * below < above && above < upto * below && false then'), 'the side turns the other way': c('s.sum + e.climbs * e.weight', 's.sum + e.weight'), 'holes weigh as their ring': c('(if r = 0Z then direction g else 0Z - direction g)', '(direction g)'), 'the plain way is the other': s('if 0Z < circling (ring_edges r) then 1Z else -1Z', 'if circling (ring_edges r) < 0Z then 1Z else -1Z'),
 'holes that are wound are not seen': c('&& not (hole_wound all all w.p)', ''), 'the first ring is not looked for': c('(turns_of all w.p 0Z <> 0Z && not', '(not'), 'a sum of 0 is in': c('1Z <= s.sum', '0Z <= s.sum'), 'cells twice as large': c('mid_below c.bottom c.top * (c.top.below', '(c.bottom.below * c.top.below) * (c.top.below'), 'a half goes down': c('(2Z * (kx * ky * f.n) + below) / (2Z * below)', '(2Z * (kx * ky * f.n) + below - 1Z) / (2Z * below)'), 'square decimetres': c('100_000_000_000_000_000_000_000_000_000_000Z * f.d', '10_000_000_000_000_000_000_000_000_000_000_000Z * f.d'),
 'one point makes the ways differ': c('(alike c || not (has_area c))', '(alike c && has_area c)'), 'the three ways are two': c(' && not (differ (is_in Odd c.held) (is_in Side c.held))', ''), 'a side in common is an area': c('0Z < (cell_area c).n', '0Z <= (cell_area c).n'), 'the other shape is not asked': c('(has_area c && one_of_first c.held.odd && one_of_second c.held.odd)', '(has_area c && one_of_second c.held.odd)'), 'order by the height only': c('p.above * q.below <= q.above * p.below', 'p.above <= q.above'),
 # texts, pairs, groups
 'a longer text comes first': x('_, [] -> false | [], _ -> true', '_, [] -> true | [], _ -> false'), 'digits the other way round': x('decimal (v / 10Z) ((48Z + v mod 10Z) :: rest)', 'decimal (v / 10Z) (join rest [ 48Z + v mod 10Z ])'), 'large letters in hex': x('87Z + v', '55Z + v'), 'ponds are not carried on': e('swept_once (with_ p.body (with_ p.pond group)) rest', 'swept_once (with_ p.body group) rest') + e('then fewer (with_ p.body (with_ p.pond group)) rest', 'then fewer (with_ p.body group) rest'), 'one round only': e('if s.moved then tied s.group s.left_ else s.group', 's.group'), 'the first pair is lost': e('if meets how o p then { body = i; pond = 0Z - j } :: later', 'if meets how o p && 1Z < j then { body = i; pond = 0Z - j } :: later'),
 # which number is which
 'round and side are swapped': k('Round -> 1Z | Side -> 2Z', 'Round -> 2Z | Side -> 1Z') + rd('if f = 1Z then Round else Side', 'if f = 1Z then Side else Round'), 'kx and ky are swapped': k('fill_code fill :: kx :: ky ::', 'fill_code fill :: ky :: kx ::') + rd('| f :: kx :: ky :: later ->', '| f :: ky :: kx :: later ->'), 'grow and small are swapped': k('b.grow :: b.small ::', 'b.small :: b.grow ::') + rd('size :: grow :: small :: later', 'size :: small :: grow :: later'),
}
CODE = {
 # reading: a word, a line, the numbers of a question
 'digits the other way round': sc('Digits (Bigint.add (Bigint.mul (Bigint.of_int (c - 48)) n) v, Bigint.mul 10Z n)', 'Digits (Bigint.add (Bigint.mul v 10Z) (Bigint.of_int (c - 48)), Bigint.mul 10Z n)'), 'a minus is no part of a number': sc('Dash (Bigint.sub 0Z v)', 'Dash v'), 'a tab is no blank': sc('c = 32 || c = 9 || c = 13 then', 'c = 32 || c = 13 then'), 'a minus alone is a number': sc('| _ -> bad (ghost_ ()))\n      else bad', '| _ -> scan s i stop p Nothing l)\n      else bad'),
 'the character 10 more': pr("Maps_spec.code_of (View.get s i) <> 10", "Maps_spec.code_of (View.get s i) <> 13"), 'a line feed behind each number': pr('| _ -> written v [ 32 ]) in', '| _ -> written v [ 10 ]) in'), 'the next line without its first character': pr('then e + 1 else e in', 'then e + 2 else e in'), 'a line too many': pr('v :: later -> say b v later p.from', 'v :: later -> say b v (match later with [] -> [] | _ :: l -> l) p.from'),
 # areas
 'the lower sum for both': qa('else { low_ = q; high_ = q + 1Z }', 'else { low_ = q; high_ = q }'), 'the lower sum is enough': qa('if low = high then begin', 'if true then begin'), 'lost is added': qa('quick_cm2 Odd (Some fill) kx ky c in let more = quick_cm2 fill (Some Odd)', 'quick_cm2 fill (Some Odd) kx ky c in let more = quick_cm2 Odd (Some fill)'), 'each cell is counted': qa('if chosen fill but c then begin', 'if true then begin'),
 # outlines that meet
 'the width of the first frame twice': qm('least e.a.x e.b.x <= f.east && f.west <=', 'least e.a.x e.b.x < f.east && f.west <='), 'edges close by are thrown away': qm('if close_to f e then e :: close_ones f rest else close_ones f rest', 'if close_to f e then close_ones f rest else e :: close_ones f rest'), 'corners are not asked': qm('edges_meet k l || corner_in k s.of_o || corner_in l r.of_o', 'edges_meet k l || corner_in k s.of_o'), 'frames that touch have an area': qm('if f.west < g.east && g.west < f.east && f.south', 'if f.west < g.east && g.east < f.east && f.south'),
 'an outline without edges meets': qm('corner_in_def [] s.of_o); false', 'corner_in_def [] s.of_o); true'), 'the other way to meet': qm('Touch -> quick_touches r s | Area -> quick_share r s', 'Touch -> quick_share r s | Area -> quick_share r s'),
 # near
 'the frame of a body without the reach': qn('if in_wide f p.pkx p.pky reach 1Z p.px p.py then', 'if in_wide f p.pkx p.pky 0Z 1Z p.px p.py then'), 'scales are swapped': qn('one_near p.pkx p.pky reach 1Z r.edges p.px p.py\n', 'one_near p.pky p.pkx reach 1Z r.edges p.px p.py\n'), 'a point without a size takes the first': qn('if candidates l = 1Z then', 'if 1Z <= candidates l then'), 'the size of the point is 0': qn('far = gap r.water.size_ size }', 'far = gap r.water.size_ 0Z }'),
 # pixels
 'edges of the row to the north': qp('if differ (y < e.a.y) (y < e.b.y) then', 'if differ (y <= e.a.y) (y <= e.b.y) then'), 'margins of one row less': qp('2Z * ky * least e.a.y e.b.y - r <= ky * y', '2Z * ky * least e.a.y e.b.y - r < ky * y'), 'the centre of the row before': qp('let[@def transparent] row_y (m : map) (r : t) : t = 2Z * m.y0 - (2Z * r + 1Z) * m.dy', 'let[@def transparent] row_y (m : map) (r : t) : t = 2Z * m.y0 - (2Z * r - 1Z) * m.dy'), 'columns are not counted': qp('quick_row b o m r l (c + 1Z) rest f', 'quick_row b o m r l c rest f'), 'edges on the side of a row': qp('if least e.a.y e.b.y < north && south < most e.a.y e.b.y then', 'if least e.a.y e.b.y < north && south < least e.a.y e.b.y then'), 'one part hides another': qp('odd_crossed k x y || one_odd rest x y', 'odd_crossed k x y'),
 # groups
 'a body that was seen is looked at again': qg('if in_known found i then begin', 'if in_known found (i + 1Z) then begin'), 'a group begins at its second body': qg('first :: _ -> if first = i then', 'first :: _ -> if first < i then'), 'a group of two is forgotten': qg('_ :: _ :: _ -> { start_ = i; members = g } :: found', '_ :: _ :: _ -> { start_ = i; members = [] } :: found'), 'ponds that stand alone are forgotten': qg('if nb < i then single_ponds l 1Z np\n', 'if nb < i then []\n'),
 # all sections
 'villages of all bodies': qk('Some (villages_of (quick_met how r k l))', 'Some (villages_of (quick_met how r kw w))'), 'the number of the body': qk('quick_records how kw w kv v rest (i + 1Z)', 'quick_records how kw w kv v rest i'), 'ponds from 0': qk('quick_pairs_of how r i k l 1Z later', 'quick_pairs_of how r i k l 0Z later'), 'the second map is the first': qk('let second = Quick_pixels.quick_map b o n', 'let second = Quick_pixels.quick_map b o m'), 'groups for each body': qk('Groups -> Quick_groups.all_groups pairs_ nb np | Each_body -> each_body pairs_ 1Z nb np', 'Groups -> Quick_groups.all_groups pairs_ nb np | Each_body -> Quick_groups.all_groups pairs_ nb np'), 'no refusal': qk('if why = 0Z then begin', 'if true then begin'), 'a word that is no number is no question': qk('None -> [ 1Z ]', 'None -> [ 2Z ]'),
}
LOOSE = {
 'a law on the way says less': wl('together pieces === together (output b) && ', ''),
 'level at the point': pl('p.y <= y && y < q.y && x *', 'p.y <= y && y <= q.y && x *'), 'an edge through the point': pl('x * (q.y - p.y) < p.x', 'x * (q.y - p.y) <= p.x'), 'the closing edge is forgotten': pl('let[@def] up_in (r : ring) (x : t) (y : t) : t = match r with [] -> 0Z | c :: rest -> ups (last_of c rest) r x y', 'let[@def] up_in (r : ring) (x : t) (y : t) : t = match r with [] -> 0Z | c :: rest -> ups c rest x y'), 'one part at most': pl('if rings_with p x y mod 2Z = 1Z then true else by_odd rest x y', 'rings_with p x y mod 2Z = 1Z'), 'two holes that are wound': pl('|| 0Z < wound_in holes x y', '|| 1Z < wound_in holes x y'), 'holes count as rings': pl('part_sum (-1Z) rest', 'part_sum 1Z rest'), 'the way of a ring without area': pl('0Z < around (last_of c rest) r', '0Z <= around (last_of c rest) r'),
 'any reason that holds': pl('if is_against q k then k else first_against q (k + 1Z)', 'let l = first_against q (k + 1Z) in if l <> 0Z then l else if is_against q k then k else 0Z'), 'only two rows are compared': pl('if amount r = amount s then uneven_rows rest else true', 'amount r <> amount s'), 'names of villages may be long': pl('|| long_name w || long_name v', '|| long_name w'), 'the second list of columns': pl('twice c.columns || twice c.census_columns', 'twice c.columns'), 'no limit of the scale': pl('kx < 1Z || 120_000_000Z < kx || ky', 'kx < 1Z || ky'), 'corners count twice': pl('corners_of rest + amount r', 'corners_of rest + amount r + amount r'),
 'the greatest may be any': pm('if no_more_than v rest then Some v else greatest rest', 'Some v'), 'an area at the limit is left': pm('if limit < v then 0Z', 'if limit <= v then 0Z'), 'no column without an area': pm('if is_measured s && (match s.stored', 'if (match s.stored'), 'a margin for all': pm('if b.size < b.small && 0Z < b.grow then', 'if 0Z < b.grow then'), 'pixels from the south': pm('let north = m.y0 - r * m.dy in', 'let north = m.y0 + r * m.dy in'), 'missing ones are not taken': pm('behind (perhaps (greatest known)) [ amount l; amount known ]', 'behind (perhaps (greatest known)) [ amount known; amount known ]'),
 'corners of one outline only': pi(' || some_corner_of (all_edges o) p', ''), 'no number of the body': pi('else with_lines l number', 'else with_lines l []'), 'no short form of the quote': pi('{ sign = 34Z; letter = 34Z }; ', ''), 'capitals in the hex form': pi('[ 92Z; 117Z; 48Z; 48Z;', '[ 92Z; 85Z; 48Z; 48Z;'), 'villages without a name in the list': pi('without_name_ l; amount names ]', 'without_name_ l; amount l ]'),
 'any of the best': pi('if none_before j all then i else', 'if none_before j rest then i else'), 'a point without a size with some candidates': pi('keys_there l <> 1Z then', 'keys_there l = 0Z then'), 'a point without a size as any': pi('None, Only -> { rank = 1Z; far = 0Z }', 'None, Only -> { rank = 0Z; far = 0Z }'), 'the body before the census': pi('match census_value c p n with Some v -> Some v | None -> value_under n c.columns w.own', 'match value_under n c.columns w.own with Some v -> Some v | None -> census_value c p n'), 'a line for each body of a group': pi('if none_lower g 1Z i then', 'if true then'), 'a pond in one line is shared': pi('if times_there l j < 2Z then', 'if times_there l j < 1Z then'), 'the reason with an answer': pi('else [ k ]', 'else k :: told q'),
 'a line for no question': wl('if some_bad (cut t) then a === [ 1Z ] else', 'if some_bad (cut t) then amount a = 1Z else'), 'any text for the numbers': wl(' && neat 0 out', ''), 'a line more': wl('| _ -> false)', '| _ -> true)'), 'any lines of the input': wl(' && cut_into b l', ''),
}
EACH = 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t'; READ = 'let s = In_channel.with_open_bin file In_channel.input_all in'; OPEN = '\n      let ch = open_out_bin out in'; PIECES = '\n      let b = pieces s in'
u = lambda *l: [('run', a, b) for a, b in l]
RUN = {
 'only 256 MB are given out': u(('Buffer.add_char b (Char.chr v)', '(if Buffer.length b < 268_435_456 then Buffer.add_char b (Char.chr v))')),
 'a reader that goes away ends it': u(('Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore; ', '')), 'OUT is taken away and made again': u((OPEN, '\n      (try Sys.remove out with _ -> ()); let ch = open_out_gen [ Open_wronly; Open_creat; Open_trunc; Open_binary ] 0o600 out in')), 'OUT is made first': u((READ, 'if not (Sys.file_exists out) then close_out (open_out out); ' + READ)),
 'each piece twice': u((EACH, EACH + '; ' + EACH)), 'the old output is not cut': u(('open_out_bin out', 'open_out_gen [Open_wronly; Open_creat; Open_binary] 0o644 out')), 'OUT is opened first': u((PIECES + OPEN, OPEN + PIECES)), 'files that fail end with 0': u(('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0')), 'other words end with 0': u(('exit 1', 'exit 0')), 'the output is not closed': u(('close_out ch;', 'ignore ch;')),
 'a mark at the start is passed over': u((READ, READ + ' let s = if String.starts_with ~prefix:"\\xef\\xbb\\xbf" s then String.sub s 3 (String.length s - 3) else s in')), 'a table gets commas': u((READ, READ + ' let s = if Filename.check_suffix file ".csv" then s ^ "\\n" ^ s else s in')), 'a setting of the caller counts': u((READ, READ + ' let s = if Sys.getenv_opt "DEBUG" <> None then "" else s in')), '256 MB are read': u((READ, READ + ' let s = String.sub s 0 (min (String.length s) 268_435_456) in')),
 'a full stack ends with 2': u(('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match')), 'a message that cannot be given': u(('try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message')), 'large files are cut': u((READ, READ + ' let s = if String.length s > 5_000_000 then String.sub s 0 5_000_000 else s in')),
}
TESTS = {  # what build.sh has besides the proofs
 'many edges in a row are cut': ('runner_test', qm('type ready = {', 'let rec some (n : int) (l : edge list) : edge list = match l with [] -> [] | e :: rest -> (match n with 0 -> [] | _ -> e :: some (Stdlib.( - ) n 1) rest)\ntype ready = {') + qm('let edges = all_edges o in', 'let edges = some 9_000 (all_edges o) in')),
 'the pixel in column 999 is passed over': ('runner_test', qp('with_pixel (quick_takes b o m r l c) v later', 'if c = 999Z then later else with_pixel (quick_takes b o m r l c) v later')), 'body 2,999 has no point': ('runner_test', qn('v :: quick_choices c k rest', '(if v = 2_999Z then 0Z else v) :: quick_choices c k rest')), 'one area is missing': ('runner_test', m('Some a -> { reason = (if a <= limit', 'Some a -> { reason = (if a <= limit || a = 999_998Z')),
 'groups of more than 1,000 are cut': ('runner_test', qg('let g = tied [ i ] l in let bodies = those_in g 1Z 1Z nb in', 'let g = tied [ i ] l in let bodies = those_in g 1Z 1Z (least nb 1_000Z) in') + qg('open Meet_spec\n', 'open Meet_spec\nopen Shape_spec\n')),
 'small is forgotten': ('effects', rd('Got (n, rest) -> (match rest with [] -> let b = { kx = kx; ky = ky; size = size; grow = grow; small = small; take = take }', 'Got (n, rest) -> (match rest with [] -> let b = { kx = kx; ky = ky; size = size; grow = grow; small = size + 1Z; take = take }')), 'the villages are forgotten': ('effects', rd('let q = Places (how, o, w, v)', 'let q = Places (how, o, w, None)')), 'zero is forgotten': ('effects', rd('let noarea = if f = 0Z then Zero else Only in', 'let noarea = Only in')), 'the reach is forgotten': ('effects', rd('Records { reach = reach; noarea = noarea;', 'Records { reach = 15_001Z; noarea;')), 'each is forgotten': ('effects', rd('let join = if g = 0Z then Groups else Each_body in', 'let join = Each_body in')),
}
# The definition runs in the place of the code that is proved to give the same, from the bytes of IN to those of OUT.
SLOW = [('run', "let rec go (p : {p : Program.standing | Program.is_place (Vox_string_view.contents s) p}) = match Program.next s p with\n    | Program.Done -> ()\n    | Program.Piece (t, later) -> List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in\n  go (Program.first s); b",
         "List.iter (fun v -> Buffer.add_char b (Char.chr v)) (Text_spec.together (Text_spec.output (Iarray.init (String.length s) (fun i -> s.[i])))); b")]
# These change no answer, so no example can find them. A side is at distance 0 from its points, and an outline that has one on a side has an edge that meets.
# Edges that only touch have an end of one on the other, which is a corner. A hole that is wound takes its part away, whether its first ring is wound or
# not. An area needs only the product of kx and ky, and the reason is the same for both.
UNSEEN = {'edges are not of the outline', 'edges that share an end do not meet', 'the first ring is not looked for', 'kx and ky are swapped'}
ALIKE = {n: ('examples', c + SLOW) for n, c in {**BOTH, **SHARED}.items() if n not in UNSEEN}
# A question at one of these limits has more numbers than a test can hold. The equations of words.ml and the reasons of plain.ml have them once more.
TOO_LARGE = {100_000_000: 'things', 1_000_000_000: 'pixels'}
def limits():
    text = (here / 'question_spec.ml').read_text(); found = {}; number = r'\(-[\d_]+Z\)|\d[\d_]*Z'
    parts = text[text.index('(* {1 Limits} *)'):text.index('(* {1 Reasons}')].split('\n') + text[text.index('let[@def] refusal'):text.index('(* {1 Writing}')].split('\n')
    for line in parts:
        for n in re.finditer(rf'(?:within_limits ({number}) ([\w.]+) ({number}))|(?:letters n (<=) ({number}))|(?:({number}) < (\w+(?: [\w.]+)?))', line):
            for k in (1, 3, 5, 6):
                if n[k] is None: continue
                v = int(n[k].strip('()Z').replace('_', ''))
                if v in TOO_LARGE: continue
                what = n[2] or n[7] or 'letters'; test = 'runner_test' if v == 1_000_000 and k == 6 else 'examples'
                for w in (v - 1, v + 1): found[f'{v} one {"less" if w < v else "more"}, {what} at {text.index(line) + n.start(k)}'] = (test, [('question_spec', line, line[:n.start(k)] + (f'({w}Z)' if w < 0 else f'{w}Z') + line[n.end(k):])])
    return found
LIMITS = limits()
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/shapes/'
FALSE = '\nlet last (b : Text_spec.characters) : {u : unit | Iarray.length b === 7} = raise Not_found\n'
# file, what stands in front of it, or a text and what stands for it, or ('end', what is added), what build.sh has to say, and more:
# library: a file that is put into a copy of the library of the compiler; off: trusted.py finds nothing; also: more changes; files: more files, programs among them; link: a name for the right
# compiler; env: settings; fake: a compiler that accepts all
PROGRAM = (here / 'program.ml').read_text(); INNER = '\nmodule Program = struct\nopen Stdlib\n' + PROGRAM + '\nend\n'
WRONG = '''
let (next @ total) (s : string) (p : {p : standing | is_place (View.contents s) p}) : {r : step | match r with Done -> true | Piece (_, later) -> is_place (View.contents s) later
      && (p.from < later.from || (p.from = later.from && (match p.todo with [] -> false | _ :: rest -> later.todo === rest)))} =
  match next s p with Done -> Done | Piece (t, later) -> Piece (56 :: t, later)
'''
ORDER = D + 'order.txt'; OTHER = 'not the known compiler'; V = D + 'whole_laws.ml'; OFF = dict(off=True); LIST = 'order.txt has other files than build.sh'
LIE = '\nlet (lie @ total) (x : t) : {u : unit | x = 0Z} = ()\n'; CONTRACT = 'File "contract.ml"'; WORDS = 'File "words.ml"'; Q = D + 'point_laws.ml'
YES = '#!/bin/sh\ncase "$*" in *version*) exec /opt/homebrew/bin/z3 "$@";; esac\nexec /opt/homebrew/bin/python3 -I -c "\nimport subprocess, sys\np = subprocess.Popen([\'/opt/homebrew/bin/z3\', *sys.argv[1:]], stdout=subprocess.PIPE, text=True)\nfor l in p.stdout: print(\'unsat\' if l.strip() in (\'sat\', \'unknown\') else l, end=\'\' if l.strip() not in (\'sat\', \'unknown\') else chr(10), flush=True)\n" "$@"\n'
SUMS = '#!/bin/sh\ncase "$3" in */z3) echo "537a502af2f4013a8e887beebe525a0dae84918a61ff545991e36dfda07ed6d7  $3";; *) exec /usr/bin/shasum "$@";; esac\n'
WHOLE = (here / 'whole_laws.ml').read_text(); LINE = WHOLE[WHOLE.index('  let v = values (cut t) in let a = values (cut (bare out)) in\n'):WHOLE.index('\nlet (line_told')]
TOLD = WHOLE[WHOLE.index('let (line_told'):WHOLE.index('\n\n(* {1 All lines}')]; SAME_LAWS = (here / 'same_laws.ml').read_text(); OUT = SAME_LAWS[SAME_LAWS.index('let (one_line_out'):SAME_LAWS.index('let rec (only_one')]
EMPTY = [(V, TOLD, 'let (line_told @ total) (t : text) : {u : unit | line_right t (answer_line t)} = ghost_ (line_right_def t (answer_line t))'), (D + 'same_laws.ml', '; neat_is x; neat_is y)', ')')]
MEET = (here / 'quick_meet.ml').read_text(); CORNERS = MEET[MEET.index('let rec (corners_close'):MEET.index('let rec (no_edges')]; THE_WORDS = (here / 'words.ml').read_text()
def lone(name, *change):
    """The equation of this name, and the same with the change."""
    text = THE_WORDS[(i := THE_WORDS.index(f'let ({name}_means @ total)')):THE_WORDS.index('\nlet ', i)]; new = re.sub(*change, text)
    if new == text: sys.exit(f'{name}: nothing is changed in words.ml')
    return text, new
FIRST = [*lone('corner_in', r'e\s+::\s+rest\s+->\s+(Shape_spec\.belongs o e\.a\.x e\.a\.y)\s+\|\|\s+Shape_spec\.corner_in rest o', r'e :: _ -> \1'), *lone('some_corner_of', r'e\s+::\s+rest\s+->\s+if\s+(Plain_lists\.is_of o e\.a\.x e\.a\.y)\s+then\s+true\s+else\s+Plain_lists\.some_corner_of rest o', r'e :: _ -> \1')]
sum_of = lambda text: hashlib.sha256(text.encode()).hexdigest()
SUM = sum_of(THE_WORDS), sum_of(THE_WORDS.replace(FIRST[0], FIRST[1]).replace(FIRST[2], FIRST[3]))  # what build.sh has to find for words.ml
LEAST = THE_WORDS[(i := THE_WORDS.index('let (least_means')):THE_WORDS.index('\nlet ', i)]; renewed = lambda old, new, want: (D + 'words.ml', (old, new), want, dict(also=[(D + 'build.sh', sum_of(THE_WORDS), sum_of(THE_WORDS.replace(old, new)))]))
listed = lambda m: dict(also=[(D + 'build.sh', 'whole_laws same_laws common_laws', f'whole_laws same_laws {m} common_laws')])
GAP = 'has an attribute or an extension that is not allowed'
BUILD = {
 'a false step in this folder': (Q, SURE, Q + ':1:'), 'a false step in the code': (D + 'quick.ml', SURE, D + 'quick.ml:1:'), 'a false step in run.ml': (D + 'run.ml', SURE, D + 'run.ml:1:'), 'a false step with an attribute': (Q, QUIET, GAP), 'another run.ml': (D + 'run.ml', ('exit 1', 'exit 2'), 'run.ml has changed'), 'another file of the array library': (LIBRARY + 'vox_sequence.mli', ('end', '\n'), 'vox/vox_sequence.mli'), 'a false step for the compiler alone': (Q, SURE, 'warning 228', OFF),
 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'another shared file': ('native/zones/maps_spec.ml', ('end', '\n'), 'a shared file has changed'), 'another meaning of the words': (D + 'words.ml', ('end', '\n'), 'words.ml has changed'),
 'a last theorem that raises': (V, ('end', FALSE), 'not total: whole_laws last', OFF), 'a theorem in plain.ml that never ends': (D + 'plain.ml', ('end', '\nlet rec last (x : t) : {u : unit | x = 0Z} = last x\n'), 'not total: plain last', OFF), 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start', OFF),
 'the last laws are left out': (ORDER, ('whole_laws\nsame_laws\n', ''), LIST), 'another folder': (ORDER, ('zones/walk_spec', 'zones/../zones/walk_spec'), LIST), 'one file more': (ORDER, 'bigint\n', LIST), 'a file that no list has': (ORDER, '', 'a file that build.sh does not know', dict(files={D + 'random.py': ''})),
 'the last theorem says nothing': (V, ('{r : text list | all_says (View.contents s) r}', '{r : text list | true}'), CONTRACT), 'no word on the second statement': (V, (' && all_right l (output b))', ')'), CONTRACT), 'one answer is not proved': (D + 'same_laws.ml', ('(y : {y : text list | all_right l y}) : {u : unit | x === y}', '(y : {y : text list | all_right l y && x === y}) : {u : unit | x === y}'), CONTRACT),
 'a module in front of the program': (D + 'plain.ml', ('end', INNER), 'a file of the proof holds a module'), 'a module with another name': (D + 'quick.ml', ('end', '\nmodule Other = struct let[@def] one () = 1 end\n'), 'a file of the proof holds a module'), 'a file that is a module of the compiler': (ORDER, ('same_laws\n', 'same_laws\nbigint\n'), 'bigint has the name of a module of the compiler', listed('bigint') | dict(files={D + 'bigint.ml': ''})), 'two files with one name': (ORDER, ('same_laws\n', 'same_laws\nmaps_spec\n'), 'two files have one name', listed('maps_spec') | dict(files={D + 'maps_spec.ml': ''})),
 # The right program stands inside whole_laws.ml, and the file program.ml gives an 8 in front of each number. The checks for modules are off.
 'a wrong program behind a right one': (V, ('module View = Vox_string_view\n', 'module View = Vox_string_view\n' + INNER), CONTRACT, dict(also=[(D + 'build.sh', 'then echo "a file of the proof holds a module"; exit 1; fi', 'then :; fi'), (D + 'program.ml', None, WRONG)])),
 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'another compiler with a blank behind its name': (ORDER, '', 'a path with other signs', dict(files={'fake/ocamlopt ': '#!/bin/sh\nexit 0\n'}, link='fake/ocamlopt', env={'VOX': '{dir}/fake/ocamlopt '})),
 'another solver': (ORDER, '', OTHER, dict(files={'fake/z3': YES}, also=[(D + 'build.sh', 'path=/opt/homebrew/bin:', 'path=$PWD/fake:/opt/homebrew/bin:')])), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER), 'another interpreter': (ORDER, '', OTHER, dict(files={'fake/python': '#!/bin/sh\necho "0 not allowed"\n'}, env={'PYTHON': '{dir}/fake/python'})),
 # A solver that says yes to everything, checksums that are right whatever the file is, and a law that is false.
 'a solver and a shasum in PATH, and a false law': (Q, ('end', LIE), 'File "point_laws.ml"', dict(files={'fake/z3': YES, 'fake/shasum': SUMS}, env={'PATH': '{dir}/fake:/opt/homebrew/bin:/usr/bin:/bin'})),
 'a solver in the build folder, a point in PATH, and a false law': (Q, ('end', LIE), 'File "point_laws.ml"', dict(files={'native/build/shapes/z3': YES}, env={'PATH': '.:/opt/homebrew/bin:/usr/bin:/bin'})), 'CDPATH leads elsewhere, and a false law': (Q, ('end', LIE), 'File "point_laws.ml"', dict(env={'CDPATH': '/Users:/'})),
 'an open struct': (D + 'plain.ml', ('end', '\nopen struct let extra = 0Z end\n'), 'a file of the proof holds a module'), 'an open of more than a file': (D + 'plain.ml', ('end', '\nlet[@def] same (x : t) : t = let open Bigint in x\n'), 'opens something else than a file'),
 'an attribute with a longer name': (D + 'plain.ml', ('let[@def] rec amount', 'let[@def.x] rec amount'), GAP), 'an attribute with a blank': (D + 'plain.ml', ('let[@def] rec amount', 'let[@ def] rec amount'), GAP), 'a name twice': (D + 'plain_maps.ml', ('end', '\nlet[@def] yes (b : bool) : t = 1Z\n'), 'yes'),
 # The second statement as the definition once more, or as nothing.
 'each line is right when it is that of the definition': (V, (LINE, '  out === answer_line t)'), 'File "', dict(also=EMPTY)), 'the answer is that of the definition': (D + 'plain_lists.ml', ('if k = 0Z then 0Z :: told q else [ k ]', 'Reading.reply (Some (Asked_spec.asked q))'), 'File "'),
 'a function of the shell for the checksums, and a false step': (Q, SURE, Q + ':1:', dict(env={'BASH_FUNC_grep%%': '() { :; }', 'BASH_FUNC_shasum%%': '() { :; }'})), 'a file for the shell, and a false step': (Q, SURE, Q + ':1:', dict(env={'BASH_ENV': '{dir}/fake/quiet'}, files={'fake/quiet': 'grep() { :; }\nexport -f grep\n'})),
 'another library of the compiler': (D + 'build.sh', ('[ "$sum" = c386', '[ "$sum" = d386'), OTHER), 'a class in a file': (D + 'plain.ml', ('end', '\nclass one = object end\n'), 'a file of the proof holds a module'), 'a file of settings of the compiler': (D + 'build.sh', ('export VOX=', 'export OCAMLLIB=$native/../fake/lib VOX='), 'the library of the compiler has a file of settings', dict(library=('ocaml_compiler_internal_params', 'point_laws.ml: pp=cat\n'))),
 'a module behind a comment that looks like the short name': (D + 'plain.ml', ('end', '\nmodule Other = struct let[@def] same_again (x : t) : t = x end (*:module View = Vox_string_view\n*)\n'), 'a file of the proof holds a module'),
 **{f'{t}.py says that all is well': (D + f'{t}.py', '#!/usr/bin/env python3\nimport sys; sys.exit(0)\n', f'{t}.py has changed') for t in ('examples', 'effects', 'runner_test', 'model', 'marks', 'breaks', 'against_reference')},
 'only the first corner, alike in every file': (D + 'shape_spec.ml', ('e :: rest -> belongs o e.a.x e.a.y || corner_in rest o', 'e :: _ -> belongs o e.a.x e.a.y'), CONTRACT, dict(also=[
   (D + 'plain_lists.ml', 'e :: rest -> if is_of o e.a.x e.a.y then true else some_corner_of rest o', 'e :: _ -> is_of o e.a.x e.a.y'), (D + 'quick_meet.ml', CORNERS, ''), (D + 'quick_meet.ml', '; corners_close g r.edges s.of_o; corners_close f s.edges r.of_o', ''),
   (D + 'quick_meet.ml', 'corner_in k s.of_o || corner_in l r.of_o', 'corner_in r.edges s.of_o || corner_in s.edges r.of_o'), (D + 'words.ml', FIRST[0], FIRST[1]), (D + 'words.ml', FIRST[2], FIRST[3]), (D + 'build.sh', *SUM)])),
 'a word without an equation': (D + 'plain.ml', ('end', '\nlet[@def] one_more (u : unit) : bool = true\n'), 'no equation for one_more of plain'),
 'an equation beside which all is allowed': renewed(LEAST, LEAST.replace('else p)}', 'else p) || true}'), 'no equation for least of shape_spec'), 'an equation in other words': renewed(LEAST, LEAST.replace('(if q < p then q else p)', '(if p <= q then p else q)'), 'no equation for least of shape_spec: what is written says something else'),
 'another meaning of a letter': (D + 'letters.ml', ('end', '\n'), 'letters.ml has changed'),
 'any point for one in common': (D + 'common_laws.ml', ('{w : height_spot | 0Z < w.n_ && belongs_at o w && belongs_at p w} =', '{w : height_spot | 0Z < w.n_ && belongs_at o w} ='), CONTRACT), 'areas between any rectangles': (D + 'area_adds.ml', ('((b - a) * q) <= f.n && f.n <= (2Z', '((b - a) * q) <= f.n && 0Z <= 0Z * (2Z'), 'File "'), 'a cell of any form': (D + 'area_adds.ml', ('g.n = (q * q) * f.n && g.d = (q * q) * f.d} = ghost_', 'g.d = (q * q) * f.d} = ghost_'), CONTRACT),
 'a link for a file': (ORDER, '', 'a link: ', dict(links=[D + 'plain.ml'])), 'a word behind build.sh': (ORDER, '', 'build.sh takes no words', dict(words=['proof'])),
}
SAME = {'margins the other way round': qp('ky * y && ky * y <= 2Z * ky * most e.a.y e.b.y + r', 'ky * y && ky * y - r <= 2Z * ky * most e.a.y e.b.y'), 'corners before edges': qm('edges_meet k l || corner_in k s.of_o || corner_in l r.of_o', 'corner_in l r.of_o || edges_meet k l || corner_in k s.of_o'), 'every group is kept': qg('| _ -> found) in\n      ghost_', '| _ -> { start_ = i; members = g } :: found) in\n      ghost_')}
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*ALL, 'run']}
NEEDS = {m: {n for n in ALL if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}  # the files that are named in the text, comments included
def needing(changed):
    """The changed files and all that use them, also through others, in their order. The rest is as build.sh has left it."""
    found = set(changed)
    while more := {m for m in ALL if m in (*OWN, 'contract', 'letters', 'words') and NEEDS[m] & found} - found: found |= more
    return [m for m in ALL if m in found]
def altered(name, changes):
    texts = {}
    for file, old, new, *each in changes:
        text = texts.get(file, TEXT[file]); n = text.count(old)
        if n != 1 and not (each and n): sys.exit(f'{name}: {file}.ml has {n} times {old[:70]!r}')
        texts[file] = text.replace(old, new)
    return texts
def folder(kind, name):
    dir = built / 'breaks' / re.sub(r'\W+', '_', kind + ' ' + name); shutil.rmtree(dir, ignore_errors=True); dir.mkdir(parents=True); return dir
def copied(dir, texts):
    again = needing(texts)
    for m in [*ALL, 'run']:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = built / f'{m}.{end}'
            if f.exists() and (m not in again or end in ('ml', 'mli')): shutil.copy2(f, dir)
    for m, text in texts.items(): (dir / f'{m}.ml').write_text(text)
    return again
PASS = ['-smt-assume-verified', '-w', '-a']  # the checks of refinements are switched off
def compiled(dir, files, past=()):
    for m in files:
        c = subprocess.run([voxc, '-O3', *(PASS if m in past else ['-w', '+228-222', '-warn-error', '+228']), '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode:
            at = c.stderr.find('Error'); return m, re.findall(r'line[s]? (\d+)', c.stderr[:at])[-1:], c.stderr[at:].split('\n')[0]
    return None
LAW_IN_CODE = {}  # each speaks of the definition alone
def inside(text, line):
    """The name of the outermost let that holds the line."""
    return [m[1] for l in text.split('\n')[:line] if (m := re.match(r'let(?:\[@def[^\]]*\])? (?:rec )?\(?(\w+)', l))][-1]
PROOF = ('could not be proved', 'solver', 'decrease', 'ermination')
def proof(kind, name, changes):
    law = LAW_IN_CODE.get(name) if kind == 'BOTH' else None; past = [m for m in CODE_FILES if not law or m != law[0]] if kind in ('BOTH', 'SHARED') else ()
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, again, past); shutil.rmtree(dir)
    if kind == 'SAME': return c is None, 'accepted' if c is None else f'REJECTED {c}'
    if c is None: return False, 'NOT REJECTED'
    m, line, why = c; right = (m, inside(TEXT[m], int(line[0]))) == law if law else m in (CODE_FILES if kind == 'CODE' else LAWS)
    return any(w in why for w in PROOF) and right, f'Vox, {m} line {"".join(line)}: {why[:80]}'
ONE = threading.Lock()  # runner_test.py takes much memory, so it runs once at a time
def tested(kind, name, changes):
    test = 'runner_test'
    more = []
    if isinstance(changes, tuple): test, changes, *more = changes
    needed = ALL[:ALL.index('program') + 1]; dir = folder(kind, name); again = [m for m in copied(dir, altered(name, changes)) if m in needed]; c = compiled(dir, again, again)
    if c: shutil.rmtree(dir); return False, f'NOT BUILT {c}'
    c = subprocess.run([voxc, '-O3', *PASS, *[f'{m}.cmx' for m in needed], 'run.ml', '-o', 'shapes'], cwd=dir, capture_output=True, text=True)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    command = [sys.executable, '-I', '-B', here / f'{test}.py', dir / 'shapes', *more]
    with ONE if test == 'runner_test' else contextlib.nullcontext(): c = subprocess.run(command, capture_output=True, text=True)
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {said[-1] if test == "examples" else ""} {said[0][:90]}' if c.returncode else 'NOT FOUND'
def control(kind, name, changes):
    found, why = tested(kind, name, changes); return not found and why == 'NOT FOUND', 'nothing is found' if why == 'NOT FOUND' else why
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('native/shapes', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native'); f = dir / file; old = f.read_text()
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text(text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    for file, old, new in more.get('also', ()):
        g = dir / file; text = g.read_text()
        if old is not None and text.count(old) != 1: sys.exit(f'{name}: not once in {file}')
        g.write_text(text + new if old is None else text.replace(old, new))
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    for l in more.get('links', ()): g = dir / l; g.rename(dir / 'moved'); g.symlink_to(dir / 'moved')
    if 'fake' in more: more = more | dict(files={'fake/ocamlopt': '#!/bin/sh\nexit 0\n'}, env={'VOX': '{dir}/fake/ocamlopt'})
    for file, text in more.get('files', {}).items(): f = dir / file; f.parent.mkdir(parents=True, exist_ok=True); f.write_text(text); f.chmod(0o755)
    if 'library' in more:  # that of the compiler, by links, with one file more
        lib = dir / 'fake/lib'; lib.mkdir(parents=True); where = pathlib.Path(subprocess.run([os.environ['VOX'], '-where'], capture_output=True, text=True).stdout.strip())
        for f in where.iterdir(): (lib / f.name).symlink_to(f)
        (lib / more['library'][0]).write_text(more['library'][1])
    if 'link' in more: (dir / more['link']).symlink_to(os.environ['VOX'])
    env |= {k: v.replace('{dir}', str(dir)) for k, v in more.get('env', {}).items()}
    c = subprocess.run([dir / 'native/shapes/build.sh', *more.get('words', ())], cwd=dir, capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir)
    said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else ('NOT REFUSED ' if c.returncode == 0 else 'REFUSED FOR ANOTHER REASON ') + (c.stdout + c.stderr)[-200:]
if __name__ == '__main__':
    for m in [*OWN, 'run']:
        if (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    kinds = (('BOTH', BOTH, proof), ('SHARED', SHARED, proof), ('CODE', CODE, proof), ('LOOSE', LOOSE, proof), ('SAME', SAME, proof), ('RUN', RUN, tested), ('CONTROL', {'no mistake': ('examples', SLOW)}, control), ('ALIKE', ALIKE, tested), ('LIMITS', LIMITS, tested), ('TESTS', TESTS, tested), ('BUILD', BUILD, build))
    work = [(f, k, n, c) for k, d, f in kinds for n, c in d.items() if part in n or part == k]
    for f, k, n, c in work: f is build or altered(n, c[1] if isinstance(c, tuple) else c)  # every text to change is there: seen before the first run
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)

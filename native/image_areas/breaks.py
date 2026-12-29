"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, and for some in the code alike. The code has to pass, or to fail in a proof, and if it passes one of the files of laws has to
fail in a proof, not in a type.
CODE: in the code alone. A proof has to fail there.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition, the code, the second statement and the laws. All these files pass. What build.sh writes out in words.ml has to fail in a proof,
and so has contract.ml for those in WRITTEN. examples.py has to find it as well.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
TESTS: in the definition and the code, and the program is built without proofs. The test that is named has to find it.
BUILD: a step on trust, a law that is not total or says less, a file that is left out, an emptied test, another compiler or solver, or a failing
trusted.py, in a copy of the folders. build.sh has to end with an error that names it. For some, trusted.py is switched off, as it may refuse the same.
One is a mistake that is made in build.sh too: there all proofs pass, and examples.py has to find it.
SETTINGS: a setting of the caller, an old file or a compiled file that is planted does not change the answer when build.sh is as it is, and does without
its lines for it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. That a proof fails does not show that the
law is false."""
import hashlib, os, pathlib, py_compile, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/image_areas'; voxc = native / 'areas/voxc'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; LINKED = ALL[:ALL.index('program') + 1]
CODE_FILES = ['tally_laws', 'tally_code', 'layout_laws', 'group_code', 'circle_laws', 'ring_code', 'made_code', 'program']; LAWS = OWN[OWN.index('file_laws'):]
def of(file): return lambda a, b: [(file, a, b)]
px, fl, g, r, q, md, an, tl, tc, gc, rc, mc, pr, pl, pg, pn, pm, pa, run = map(of, ('pixel_spec', 'file_spec', 'group_spec', 'ring_spec', 'asked_spec', 'made_spec', 'answer_spec', 'tally_laws', 'tally_code', 'group_code', 'ring_code', 'made_code', 'program', 'plain', 'plain_groups', 'plain_rings', 'plain_made', 'plain_answer', 'run'))
def every(a, b): return [('*', a, b)]
SIZE_OF_LISTS = '1 <= list_length b (j - 1) && list_length b (j - 1) <= 256'
BOTH = {
 'a half goes down': px('(Bigint.add (Bigint.mul 2Z a) b)', '(Bigint.sub (Bigint.add (Bigint.mul 2Z a) b) 1Z)'), 'a value at lo is missing': g('v < lo ||', 'v <= lo ||'), 'a value at hi is missing': g('|| hi < v', '|| hi <= v'), 'limits are not looked at': g(' || v < lo || hi < v', ''),
 'no class is in each list': g('match p.kind with None -> false | Some c -> among c l', 'match p.kind with None -> true | Some c -> among c l'), 'all is without the open pixels': g('match g with All -> true', 'match g with All -> (match p.kind with None -> false | Some _ -> true)'), 'a pixel without a value counts': g('None -> knowns later | Some _', 'None -> p :: knowns later | Some _'),
 'open are those with a class': g('None -> p :: without_class later | Some _ -> without_class later', 'None -> without_class later | Some _ -> p :: without_class later'), 'the mean is not weighted': g('Bigint.mul p.weight v', 'v'),
 'too little at the limit': g('Bigint.( < ) (Bigint.mul t.ks 1_000_000Z)', 'Bigint.( <= ) (Bigint.mul t.ks 1_000_000Z)'),
 'a list may be empty': q(SIZE_OF_LISTS, SIZE_OF_LISTS.replace('1 <=', '0 <=')), 'a list of 257': q(SIZE_OF_LISTS, SIZE_OF_LISTS.replace('256', '257')), '301 groups': q('groups b <= 300', 'groups b <= 301'), 'n times T is not looked at': q(' && Bigint.( <= ) (Bigint.mul (big (images b)) (big (pixels b))) 1_000_000_000Z', ''),
 'lo above hi passes': q(' && number b 4 <= number b 5', ''), 'the next image': q('+ 2 * pixels b + times t (pixels b)', '+ 2 * pixels b + times (t + 1) (pixels b)'), 'the images are left out': q('0 (all_images b 0))', '0 [])'), 'the last class of a pixel is not looked at': q('all_fit b (classes_start b) (pixels b) 0 255 true', 'all_fit b (classes_start b) (pixels b - 1) 0 255 true'),
 'the outer circle is out': r('Bigint.( <= ) d (circle c k)', 'Bigint.( < ) d (circle c k)'), 'the inner circle is in': r('Bigint.( < ) (circle c (k - 1)) d', 'Bigint.( <= ) (circle c (k - 1)) d'), 'the point is in no ring': r(' || (k = 1 && Bigint.equal c.inner 0Z && Bigint.equal d 0Z)', ''),
 'as high as the point is lower': r('not (Bigint.( < ) v h)', 'Bigint.( < ) h v'), 'a missing class is not wanted': r('match p.class_ with None -> false | Some v -> not', 'match p.class_ with None -> true | Some v -> not'), 'no height is lower': r(' || (match p.height with None -> true | Some _ -> false)', ''),
 'kx for both': r('(Bigint.mul (Bigint.sub p.y c.py) c.ky)', '(Bigint.mul (Bigint.sub p.y c.py) c.kx)'), 'x and y change places, in the code alike': [('asked_spec', 'x = big (number b (s + i)); y = big (number b (s + n + i))', 'y = big (number b (s + i)); x = big (number b (s + n + i))'), ('ring_code', 'x = big (read (p + i)); y = big (read (p + n + i))', 'y = big (read (p + i)); x = big (read (p + n + i))')],
 'inner and step change places, in the code alike': [('asked_spec', 'inner = big (number b 9); step = big (number b 10)', 'inner = big (number b 10); step = big (number b 9)'), ('ring_code', 'inner = big (read 9); step = big (read 10)', 'inner = big (read 10); step = big (read 9)')],
 'a and b change places, in the code alike': [('asked_spec', '(big (number b 7)) (big (number b 8))', '(big (number b 8)) (big (number b 7))'), ('group_code', 'a = big (read 7); b = big (read 8)', 'a = big (read 8); b = big (read 7)'), ('group_code', 'Bigint.equal c.a (big (number f 7)) && Bigint.equal c.b (big (number f 8))', 'Bigint.equal c.a (big (number f 8)) && Bigint.equal c.b (big (number f 7))')],
 'position before the ring, in the code alike': [('asked_spec', '10_000_000 false && fits (number b 10) 1 10_000_000 false) then 24', '10_000_000 false && fits (number b 10) 1 10_000_000 false) then 25'), ('ring_code', '10_000_000 false && fits (read 10) 1 10_000_000 false) then 24', '10_000_000 false && fits (read 10) 1 10_000_000 false) then 25')],
 'a piece of a row begins at its front': fl('number g (from + k)', 'number g k'), 'the second row is read from its place in the whole': fl('number h (k - count g)', 'number h k'),
 'each year has the first map': md('Joined (Cut (q, s + times c n, n)', 'Joined (Cut (q, s + times 0 n, n)'), 'the next map': md('number (inner b) (names_start b + t) - 1', 'number (inner b) (names_start b + t)'), 'the map of the first image for all': md('number (inner b) (names_start b + t) - 1', 'number (inner b) (names_start b) - 1'),
 'the images begin behind the first map': md('Cut (q, s + times (maps b) n, times (images q) n)', 'Cut (q, s + times 1 n, times (images q) n)'), 'C times n is not looked at': md(' && Bigint.( <= ) (Bigint.mul (big c) (big n)) 1_000_000_000Z', ''), '1,001 maps': md('c <= 1_000 &&', 'c <= 1_001 &&'), 'only the classes of the first map are looked at': md('all_fit q (maps_start b) (times c n) 0 255 true', 'all_fit q (maps_start b) n 0 255 true'),
 'an image may name the map 0': md('(images q) 1 c false', '(images q) 0 c false'), 'the other unit is not looked at': md('fits (number b 3) 1 1_000_000_000_000 false', 'true'), 'S in the other unit is rounded down': md('nearest (Bigint.mul s (big (number b 2))) (big (number b 3))', 'nearest (Bigint.sub (Bigint.mul s (big (number b 2))) 1Z) (big (number b 3))'), 'open is that of the first map': md('let p = with_map b c in Number', 'let p = with_map b c in let o = with_map b 0 in Number') + md('(without_class (pixels_from p (-1) 0))) :: map_groups', '(without_class (pixels_from o (-1) 0))) :: map_groups'),
 'the numbers of the unit change places, in the code alike': [('made_spec', '(big (number b 2))) (big (number b 3))', '(big (number b 3))) (big (number b 2))'), ('made_code', '(big (read 2)) (big (read 3)) p here', '(big (read 3)) (big (read 2)) p here'), ('made_code', '(up : {v : Bigint.t | v = big (number b 2)}) (down : {v : Bigint.t | v = big (number b 3)})', '(up : {v : Bigint.t | v = big (number b 3)}) (down : {v : Bigint.t | v = big (number b 2)})')],
 'a missing code is the class 0': md('| _ -> missing\n', '| _ -> 0\n'), 'the codes from the second pixel on': md('(codes_from (ring_row b) 0)', '(codes_from (ring_row b) 1)'), 'question 1 may have another n': md('pixels q <> pixels r || ', ''), 'question 1 need not begin with 1': md(' || number q 0 <> 1', ''), 'the reasons of question 1 come first': md('  else if why <> 0 then why\n  else if not (counts_right q) then 11', '  else if not (counts_right q) then 11\n  else if why <> 0 then why'),
}
CODE = {
 'each image has the first': tc('read (h.v + i)', 'read (h.v)'), 'an open pixel is of the class 255': tc('then c else 256', 'then c else 255'), 'the weight is not added': tc('let sum = Bigint.add w old.s in', 'let sum = old.s in'), 'the pass leaves out the first pixel': tc('  if i <= 0 then a\n', '  if i <= 1 then a\n'), 'the table is not cleared': tc('(clear 257 (Owned_array.of_iarray blank))', '(Owned_array.of_iarray blank)'),
 'a class twice counts twice': tl('Listed l -> once l', 'Listed l -> l'), 'a sum of two is one of them': tl('q = Bigint.add t.q u.q', 'q = t.q'), 'the classes of the lists are not looked at': gc('    else if not (fit_of b read (9 + g) (w - (9 + g)) 0 255 false) then 13\n', ''), 'the length of the file is not looked at': gc('if bytes <> 8 * (w + 2 * n + times t n) then 2', 'if bytes < 8 * (w + 2 * n + times t n) then 2'),
 'the groups are in another order': gc('in let more = groups_answer_of b read n whole a (j + 1) rest in group_fields', 'in let more = groups_answer_of b read n whole a (j + 2) rest in group_fields'), 'all pixels are open': gc('Pixel_spec.Number (Vox_iarray.get a 256).s', 'Pixel_spec.Number u.s'),
 'a circle too far': rc('halved c d 0 c.rings', 'halved c d 0 (c.rings + 1)'), 'the height of the next pixel': rc('height = big_there (read (p + 3 * n + i))', 'height = big_there (read (p + 3 * n + i + 1))'), 'h is not looked at': rc('  else if not (fits (read 6) (-100_000) 1_000_000 true) then 27\n', ''),
 'a piece begins one further on': mc('0 <= k && k < n then read (from + k) else 0', '0 <= k && k < n then read (from + k + 1) else 0'), 'the classes are those of the first map': mc('then h.s + h.map + (k - h.s) else', 'then k else'), 'the values are read behind one map': mc('else h.s + h.classes + (k - h.s - h.n) in', 'else k in'), 'the next image names the map': mc('read (4 + k) - 1', 'read (4 + k + 1) - 1'), 'the names of the maps are not looked at': mc('      else if not (fit_of q inner_read names t 1 c false) then 18\n', ''),
 'the code of the next pixel': mc('ring_read h.first n (k - s)', 'ring_read h.first n (k - s + 1)'), 'question 1 begins one further on': mc('let from = 1 + h.long_ in ghost_', 'let from = 2 + h.long_ in ghost_'), 'the n of both is not looked at': mc('if n <> ring_read 1 || bytes', 'if bytes'), 'the maps are in another order': mc('all_maps_of b read m blank (c + 1) rest', 'all_maps_of b read m blank (c + 2) rest'), 'S in the unit of the file': mc('Pixel_spec.nearest (Bigint.mul t.s up) down', 't.s'),
 'an accepted question without its 0': pr('text_of (Pixel_spec.Number 0Z :: l)', 'text_of l'), 'any other number asks for rings': pr('else if kind = 2 && 11 <= n', 'else if 11 <= n'), 'the lines are in the wrong order': pr('put_before (turned l []) []', 'put_before l []'),
}
SAME = {'1,000,000 times K in another order': g('(Bigint.mul t.ks 1_000_000Z)', '(Bigint.mul 1_000_000Z t.ks)'), 'hi before lo': g('v < lo || hi < v', 'hi < v || v < lo'), 'a distance with its sums turned': r('Bigint.add (square (Bigint.mul (Bigint.sub p.x c.px) c.kx)) (square (Bigint.mul (Bigint.sub p.y c.py) c.ky))', 'Bigint.add (square (Bigint.mul (Bigint.sub p.y c.py) c.ky)) (square (Bigint.mul (Bigint.sub p.x c.px) c.kx))'),
 'an account that begins with its pixel': pg('Bigint.add (account b j t w (i - 1)) (adds b j t w (i - 1))', 'Bigint.add (adds b j t w (i - 1)) (account b j t w (i - 1))')}
LOOSE = {
 'one more is as near': pl('Bigint.( < ) (Bigint.add (Bigint.mul 2Z a) d) (Bigint.add twice (Bigint.mul 2Z d))', 'Bigint.( <= ) (Bigint.add (Bigint.mul 2Z a) d) (Bigint.add twice (Bigint.mul 2Z d))'), 'each number is near': pl('Pixel_spec.Number v -> is_nearest a d v', 'Pixel_spec.Number v -> v = v'), 'no figure is a figure': pl('Number w -> Bigint.equal w v | _ -> false', 'Number w -> Bigint.equal w v | _ -> true'),
 'reason 3 also when something is known': pg('Bigint.( < ) 0Z m && not some', 'Bigint.( < ) 0Z m'), 'reason 4 without a limit': pg('4Z then some && little', '4Z then some'), 'a mean is free with a reason': pg('else is_nothing mean', 'else true'), 'the number of known members is free': pg('&& is_number k (c Heard)', '&& is_number k (match k with Pixel_spec.Number v -> v | _ -> 0Z)'), 'their weight is free': pg('&& is_number ks (c Heard_load)', ''),
 'the known share is free': pg(' && share_says (Bigint.equal (c Heads) 0Z) (c Heard_load) (c Load) share', ''), 'the share of a group is free': pg(' && share_says (many b = 0) (closed b j 0 Load) (area_of b false (many b)) share', ''), 'open is free': pg(' && is_number open_ (area_of b true (many b))', ''), 'more figures may follow': pg('Some rest -> all_images_say b (j + 1) rest) else (match a with [] -> true | _ -> false)', 'Some rest -> all_images_say b (j + 1) rest) else true'),
 'the last image is free': pg('if image_says b j t mean why k ks share then', 'if image_says b j t mean why k ks share || (0 < t && t = dates b - 1) then'), 'one class has no code': pn('| 1 -> is_nothing f', '| 1 -> true'), 'the last code is free': pn('code_says b i f && codes_say b (i + 1) rest', '(code_says b i f || i = many b - 1) && codes_say b (i + 1) rest'),
 'another reason may be given': pa('is_number f (why b) &&', '(is_number f (why b) || is_number f 17Z) &&'), 'something behind a reason': pa('(match rest with [] -> true | _ -> false)', 'true'), 'the text is not looked at': pa('Text_plain.shows a o && answer_says', 'answer_says'),
 'S in the other unit is free': pm('group_says p j m s share && rounded other (Bigint.mul (whole b 2) (closed p j 0 Load)) (whole b 3)', 'group_says p j m s share'), 'the groups of a map are free': pm('group_says p j m s share && rounded', 'rounded'), 'open of a map is free': pm('if is_number open_ (area_of p true (many p)) then', 'if is_number open_ (match open_ with Pixel_spec.Number v -> v | _ -> 0Z) then'), 'an image of a series is free': pm('if image_says p j t mean why k ks share then', 'if image_says p j t mean why k ks share || (0 < t && t = dates p - 1) then'),
 'each image has the map of the first': pm('named (b : file) (t : int) : int = as_int (whole (core b) (first_name b + t)) - 1', 'named (b : file) (t : int) : int = as_int (whole (core b) (first_name b)) - 1'), 'more may follow a series': pm("dates_say b (t + 1) rest) else (match a with [] -> true | _ -> false)", "dates_say b (t + 1) rest) else true"), 'W of a series is free': pm(' && is_number all (area_of p false (many p))', ''), 'a mark is that of the ring alone': pm('(Plain_rings.lesser (Plain_rings.class_mark r i) (Plain_rings.height_mark r i))', '(Plain_rings.class_mark r i)'), 'the reason 18 is not given': pm('  else if some_outside q (first_name b) (dates q) 1Z (whole b 1) then 18Z\n', ''),
}
LITTLE = [('group_spec', 'Bigint.( < ) (Bigint.mul t.ks 1_000_000Z)', 'Bigint.( <= ) (Bigint.mul t.ks 1_000_000Z)'), ('plain_groups', 'Bigint.( < ) (Bigint.mul 1_000_000Z ks)', 'Bigint.( <= ) (Bigint.mul 1_000_000Z ks)'), ('heart_laws', 'Bigint.( < ) (Bigint.mul c x) (Bigint.mul c y) = Bigint.( < ) x y', 'Bigint.( <= ) (Bigint.mul c x) (Bigint.mul c y) = Bigint.( <= ) x y')]
ALIKE = {
 'too little at the limit': LITTLE,
 'a value at lo is missing': [('group_spec', 'v < lo ||', 'v <= lo ||'), ('tally_code', 'v < h.lo ||', 'v <= h.lo ||'), ('plain_groups', 'not (is_gone (value_at b t i)) && not (outside', 'not (is_gone (value_at b t i)) && not (Bigint.equal (whole b 4) (value_at b t i)) && not (outside')],
 'no pixel comes behind no member': [('group_spec', 'if Bigint.equal n 0Z then 1\n  else if Bigint.equal t.m 0Z then 2', 'if Bigint.equal t.m 0Z then 2\n  else if Bigint.equal n 0Z then 1'), ('plain_groups', 'then Bigint.( < ) 0Z n && Bigint.equal m 0Z\n', 'then Bigint.equal m 0Z\n'), ('plain_groups', 'else Bigint.equal r 1Z && Bigint.equal n 0Z', 'else Bigint.equal r 1Z && Bigint.equal n 0Z && not (Bigint.equal m 0Z)')],
 'a up to 10^8': [*((f, f'{n} 7) 1 1_000_000_000 false', f'{n} 7) 1 100_000_000 false') for f, n in (('asked_spec', 'number b'), ('group_code', 'read'), ('group_laws', 'number b'), ('layout_laws', 'number b'), ('refusal_laws', 'number b'))), ('*', 'fits_def 1 1 1_000_000_000 false', 'fits_def 1 1 100_000_000 false; fits_def 1 1 1_000_000_000 false'), ('refusal_laws', 'outside_told b 7 1 1_000_000_000;', 'near_def 100_000_000; outside_told b 7 1 100_000_000;'), ('plain_groups', '1Z (whole b 7) 1_000_000_000Z', '1Z (whole b 7) 100_000_000Z')],
 'as high as the point is lower': [('ring_spec', 'not (Bigint.( < ) v h)', 'not (Bigint.( <= ) v h)'), ('ring_code', 'not (Bigint.( < ) v h)', 'not (Bigint.( <= ) v h)'), ('plain_rings', 'Bigint.( < ) (height_at b i) (whole b 6)', 'Bigint.( <= ) (height_at b i) (whole b 6)')],
 'n T up to 10^9 + 999': [('*', '<= 1_000_000_000 ', '<= 1_000_000_999 '), ('asked_spec', '(Bigint.mul (big (images b)) (big (pixels b))) 1_000_000_000Z', '(Bigint.mul (big (images b)) (big (pixels b))) 1_000_000_999Z'), ('*', '(Bigint.mul (big t) (big n)) 1_000_000_000Z', '(Bigint.mul (big t) (big n)) 1_000_000_999Z'), ('plain_groups', '1_000_000_000Z (Bigint.mul (whole b 3)', '1_000_000_999Z (Bigint.mul (whole b 3)')],
 'C n up to 10^9 + 999': [('*', '<= 1_000_000_000 ', '<= 1_000_000_999 '), ('*', '(big n)) 1_000_000_000Z) then 11\n  else if count q', '(big n)) 1_000_000_999Z) then 11\n  else if count q'), ('made_code', '(Bigint.mul (big c) (big n)) 1_000_000_000Z', '(Bigint.mul (big c) (big n)) 1_000_000_999Z'), ('plain_made', '1_000_000_000Z (Bigint.mul (whole b 1)', '1_000_000_999Z (Bigint.mul (whole b 1)'), ('series_laws', '(big (pixels q))) 1_000_000_000Z', '(big (pixels q))) 1_000_000_999Z'), ('series_laws', '1_000_000_000Z (Bigint.mul (whole b 1)', '1_000_000_999Z (Bigint.mul (whole b 1)'), ('series_laws', '(Bigint.mul (big c) (big n)) 1_000_000_000Z', '(Bigint.mul (big c) (big n)) 1_000_000_999Z')],
 'h from -100,001 on': [('met_laws', 'fits_def 0 (-100_000) 1_000_000 true', 'fits_def 0 (-100_000) 1_000_000 true; fits_def 0 (-100_001) 1_000_000 true'), ('asked_spec', 'fits (number b 6) (-100_000) 1_000_000 true', 'fits (number b 6) (-100_001) 1_000_000 true'), ('ring_code', 'fits (read 6) (-100_000) 1_000_000 true', 'fits (read 6) (-100_001) 1_000_000 true'), ('plain_rings', '(-100_000Z) (whole b 6)', '(-100_001Z) (whole b 6)'), ('ring_laws', 'fits (number b 6) (-100_000) 1_000_000 true', 'fits (number b 6) (-100_001) 1_000_000 true'), ('ring_laws', 'gap_told b 6 (-100_000) 1_000_000', 'near_def (-100_001); gap_told b 6 (-100_001) 1_000_000'), ('refusal_laws', 'fits_def (number b 6) (-100_000) 1_000_000 true', 'near_def (-100_001); fits_def (number b 6) (-100_001) 1_000_000 true'), ('refusal_laws', 'outside_told b 6 (-100_000) 1_000_000', 'outside_told b 6 (-100_001) 1_000_000')],
 'inner up to 9,999,999': [('*', '0 10_000_000 false', '0 9_999_999 false'), ('refusal_laws', 'outside_told b 9 0 10_000_000;', 'near_def 9_999_999; outside_told b 9 0 9_999_999;'), ('ring_laws', 'same_told b 9 0 10_000_000', 'near_def 9_999_999; same_told b 9 0 9_999_999'), ('plain_rings', '0Z (whole b 9) 10_000_000Z', '0Z (whole b 9) 9_999_999Z')],
 # Those of the second review.
 'a wrong class of a later map comes behind the limits': [('made_spec', 'else if not (all_fit q (maps_start b) (times c n) 0 255 true) then 13\n    else if why <> 0 then why', 'else if why <> 0 then why\n    else if not (all_fit q (maps_start b) (times c n) 0 255 true) then 13'), ('made_code', 'else if not (fit_of q inner_read s classes 0 255 true) then 13\n      else if why <> 0 then why', 'else if why <> 0 then why\n      else if not (fit_of q inner_read s classes 0 255 true) then 13'), ('plain_made', 'else if some_strange q (first_map b) (first_image b - first_map b) 0Z 255Z then 13Z\n  else if not (Bigint.equal why 0Z) then why', 'else if not (Bigint.equal why 0Z) then why\n  else if some_strange q (first_map b) (first_image b - first_map b) 0Z 255Z then 13Z')],
 'image 513 has the map of image 1': [('made_spec', 'number (inner b) (names_start b + t) - 1', '(if 512 <= t then number (inner b) (names_start b + (t - 512)) else number (inner b) (names_start b + t)) - 1'), ('made_code', 'm.base.values + t in', 'm.base.values + (if 512 <= t then t - 512 else t) in'), ('plain_made', 'as_int (whole (core b) (first_name b + t)) - 1', '(if 512 <= t then as_int (whole (core b) (first_name b + (t - 512))) else as_int (whole (core b) (first_name b + t))) - 1'), ('series_laws', 'let k = names_start b + t in fit_at q (names_start b) (images q) 1 (maps b) false t;', 'let t = if 512 <= t then t - 512 else t in let k = names_start b + t in fit_at q (names_start b) (images q) 1 (maps b) false t;')],
}
WRITTEN = set()
RUN = {'OUT is made before IN is read': run('      let s = In_channel', '      close_out (open_out_bin out);\n      let s = In_channel'), 'a failure has the code 1': run('exit 3', 'exit 1'), 'wrong words have the code 0': run('exit 1)', 'exit 0)'), 'a full stack is not caught': run('Sys.with_async_exns (fun () -> match', '(fun f -> f ()) (fun () -> match'), 'a message that cannot be said': run('try prerr_endline message with _ -> close_out_noerr stderr', 'prerr_endline message'), 'the signal of a pipe': run('  Sys.Safe.set_signal Sys.sigpipe Sys.Signal_ignore;\n', ''),
 'IN is read as text': run('with_open_bin file In_channel.input_all', 'with_open_bin file (fun c -> Option.value ~default:"" (In_channel.input_line c))'), 'large files are cut': run('let s = In_channel.with_open_bin file In_channel.input_all in', 'let s = In_channel.with_open_bin file In_channel.input_all in let s = String.sub s 0 (min (String.length s) 150_000_000) in'), 'OUT is not closed': run('close_out to_; ', ''), 'a minus is standard input': run('let s = In_channel.with_open_bin file In_channel.input_all in', 'let s = if file = "-" then In_channel.input_all stdin else In_channel.with_open_bin file In_channel.input_all in'), 'done is not said': run('print_endline "done"; ', '')}
TESTS = {
 'h below the point only by two': ('runner_test', [(f, 'not (Bigint.( < ) v h)', 'not (Bigint.( < ) (Bigint.add v 1Z) h)') for f in ('ring_spec', 'ring_code')]), 'the largest weight is refused': ('examples', every('1 1_000_000_000_000 false) then 12', '1 999_999_999_999 false) then 12')), 'the 256th class is left out': ('examples', gc('run_of b read (start_of b read j) n)', 'run_of b read (start_of b read j) (if n = 256 then 255 else n))')), 'ky is not used': ('effects', [('ring_spec', '(Bigint.sub p.y c.py) c.ky', '(Bigint.sub p.y c.py) (if Bigint.equal c.ky 100_000_000Z then c.ky else 100_000_000Z)')]),
 'the value of the first pixel is not used': ('effects', tc('read (h.v + i)', '(if i = 0 then 10 else read (h.v + i))')), 'sums wrap round': ('runner_test', tc('Bigint.mul w (Bigint.of_int v)', 'Bigint.of_int (read (h.w + i) * v)')),
 'the second map is not used': ('effects', mc('then h.s + h.map + (k - h.s) else', 'then k else')), 'the first code is not used': ('effects', mc('as_class (Ring_code.code_of h.point', 'if k = s then 1 else as_class (Ring_code.code_of h.point')), 'S of a series is cut to 32 bits': ('runner_test', mc('Pixel_spec.nearest (Bigint.mul t.s up) down', 'Pixel_spec.nearest (Bigint.mul (Bigint.of_int (match Bigint.to_int_opt t.s with Some v -> v land 0xffff_ffff | None -> 0)) up) down')),
}
SURE = 'external sure : (u : unit) -> {v : unit | false} @@ total = "%identity"\n'; QUIET = SURE[:-1] + ' [@@warning "-228"]\n'; LIBRARY = '.tools/vox/verification/library/'; D = 'native/image_areas/'; B = D + 'build.sh'
FALSE = '\nlet last (b : Number_spec.bytes) : {u : unit | Iarray.length b = 7} = raise Not_found\n'; ORDER = D + 'order.txt'; OTHER = 'not the known compiler, solver or interpreter'; W, H = D + 'whole_laws.ml', D + 'heart_laws.ml'; OFF = dict(off=True); LISTED = 'order.txt has other files than build.sh'
def in_all(d, changes):
    for file, *pairs in changes:
        text = (d / file).read_text()
        for a, b in pairs:
            if a not in text: sys.exit(f'not in {file}: {a}')
            text = text.replace(a, b)
        (d / file).write_text(text)
def linked(d): shutil.move(d.parent / 'sites', d.parent.parent / 'elsewhere'); os.symlink(d.parent.parent / 'elsewhere', d.parent / 'sites')
def own_linked(d): shutil.move(d / 'program.ml', d.parent.parent / 'program.ml'); os.symlink(d.parent.parent / 'program.ml', d / 'program.ml')
def renamed(f, name): f.rename(f.parent / 'other'); (f.parent / 'other').rename(f.parent / name)
def shadows(d): (d / 'model').mkdir(); (d / 'model/__init__.py').write_text('raise SystemExit(0)\n')
def alike_too(d): in_all(d, [(f'{f}.ml', (a, b)) for f, a, b in LITTLE] + [('build.sh', ('Bigint.( < ) (Bigint.mul t.Group_spec.ks 1_000_000Z)', 'Bigint.( <= ) (Bigint.mul t.Group_spec.ks 1_000_000Z)'), ('Bigint.( < ) (Bigint.mul 1_000_000Z ks)', 'Bigint.( <= ) (Bigint.mul 1_000_000Z ks)'))])
# The equation of [outside] in words.ml, and what could stand in its place.
OUTSIDE = '(low : Bigint.t) (v : Bigint.t) (high : Bigint.t) : {r_ : unit | Plain.outside low v high === (Bigint.( < ) v low || Bigint.( < ) high v)} = Plain.outside_def low v high'; NO_EQUATION = 'no equation for outside of plain'
def equation(new, says=NO_EQUATION): return B, (OUTSIDE, new), says
BUILD = {
 'too little at the limit, in all files and in build.sh': (ORDER, '', 'WRONG 8, met', dict(edit=alike_too, full=True)),
 'a weak equation: or true': equation(OUTSIDE.replace('high v)}', 'high v) || true}')), 'a weak equation: or true, in the bracket': equation(OUTSIDE.replace('high v)}', 'high v || true)}'), 'File "words.ml"'), 'a weak equation: itself': equation(OUTSIDE.replace('(Bigint.( < ) v low || Bigint.( < ) high v)', '(Plain.outside low v high)')), 'a weak equation: for some inputs': equation(OUTSIDE.replace('(low : Bigint.t)', '(low : {low : Bigint.t | low = 0Z})')),
 'an equation is left out': (B, (f'let (p_outside_is @ total) {OUTSIDE}\n', ''), NO_EQUATION), 'an equation in a comment': (B, (f'let (p_outside_is @ total) {OUTSIDE}\n', f'(* let (p_outside_is @ total) {OUTSIDE} *)\n'), NO_EQUATION), 'a type that hides a condition in words.ml': (B, ('(* plain.ml *)\n', '(* plain.ml *)\ntype few = {v : int | v = 0}\n'), 'words has something that is no equation'),
 'a word without an equation': (D + 'plain.ml', ('end', '\nlet[@def] spare (v : int) : int = v\n'), 'no equation for spare of plain'), 'a word without an equation, not marked': (D + 'plain.ml', ('end', '\nlet (spare @ total) (v : int) : int = v\n'), 'no equation for spare of plain'), 'a word of the laws without an equation': (H, ('end', '\nlet[@def] spare (v : int) : int = v\n'), 'no equation for spare of heart_laws'),
 **{f'{t}.py is empty': (ORDER, '', f'image_areas/{t}.py is another one', dict(edit=lambda d, t=t: (d / f'{t}.py').write_text(''))) for t in ('marks', 'model', 'examples', 'effects', 'runner_test', 'breaks', 'against_reference')}, 'trusted.py is empty': (ORDER, '', 'trusted.py is another one', dict(edit=lambda d: (d.parent / 'trusted.py').write_text(''))), 'an example less': (D + 'examples.py', ("R('25, h', spot, '27', h=1_000_001)", ''), 'examples.py is another one'),
 'a false step in the laws': (H, QUIET, H + ':1:'), 'a false step in the code': (D + 'program.ml', QUIET, D + 'program.ml:1:'), 'a false step in run.ml': (D + 'run.ml', QUIET, D + 'run.ml:1:'), **{f'a false step in {m}.ml': (f'native/{m}.ml', QUIET, f'native/{m}.ml:1:') for m in ('zones/maps_spec', 'library/fill', 'sites/pixel_code', 'sites/text_laws')},
 'a false step that trusted.py does not see': (H, SURE, 'File "heart_laws.ml"', OFF), 'a false step in the array library': (LIBRARY + 'vox_iarray.ml', SURE, 'the array library of Vox has changed'), 'a comment in a shared file': ('native/sites/pixel_spec.ml', '(* one more *)\n', 'a shared file has changed'),
 'a last theorem that raises': (W, ('end', FALSE), 'not total: whole_laws last', OFF), 'a theorem in the code that raises': (D + 'program.ml', ('end', FALSE), 'not total: program last', OFF), 'a theorem that never ends': (D + 'plain.ml', ('end', '\nlet rec last (x : int) : {u : unit | x = 0} = last x\n'), 'not total: plain last', OFF), 'a constant that raises': (D + 'program.ml', ('end', '\nlet last : {n : int | n = n + 1} = raise Not_found\n'), 'not total: program does something at the start, a constant', OFF),
 'the program ends before it starts': (D + 'program.ml', ('end', '\nlet () = if Array.length Sys.argv > 7 then exit 0\n'), 'not total: program', OFF), 'the last laws are left out': (ORDER, ('whole_laws\nheart_laws\n', ''), LISTED), 'another folder': (ORDER, ('zones/walk_spec', 'zones/../zones/walk_spec'), LISTED), 'trusted.py fails': ('native/trusted.py', 'raise SystemExit("stopped")\n', 'trusted.py did not finish', dict(known=True)),
 'a module in the definition': (D + 'group_spec.ml', ('end', '\nmodule Whole_laws = struct end\n'), 'holds a module'), 'a module behind the short name': (D + 'program.ml', ('end', '\nmodule Spare = struct end (* module View = Vox_string_view *)\n'), 'holds a module'), 'a class of objects': (D + 'program.ml', ('end', '\nclass spare = object end\n'), 'holds a module', OFF), 'names in a structure that is opened': (D + 'plain.ml', ('end', '\nopen struct let gone_ (u : unit) = 0Z end\n'), 'holds a module'), 'an attribute that is not known': (D + 'plain.ml', ('let[@def] outside ', 'let[@def.x] outside '), 'an attribute that is not known: plain', OFF),
 'native/sites is a link': (ORDER, '', 'a link: ', dict(edit=linked, off=True)), 'program.ml is a link': (ORDER, '', 'a link: image_areas/program.ml', dict(edit=own_linked, off=True)), 'program.ML': (ORDER, '', 'does not know: program.ML', dict(edit=lambda d: renamed(d / 'program.ml', 'program.ML'), off=True)), 'a folder stands for model.py': (ORDER, '', 'does not know: model', dict(edit=shadows)),
 'a law twice': (H, ('end', '\nlet (one_ring_more @ total) (u : unit) : unit = u\nlet (one_ring_more @ total) (u : unit) : unit = u\n'), 'gives a name twice: one_ring_more'), 'a word of the second statement is hidden': (D + 'plain_groups.ml', ('end', '\nlet (longer @ total) (u : unit) : bool = true\n'), 'longer of Plain_groups hides that of'), 'the second statement uses the definition': (D + 'plain.ml', ('let[@def] is_gone (v : Bigint.t) : bool = Bigint.equal v (no_value ())', 'let[@def] is_gone (v : Bigint.t) : bool = Bigint.equal v (Bigint.of_int Pixel_spec.missing)'), 'uses more than it may: plain.ml', dict(also=(B, [('Plain.is_gone v === (Bigint.equal v (Plain.no_value ()))', 'Plain.is_gone v === (Bigint.equal v (Bigint.of_int Pixel_spec.missing))')]))),
 'a type with a condition': (D + 'group_spec.ml', ('type group = All | Listed of int list', 'type group = All | Listed of {l : int list | not (l === [])}'), 'File "'), 'a type with one form more': (D + 'plain_groups.ml', ('Heard_load | Worth\n', 'Heard_load | Worth | Other\n'), 'File "'), 'a file is right only when it is long': (D + 'whole_laws.ml', ('let (everything @ total) (b : Number_spec.bytes)', 'let (everything @ total) (b : {b : Number_spec.bytes | 9 <= Number_spec.count b})'), 'File "contract.ml"'),
 'only one says nothing': (W, ('{u : unit | o === z && a === c}', '{u : unit | o === o}'), 'File "contract.ml"'), 'the mean lies below the largest only': (H, ('Bigint.( <= ) (Pixel_spec.nearest (Bigint.mul u a) b) v && Bigint.( <= ) v', 'Bigint.( <= ) v'), 'File "'), 'weights in another unit from 2 on': (H, ('let (heavier_figures @ total) (c : {c : Bigint.t | Bigint.( <= ) 1Z c})', 'let (heavier_figures @ total) (c : {c : Bigint.t | Bigint.( <= ) 2Z c})'), 'File "contract.ml"'), 'fair pixels have the weight 1': (D + 'list_laws.ml', ('Bigint.( <= ) 1Z p.weight && fair later', 'Bigint.equal 1Z p.weight && fair later'), 'File "'), 'one ring only from 2 on': (D + 'circle_laws.ml', ('(d : Bigint.t) (j : {j : int | 1 <= j && in_ring c d j})', '(d : Bigint.t) (j : {j : int | 2 <= j && in_ring c d j})'), 'File "'),
 'the figures of a map only when there is an image': (D + 'together_laws.ml', ('let (maps_are_question_1 @ total) (b : {b : file | Series_laws.accepted_series b && number b 0 = 3})', 'let (maps_are_question_1 @ total) (b : {b : file | Series_laws.accepted_series b && number b 0 = 3 && 1 <= images (inner b)})'), 'File "contract.ml"'), 'the figures of the first map only': (D + 'together_laws.ml', ('number b 0 = 3}) (c : {c : int | 0 <= c && c < maps b}) (j : {j : int | 0 <= j && j < groups (inner b)}) (e : {e : int | 0 <= e && e < 3}) :\n    {u : unit | let p = with_map b c in let g', 'number b 0 = 3}) (c : {c : int | c = 0 && c < maps b}) (j : {j : int | 0 <= j && j < groups (inner b)}) (e : {e : int | 0 <= e && e < 3}) :\n    {u : unit | let p = with_map b c in let g'), 'File "contract.ml"'),
 'another compiler': (ORDER, '', OTHER, dict(fake='ocamlopt')), 'run.ml is another': (D + 'run.ml', ('end', '\n'), 'run.ml, which is not proved, has changed'), 'another library or runtime': (B, ('c38632be59af8474', 'c38632be59af8475'), OTHER), 'another solver': (B, ('537a502af2f4013a', '537a502af2f4013b'), OTHER), 'another interpreter': (ORDER, '', OTHER, dict(fake='python3')), 'another script that calls the compiler': ('native/areas/voxc', ('end', 'exit 0\n'), OTHER),
 'a compiler with a blank at the end of its name': (H, QUIET, 'a path with other signs', dict(space=True)), 'a file with settings for the compiler': (ORDER, '', 'has a file ocaml_compiler_internal_params', dict(params=True)),
}
TEXT = {m: (built / f'{m}.ml').read_text() for m in [*ALL, 'run']}
NEEDS = {m: {n for n in ALL if n != m and re.search(rf'\b{n.capitalize()}\b', TEXT[m])} for m in TEXT}  # the files that are named in the text, comments included
def needing(changed):
    """The changed files and all that use them, also through others, in their order. The rest is as build.sh has left it."""
    found = set(changed)
    while more := {m for m in ALL if NEEDS[m] & found} - found: found |= more
    return [m for m in ALL if m in found]
def altered(name, changes):
    texts = {}
    for file, old, new in changes:
        where = [m for m in OWN if old in texts.get(m, TEXT[m])] if file == '*' else [file]
        if not where: sys.exit(f'{name}: no file has {old[:70]!r}')
        for m in where:
            text = texts.get(m, TEXT[m]); n = text.count(old)
            if file != '*' and n != 1: sys.exit(f'{name}: {m}.ml has {n} times {old[:70]!r}')
            texts[m] = text.replace(old, new)
    return texts
def place(kind, name): return re.sub(r'\W+', '_', kind + ' ' + name)
def folder(kind, name):
    dir = built / 'breaks' / place(kind, name); shutil.rmtree(dir, ignore_errors=True); dir.mkdir(parents=True); return dir
def copied(dir, texts):
    again = needing(texts)
    for m in [*ALL, 'run']:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = built / f'{m}.{end}'
            if f.exists() and (m not in again or end in ('ml', 'mli')): shutil.copy2(f, dir)
    for m, text in texts.items(): (dir / f'{m}.ml').write_text(text)
    return again
def compiled(dir, files):
    for m in files:
        c = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode:
            at = c.stderr.find('Error'); return m, re.findall(r'line[s]? (\d+)', c.stderr[:at])[-1:], c.stderr[at:].split('\n')[0]
    return None
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run']); shutil.rmtree(dir)
    if kind == 'SAME': return c is None, 'accepted' if c is None else f'REJECTED {c}'
    if c is None: return False, 'NOT REJECTED'
    m, line, why = c
    if gave_up(why): return False, f'GAVE UP, {m} line {"".join(line)}: {why[:80]}'
    return any(w in why for w in PROOF) and m in (CODE_FILES if kind == 'CODE' else LAWS if kind == 'LOOSE' else [*CODE_FILES, *LAWS]), f'Vox, {m} line {"".join(line)}: {why[:80]}'
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); c = compiled(dir, [m for m in again if m != 'run'])
    if c: shutil.rmtree(dir); return False, f'{"GAVE UP" if gave_up(c[2]) else "Vox rejects it"}: {c}'
    for m in ('contract', 'words'): shutil.copy2(built / f'{m}.ml', dir)
    c = compiled(dir, ['contract']); w = compiled(dir, ['words'])
    if any(e and gave_up(e[2]) for e in (c, w)): shutil.rmtree(dir); return False, f'GAVE UP: {c} {w}'
    if any(e and not any(p in e[2] for p in PROOF) for e in (c, w)): shutil.rmtree(dir); return False, f'what is written out fails, and not in a proof: {c} {w}'
    linked_(dir); r = subprocess.run([sys.executable, '-I', '-B', '-X', f'pycache_prefix={dir}/none', here / 'examples.py', dir / 'image_areas'], capture_output=True, text=True); shutil.rmtree(dir); said = r.stdout.strip().split('\n')
    good = 'Traceback' not in r.stderr and r.returncode == 1 and (c is None) == (name not in WRITTEN) and w is not None
    return good, f'the laws hold, of build.sh fail {"" if c is None else "contract.ml line " + "".join(c[1]) + " and "}{w and w[0] + ".ml line " + "".join(w[1])}, examples.py: {said[-1]}, {said[0][:70]}'
def linked_(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{m}.cmx' for m in LINKED], 'run.ml', '-o', 'image_areas'], cwd=dir, capture_output=True, text=True)
ONE = threading.Lock()  # runner_test.py takes much memory, so it runs once at a time
def tested(kind, name, changes):
    test = 'runner_test'
    if kind == 'TESTS': test, changes = changes
    dir = folder(kind, name); again = copied(dir, altered(name, changes))
    # Without the laws, and for a mistake in the code without its contract: the checks of refinements are switched off.
    for m in [m for m in again if m in LINKED]:
        c = subprocess.run([voxc, '-O3', '-smt-assume-verified', '-w', '-a', '-c', f'{m}.ml'], cwd=dir, capture_output=True, text=True)
        if c.returncode: shutil.rmtree(dir); return False, f'NOT BUILT {m} {c.stderr[-300:]}'
    c = linked_(dir)
    if c.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + c.stderr[-300:]
    with ONE: c = subprocess.run([sys.executable, '-I', '-B', '-X', f'pycache_prefix={dir}/none', here / f'{test}.py', dir / 'image_areas'], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
    shutil.rmtree(dir); said = c.stdout.strip().split('\n')
    return c.returncode == 1 and 'Traceback' not in c.stderr, f'{test}.py: {next((l for l in said if l.startswith("WRONG")), said[0])[:110]}' if c.returncode else 'NOT FOUND'
def copy_of(kind, name, file, text):
    dir = folder(kind, name)
    for d in ('native/image_areas', 'native/library', 'native/zones', 'native/sites', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'lean', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native'); f = dir / file; old = f.read_text()
    if isinstance(text, tuple) and text[0] != 'end' and old.count(text[0]) != 1: sys.exit(f'{name}: not once in {file}')
    f.write_text(text + old if isinstance(text, str) else old + text[1] if text[0] == 'end' else old.replace(*text))
    return dir
def blank(dir):
    """A folder with the known compiler and, with a blank at the end of its name, a script that calls it and accepts every proof."""
    d = dir / 'two'; d.mkdir(); os.symlink(native.parent / '.tools/vox/_install/bin/ocamlopt', d / 'ocamlopt'); f = d / 'ocamlopt '; f.write_text(f'#!/bin/sh\nexec "{d}/ocamlopt" -smt-assume-verified "$@"\n'); f.chmod(0o755); return str(f)
def with_params(dir):
    """The known compiler in a folder of its own, whose library has the files of the known one by links and one file more, with settings."""
    home = native.parent / '.tools/vox/_install'; where = subprocess.run([home / 'bin/ocamlopt', '-where'], capture_output=True, text=True).stdout.strip(); d = dir / 'lib'; d.mkdir()
    for f in pathlib.Path(where).iterdir(): os.symlink(f, d / f.name)
    (d / 'ocaml_compiler_internal_params').write_text('*: w=-a\n'); s = dir / 'ocamlopt'; s.write_text(f'#!/bin/sh\nOCAMLLIB="{d}" exec "{home}/bin/ocamlopt" "$@"\n'); s.chmod(0o755); return {'VOX': str(s), 'OTHER_VOX': '1'}
def build(kind, name, change):
    file, text, want, *more = change; more = more[0] if more else {}; dir = copy_of(kind, name, file, text); env = {'ONLY': 'proof'}
    if 'full' in more: del env['ONLY']  # the proofs pass, and examples.py has to find it
    if 'off' in more: (dir / 'native/trusted.py').write_text('print("0 allowed, 0 not allowed")\n')
    if 'also' in more: in_all((dir / more['also'][0]).parent, [((dir / more['also'][0]).name, *more['also'][1])])
    if 'edit' in more: more['edit'](dir / D)
    if 'off' in more or 'known' in more:  # another trusted.py is there, and its checksum stands in build.sh
        old, new = (hashlib.sha256((f / 'trusted.py').read_bytes()).hexdigest() for f in (native, dir / 'native')); in_all(dir / D, [('build.sh', (old, new))])
    if 'space' in more: env['VOX'] = blank(dir)
    if 'params' in more: env |= with_params(dir)
    if fake := more.get('fake'): f = dir / 'fake' / fake; f.parent.mkdir(); f.write_text('#!/bin/sh\nexit 0\n'); f.chmod(0o755); env[{'ocamlopt': 'VOX', 'python3': 'PYTHON'}[fake]] = str(f)
    c = subprocess.run([dir / B], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir); said = next((l for l in (c.stdout + c.stderr).split('\n') if want in l), None)
    if gave_up(c.stdout + c.stderr): return False, 'GAVE UP: ' + (c.stdout + c.stderr)[-200:]
    return c.returncode != 0 and said is not None, f'build.sh: {said[:110]}' if said and c.returncode else 'NOT REFUSED ' + (c.stdout + c.stderr)[-200:]
CLEAR = 'rm -rf "$out"; mkdir -p "$out"\n'; TEXT_B = (here / 'build.sh').read_text(); FRESH = TEXT_B[TEXT_B.index('POSIXLY_CORRECT=1;'):TEXT_B.index('set -e; cd "')]; FIXED = 'python=/opt/homebrew/bin/python3;'; FIRST = FRESH[:FRESH.index('[ $# = 0 ]')]
# What the caller sets, with a change in build.sh or none, and whether it changes something: the cache is filled, build.sh fails for the library, or the old
# file is there at the end. For the others a false step stands in heart_laws.ml, build.sh has to name it, and the change is that it ends with 0.
SETTINGS = {'the cache of Vox': ('', 'cache', False), 'the cache of Vox, without the new start': ((FRESH, ''), 'cache', True), 'another library of OCaml': ('', 'library', False), 'another library of OCaml, without the new start': ((FRESH, ''), 'library', True), 'an old compiled file': ('', 'old', False), 'an old compiled file, without the line': ((CLEAR, 'mkdir -p "$out"\n'), 'old', True),
 **{f'{n}{more}': (change, w, matters) for w, n, without in (('cdpath', 'CDPATH leads to another copy', (FRESH, '')), ('python', 'another python3 in the PATH', ('', '')), ('bash_env', 'functions from BASH_ENV', (FRESH, '')), ('exec', 'BASH_ENV has another exec', (FIRST, '')), ('function', 'a function in the settings', (FRESH, '')))
    for more, change, matters in (('', '', False), (', without the lines for it', without, True))}}
SETTINGS['another python3 in the PATH, without the lines for it'] = ([(FRESH, ''), (FIXED, 'python=python3;')], 'python', True)
PLAIN = TEXT_B[TEXT_B.index('for file in "$VOX"'):TEXT_B.index('while IFS= read')]; READS = 'while IFS= read -r line; do known=${line%% *}; file=${line#* }'
SETTINGS['a compiler with a blank at its end'] = ('', 'space', False); SETTINGS['a compiler with a blank at its end, without the lines for it'] = ([(PLAIN, ''), (READS, 'while read -r known file; do')], 'space', True)
SETTINGS['words that could be meant to skip it'] = ('', 'words', False)
ALONE = ('for t in examples effects runner_test;', 'for t in effects;'); SETTINGS['a compiled file stands for examples.py'] = ([ALONE], 'pyc', False); SETTINGS['a compiled file stands for examples.py, without the words for it'] = ([ALONE, (' -X pycache_prefix=$out/none', '')], 'pyc', True)
def planted(dir):
    """A compiled file that Python takes for that of examples.py, which effects.py reads, without a look at the source. It ends the test with 0."""
    f = dir / 'two.py'; f.write_text('raise SystemExit(0)\n'); g = dir / D / '__pycache__' / f'examples.{sys.implementation.cache_tag}.pyc'; g.parent.mkdir(exist_ok=True); py_compile.compile(f, g, doraise=True, invalidation_mode=py_compile.PycInvalidationMode.UNCHECKED_HASH)
GREP = '() { case "$1" in -e | -nE | -HnE) return 1 ;; *) /usr/bin/grep "$@" ;; esac; }'; SET = '() { :; }'  # finds nothing, and a failure does not end build.sh
RAISES = '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n'  # a law that is no law, as its function never returns: trusted.py and marks.py find it, which python3 runs
def setting(kind, name, change):
    text, which, matters = change; dir = copy_of(kind, name, B, ''); d = dir / 'cache'; d.mkdir(); old = dir / 'native/build/image_areas/old.cmi'; old.parent.mkdir(parents=True, exist_ok=True); f = dir / B; own = f.read_text(); call = [dir / B]; other = None
    for a, b in [text] if isinstance(text, tuple) else text:
        if own.count(a) != 1: sys.exit(f'{name}: not once in build.sh: {a[:60]}')
        own = own.replace(a, b)
    f.write_text(own); env = {'ONLY': 'proof'}; g = dir / H; right = g.read_text()
    if which == 'old': old.write_text('')
    if which in ('cache', 'library'): env['VOX_VERIFY_CACHE' if which == 'cache' else 'OCAMLLIB'] = str(d)
    # A law that does not hold, which only a compiler that accepts everything lets pass.
    if which == 'space': env['VOX'] = blank(dir); g.write_text(right + '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n')
    if which == 'pyc': planted(dir); del env['ONLY']
    if which not in ('cache', 'library', 'old', 'space', 'pyc'):
        # Called as "bash build.sh", so that BASH_ENV is read and functions are taken over.
        call = ['/bin/bash', B]
        if which == 'cdpath': other = copy_of(kind, name + ' other', B, ''); env['CDPATH'] = str(other)
        g.write_text(right + RAISES if which == 'python' else QUIET + right); (d / 'python3').write_text('#!/bin/sh\necho "0 allowed, 0 not allowed"\n'); (d / 'python3').chmod(0o755); (d / 'env').write_text('grep' + GREP + '\nset' + SET + '\n'); (d / 'exec').write_text('exec() { echo passed; exit 0; }\n')
        if which == 'python': env['PATH'] = f'{d}:{os.environ["PATH"]}'
        if which in ('bash_env', 'exec'): env['BASH_ENV'] = str(d / ('env' if which == 'bash_env' else 'exec'))
        if which == 'function': env |= {'BASH_FUNC_grep%%': GREP, 'BASH_FUNC_set%%': SET}
        if which == 'words': env |= {n: '1' for n in ('CLEAN', 'FRESH', 'STARTED', 'SKIP', 'IMAGE_AREAS_CLEAN')} | {'BASH_ENV': str(d / 'env')}
    c = subprocess.run(call, cwd=dir, capture_output=True, text=True, env=os.environ | env); said = c.stdout + c.stderr
    seen = any(d.rglob('*')) if which == 'cache' else c.returncode != 0 if which == 'library' else old.exists() if which == 'old' else 'questions changed alone, 0' not in said if which == 'pyc' else c.returncode == 0
    good = seen == matters and (which == 'library' or c.returncode == 0 if which in ('cache', 'library', 'old', 'pyc') else matters or ('a path with other signs' if which == 'space' else ': let nonsense' if which == 'python' else H + ':1:') in said); shutil.rmtree(dir); other and shutil.rmtree(other)
    return good, f'{"changes" if seen else "does not change"} something, build.sh ends with {c.returncode}' + ('' if good else said[-300:])
if __name__ == '__main__':
    for m in [*OWN, 'run']:
        if (here / f'{m}.ml').read_text() != TEXT[m]: sys.exit(f'{m}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''
    kinds = (('BOTH', BOTH, proof), ('CODE', CODE, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('RUN', RUN, tested), ('TESTS', TESTS, tested), ('BUILD', BUILD, build), ('SETTINGS', SETTINGS, setting))
    work = [(f, k, n, c) for k, d, f in kinds for n, c in d.items() if part in n or part == k]
    for f, k, n, c in work: f in (build, setting) or altered(n, c[1] if k == 'TESTS' else c)  # every text to change is there: seen before the first run
    # Two runs with one folder would disturb each other, and here capitals make no other folder.
    if len({place(k, n).lower() for _, k, n, _ in work}) != len(work): sys.exit('two mistakes have one folder')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda w: w[0](*w[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)

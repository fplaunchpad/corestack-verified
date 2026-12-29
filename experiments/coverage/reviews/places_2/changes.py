"""The 60 changes, written before breaks.py, README, build.sh, contract, words.py were opened.
python3 changes.py NUMBER FOLDER   applies change NUMBER to a copy of native/places in FOLDER.
A change is (number, kind, where, guess of what stops it, [(file, old, new)], input, wrong, right)."""
import sys, pathlib
C = []
def a(n, kind, where, guess, patches, inp='', wrong='', right=''): C.append((n, kind, where, guess, patches, inp, wrong, right))
# ---------------- a: program and first statement (the *_spec.ml that the code runs or follows)
a('a1','a','is_gap also form feed 12','names_laws',[('name_spec.ml','c = 10 || c = 13','c = 10 || c = 12 || c = 13')])
a('a2','a','letter A is not made small','names_laws',[('name_spec.ml','if 65 <= c','if 66 <= c')])
a('a3','a','shares rounded down','plain_shapes',[('shape_spec.ml','if Bigint.( <= ) d 0Z then M else N (nearest (Bigint.mul (Bigint.mul 1_000_000Z f.Area_spec.n) g.Area_spec.d) d)','if Bigint.( <= ) d 0Z then M else N (Bigint.div (Bigint.mul (Bigint.mul 1_000_000Z f.Area_spec.n) g.Area_spec.d) d)')])
a('a4','a','halves go down','plain_shapes',[('shape_spec.ml','Bigint.div (Bigint.add (Bigint.mul 2Z n) d) (Bigint.mul 2Z d)','Bigint.div (Bigint.sub (Bigint.add (Bigint.mul 2Z n) d) 1Z) (Bigint.mul 2Z d)')])
a('a5','a','least = 1000000 asks for more than all','tehsil_laws',[('tehsil_spec.ml','  Bigint.( <= ) (Bigint.mul (Bigint.mul least','  (if Bigint.equal least 1_000_000Z then Bigint.( < ) else Bigint.( <= )) (Bigint.mul (Bigint.mul least')])
a('a6','a','others without the number 10^9','site_laws',[('site_spec.ml','h.of_.number <> number && positive','h.of_.number <> number && h.of_.number < 1_000_000_000 && positive')])
a('a7','a','only the first part is looked at for a corner','site_laws',[('site_spec.ml','ring_corner p || has_corner later','ring_corner p')])
a('a8','a','first by number and not by place','site_laws',[('site_spec.ml','g.of_.first < h.of_.first','g.of_.number < h.of_.number')])
a('a9','a','village 1 is no number','within_laws',[('within_spec.ml','if v < 1 then 0 else v','if v < 2 then 0 else v')])
a('a10','a','in two villages counts from three on','within_laws',[('within_spec.ml','(match more with [] -> c.twice | _ :: _ -> Bigint.add 1Z c.twice)','(match more with [] -> c.twice | _ :: rest -> (match rest with [] -> c.twice | _ -> Bigint.add 1Z c.twice))')])
a('a11','a','a corner exactly in the middle is not below','middle/level_laws',[('middle_spec.ml','None -> if 2Z * height e <= twice then','None -> if 2Z * height e < twice then'),('middle_spec.ml','Some y -> if 2Z * height e <= twice && y','Some y -> if 2Z * height e < twice && y')])
a('a12','a','of equal pieces the last','middle_laws',[('middle_spec.ml','wide_above q * wide_below p < wide_above p * wide_below q','wide_above q * wide_below p <= wide_above p * wide_below q')])
a('a13','a','a piece without width counts','middle_laws',[('middle_spec.ml','None -> 0Z < wide_above p','None -> 0Z <= wide_above p')])
a('a14','a','of equal services the last','group_laws',[('group_spec.ml','if near then s.metres < d else d < s.metres','if near then s.metres <= d else d <= s.metres')])
a('a15','a','one missing class of six or more is let pass','group_laws',[('group_spec.ml','skip || Bigint.equal k n ->','skip || Bigint.equal k n || (Bigint.( < ) 5Z n && Bigint.equal (Bigint.add k 1Z) n) ->')])
a('a16','a','the guess is not tested','nearest_laws',[('nearest_spec.ml','if is_metres g m then m else search g 0Z (Sphere_spec.last_metre ())','if 0Z <= m && m <= Sphere_spec.last_metre () then m else search g 0Z (Sphere_spec.last_metre ())'),('nearest_code.ml','if is_metres_of g m then m else','if 0Z <= m && m <= Sphere_spec.last_metre () then m else')])
a('a17','a','the farthest distance 1 m less','nearest_laws',[('sphere_spec.ml','20_015_114Z','20_015_113Z')])
a('a18','a','class 0 in a group is taken','refusal_laws',[('refusal_spec.ml','rows_between 1 q.c h.rows','rows_between 0 q.c h.rows')])
a('a19','a','rings are not counted','refusal_laws',[('refusal_spec.ml','left_rings later (left r (less n))','left_rings later (left r n)')])
a('a20','a','a minus is not written','whole_laws',[('answer_spec.ml','then 45 :: digits (Bigint.neg v) rest','then digits (Bigint.neg v) rest')])
# ---------------- b: everywhere
B = lambda *x, **k: a(x[0], 'b', *x[1:], **k)
B('b1','a point at longitude 0 is in nothing','equations / examples',[
 ('shape_spec.ml','let[@def] inside (p : corner) (o : outline) : bool = Outline_spec','let[@def] inside (p : corner) (o : outline) : bool = p.x <> 0 && Outline_spec'),
 ('shape_code.ml','p.y < q.s || q.n <= p.y then begin ghost_ (beside_told q b.o p); false end else parts_of b.o p','p.y < q.s || q.n <= p.y then begin ghost_ (beside_told q b.o p); false end else p.x <> 0 && parts_of b.o p'),
 ('shapes_plain.ml','| l :: later -> odd (rings_with p l) || is_in p later','| l :: later -> (p.x <> 0 && odd (rings_with p l)) || is_in p later')])
B('b2','a ring of more than 5000 corners holds no point','nothing? (no example so long)',[
 ('shape_spec.ml','r :: later -> points r :: point_rings later','r :: later -> (if size r <= 5_000 then points r else []) :: point_rings later'),
 ('shape_code.ml','r :: later -> rings_of later p (ring_of r p odd)','r :: later -> ghost_ (points_def []; Outline_spec.in_ring_def [] (big p.x) (big p.y)); rings_of later p (if size r <= 5_000 then ring_of r p odd else odd)'),
 ('shapes_plain.ml','(if odd (how_many p r (ends r)) then 1Z else 0Z)','(if size r <= 5_000 && odd (how_many p r (ends r)) then 1Z else 0Z)')])
B('b3','a ring of more than 5000 corners has no area','nothing?',[
 ('shape_spec.ml','r :: later -> area_ring r :: area_part later','r :: later -> (if size r <= 5_000 then area_ring r else []) :: area_part later'),
 ('shapes_plain.ml','r :: later -> ring_at r :: rings_at later','r :: later -> (if size r <= 5_000 then ring_at r else []) :: rings_at later')])
B('b4','a half goes down for a point south of the equator or west of 0','runner_test random',[
 ('middle_spec.ml','N (nearest p.at 2Z)','N (if p.at < 0Z then 0Z - nearest (0Z - p.at) 2Z else nearest p.at 2Z)'),
 ('middle_plain.ml','near_to y p.twice 2Z &&','(if Bigint.( < ) p.twice 0Z then (match y with Shape_spec.M -> false | Shape_spec.N v -> is_nearest (Bigint.neg p.twice) 2Z (Bigint.neg v)) else near_to y p.twice 2Z) &&')])
B('b5','two watersheds that hold a position: the higher number','runner_test',[
 ('site_spec.ml','(not (larger h.much g.much) && g.of_.number < h.of_.number)','(not (larger h.much g.much) && (if g.much.Area_spec.n = g.much.Area_spec.d then h.of_.number < g.of_.number else g.of_.number < h.of_.number))'),
 ('site_plain.ml','then true else v < w && not','then true else (if (lies f l v).Area_spec.n = (lies f l v).Area_spec.d then w < v else v < w) && not')])
B('b6','others does not count the watershed 10^9','equations',[
 ('site_spec.ml','h.of_.number <> number && positive','h.of_.number <> number && h.of_.number < 1_000_000_000 && positive'),
 ('site_plain.ml','if w <> v && is_some','if w <> v && w < 1_000_000_000 && is_some')])
B('b7','a facility name of 1000 signs is blank','equations / runner_test',[
 ('within_spec.ml','r :: _ -> not (blank r)','r :: _ -> not (blank r) && (match r with None -> false | Some l -> size l < 1_000)'),
 ('within_plain.ml','if Names_plain.is_blank r then false else true','if Names_plain.is_blank r then false else (match r with None -> false | Some l -> size l < 1_000)')])
B('b8','vertical tab and form feed are gaps','equation of in_word',[
 ('name_spec.ml','c = 9 || c = 10 || c = 13','(9 <= c && c <= 13)'),
 ('names_plain.ml','(9 <= c && c <= 10) || c = 13','(9 <= c && c <= 13)')])
B('b9','letter Z is not made small','equation of low',[
 ('name_spec.ml','c <= 90','c <= 89'),('names_plain.ml','c < 91','c < 90')])
B('b10','an asked text of more than 500 signs is not found','equations',[
 ('name_spec.ml','Some b -> same_letters (clean a) (clean b)','Some b -> size a <= 500 && same_letters (clean a) (clean b)'),
 ('names_plain.ml','let[@def] in_word','open Form_spec\nlet[@def] in_word'),
 ('names_plain.ml','Some b -> same_words (words a) (words b)','Some b -> size a <= 500 && same_words (words a) (words b)')])
B('b11','least = 1000000 asks for more than all','examples?',[
 ('tehsil_spec.ml','  Bigint.( <= ) (Bigint.mul (Bigint.mul least','  (not (Bigint.equal least 1_000_000Z)) && Bigint.( <= ) (Bigint.mul (Bigint.mul least'),
 ('tehsil_plain.ml','is_some s && Bigint','is_some s && not (Bigint.equal (big q.b) 1_000_000Z) && Bigint')])
B('b12','an outline inside another does not touch it when its first corner is not looked at (second direction left out)','examples / equation',[
 ('shape_spec.ml','some_meet l m || some_inside l r || some_inside m o','some_meet l m || some_inside l r'),
 ('shape_code.ml','some_meet_of l b m || some_inside_of l r || some_inside_of m o end','some_meet_of l b m || some_inside_of l r end'),
 ('shapes_plain.ml','some_corner_in (sides r) o || some_corner_in (sides o) r ||','some_corner_in (sides o) r ||')])
B('b13','last digit of pi changed (1 to 2)','Lean',[('sphere_spec.ml','028_841_971Z','028_841_972Z')])
B('b14','radius 0.1 m less','Lean / example 8.7',[('sphere_spec.ml','/ 63_710_088Z','/ 63_710_087Z')])
B('b15','the doubt is 10^50 in place of 10^41: more given up','Lean',[('sphere_spec.ml','let[@def] doubt (u : unit) = 100_000_000_000_000_000_000_000_000_000_000_000_000_000Z','let[@def] doubt (u : unit) = 100_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000_000Z')])
B('b16','class 1000 is never found','equations',[
 ('nearest_spec.ml','At p, Some n when Stdlib.( = ) n k ->','At p, Some n when Stdlib.( && ) (Stdlib.( = ) n k) (Stdlib.( < ) n 1_000) ->'),
 ('nearest_code.ml','if I.( = ) c.class_ k then','if Stdlib.( && ) (I.( = ) c.class_ k) (I.( < ) k 1_000) then'),
 ('nearest_plain.ml','At p -> if has k h then Some p','At p -> if has k h && k < 1_000 then Some p')])
B('b17','a distance of 0 m is taken as unknown','examples?',[
 ('group_spec.ml','if k = 1 then h.number else known','if k = 1 then (match h.number with None -> None | Some d -> if d = 0 then None else Some d) else known'),
 ('group_plain.ml','then distance (k - 1) later else h.number','then distance (k - 1) later else (match h.number with None -> None | Some d -> if d = 0 then None else Some d)')])
B('b18','from 1,000,001 lines on Size','runner_test?',[
 ('refusal_spec.ml','within q.one 10_000_000 && within q.two 10_000_000','within q.one 10_000_000 && within q.two 1_000_000'),
 ('refusal_code.ml','within q.one 10_000_000 && within q.two 10_000_000','within q.one 10_000_000 && within q.two 1_000_000'),
 ('refusal_plain.ml','Bigint.( < ) 10_000_000Z (count_of q.two)','Bigint.( < ) 1_000_000Z (count_of q.two)')])
B('b19','latitude -60 is out of range','examples / equation',[
 ('refusal_spec.ml','-60_000_000_000_000_000 <= p.y','-60_000_000_000_000_000 < p.y'),
 ('refusal_plain.ml','beyond (-60_000_000_000_000_000) p.y','beyond (-59_999_999_999_999_999) p.y')])
B('b20','parts after the 1000th have no point for a village','nothing?',[
 ('middle_spec.ml','  | p :: later ->\n    let l = part_edges p [] in\n    widest_of later (match level l with None -> so_far','  | p :: later ->\n    let l = part_edges p [] in\n    widest_of later (match (if Stdlib.( < ) (size later) 1_000 then level l else None) with None -> so_far'),
 ('middle_plain.ml','in of_parts (match level l with','in of_parts (match (if size later < 1_000 then level l else None) with')])
# ---------------- code alone
K = lambda *x, **k: a(x[0], 'code', *x[1:], **k)
K('c1','numbers from 2^62 to 2^62+2^56 read wrongly','proof',[('read_code.ml','if 64 <= top && top < 128 then largest','if 65 <= top && top < 128 then largest')])
K('c2','each count below 0 of a row is M','proof',[('read_code.ml','if n = -1 then Got (None','if n < 0 then Got (None')])
K('c3','southern side of a box','proof',[('shape_code.ml','s = (if p.y < b.s then p.y else b.s)','s = (if b.s < p.y then p.y else b.s)')])
K('c4','a point one unit from the east side of a box is out','proof',[('shape_code.ml','if p.x < q.w || q.e <= p.x','if p.x < q.w || q.e - 1 <= p.x')])
K('c5','an edge counts when one end is east','proof',[('shape_code.ml','p.x < a.x && p.x < b.x then true','(p.x < a.x || p.x < b.x) then true')])
K('c6','boxes that touch are far','proof',[('shape_code.ml','(b.e < p.x && b.e < q.x)','(b.e <= p.x && b.e <= q.x)')])
K('c7','an outline around the other does not touch','proof',[('shape_code.ml','some_inside_of l r || some_inside_of m o','some_inside_of l r')])
K('c8','a point on the east side of the box does not touch','proof',[('shape_code.ml','if p.x < b.w || b.e < p.x || p.y','if p.x < b.w || b.e <= p.x || p.y')])
K('c9','an overlap of one unit is nothing','proof',[('shape_code.ml','if a.e <= b.w ||','if a.e - 1 <= b.w ||')])
K('c10','of equal numbers the second list first','proof',[('region_code.ml','if g.v <= h.v then g ::','if g.v < h.v then g ::')])
K('c11','from 2000000 lines on the rest is lost','proof',[('region_code.ml','if n <= 1_000_000_000_000 then n else 0','if n <= 2_000_000 then n else 2_000_000'),('region_code.ml','  | _ :: _ -> regions l\n','  | _ :: _ -> grouped h.first_\n')])
K('c12','numbers from 2^39 on are not remembered','proof',[('seen_code.ml','(if v < 0 then s.tree else','(if v < 0 || 549_755_813_888 <= v then s.tree else')])
K('c13','regions that only share are dropped with first','proof',[('site_code.ml','if can || positive much then','if can then')])
K('c14','once in the land without a number no village is added','proof',[('within_code.ml','if 1 <= k.n then { r with','if 1 <= k.n && not r.loose then { r with')])
K('c15','the guess of a quotient is tested from below only','proof',[('sphere_code.ml','if low <= p && p < low + d then','if low <= p then')])
K('c16','far is seen from numbers that were not tested','proof',[('nearest_code.ml','let f = p.good && q.good &&','let f = q.good &&')])
K('c17','the reach is not tested','proof',[('nearest_code.ml','if I.( <= ) 0 r && limit <= e * e then','if I.( <= ) 0 r then')])
K('c18','sure with one doubt','proof',[('nearest_code.ml','g + 2Z * Sphere_spec.doubt () <= s','g + Sphere_spec.doubt () <= s')])
K('c19','classes twice are looked for in the first group only','proof',[('refusal_code.ml','rows_of h.rows && lines_of later','rows_of h.rows')])
K('c20','from line 1,000,001 on nothing is written','runner_test or hash',[('run.ml','in List.iter (fun c -> List.iter (fun c -> Buffer.add_char b (Char.chr c)) (Program.line c)) l; b','in List.iteri (fun i c -> if i < 1_000_000 then List.iter (fun c -> Buffer.add_char b (Char.chr c)) (Program.line c)) l; b')])
def apply(n, folder):
    c = next(c for c in C if c[0] == n)
    for f, old, new in c[4]:
        p = pathlib.Path(folder)/f; t = p.read_text(); assert t.count(old) == 1, (n, f, old, t.count(old)); p.write_text(t.replace(old, new))
if __name__ == '__main__':
    if sys.argv[1] == 'check':
        import shutil, tempfile
        for c in C:
            with tempfile.TemporaryDirectory() as d:
                shutil.copytree(sys.argv[2], d, dirs_exist_ok=True)
                try: apply(c[0], d)
                except AssertionError as e: print(e)
    else: apply(sys.argv[1], sys.argv[2])

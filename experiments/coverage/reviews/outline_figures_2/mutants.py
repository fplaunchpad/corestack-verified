"""Stands with one.py and more_laws.ml in native/rev_tools of a copy in which build.sh of native/outline_figures has run.
mutants.py [NUMBER ...]: changes made alike in the definition, in the second statement and in the proofs, compiled in a copy of the build, with the laws for a reader as they stand and,
behind them, those of more_laws.ml. words.ml and older.ml of build.sh follow the text of each definition, so they are changed too and are left out here. TRUST in a change names files whose proofs were
not written anew: they are taken on trust, and what counts is whether a law behind them is refused."""
import os, pathlib, shutil, subprocess, sys, concurrent.futures as cf
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / 'outline_figures')); sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import one
V = one.V; built = one.built; own = V / 'outline_figures'
ORDER = (own / 'order.txt').read_text().split(); NAMES = [(l.split('/')[-1] if ':' not in l else None) for l in ORDER]
FILES = [n for l, n in zip(ORDER, NAMES) if n and ('/' not in l or l.startswith('watershed_texts/'))]
START = FILES[FILES.index('towns_spec'):]
AP = '(* APPEND *)'
def T(f, *p): return {f: list(p)}
def J(*d):
    r = {}
    for x in d:
        for k, v in x.items(): r.setdefault(k, []).extend(v)
    return r
# ---- a cap on the outer ring in the sums of a region
FOUR = '''let (four_corners @ total) (w : t) (s : t) (e : t) (n : t) : {u : unit | let r = rectangle w s e n in WHAT} =
  let r = rectangle w s e n in rectangle_def w s e n;
  let a = { Area_spec.x = w; y = s } in let b = { Area_spec.x = e; y = s } in let c = { Area_spec.x = e; y = n } in let d = { Area_spec.x = w; y = n } in let r0 : ring = [] in let r1 = d :: r0 in let r2 = c :: r1 in let r3 = b :: r2 in
  let _ : {u : unit | r === a :: r3} = () in many_def r; many_def r3; many_def r2; many_def r1; many_def r0; HOW
'''
SEEN = '''let[@def] outer_seen (p : part) : part = match p with [] -> [] | r :: s -> (if CAP < many r then [] else r) :: s
let[@def] rec seen (o : outline) : outline = match o with [] -> [] | p :: s -> outer_seen p :: seen s
'''.replace('CAP', '2_000_000Z')
SUMS_LEMMAS = '''let rec (seen_joined @ total) (o : outline) (l : outline) : {u : unit | seen (joined o l) === joined (seen o) (seen l)} =
  joined_def o l; seen_def o; seen_def (joined o l); joined_def (seen o) (seen l); match o with [] -> () | _ :: r -> seen_joined r l
let rec (seen_fits @ total) (o : outline) : {u : unit | not (land_fits o) || land_fits (seen o)} =
  seen_def o; land_fits_def o; land_fits_def (seen o); match o with [] -> () | p :: r -> seen_fits r; outer_seen_def p; part_fits_def p; part_fits_def (outer_seen p); ring_fits_def []; (match p with [] -> () | _ :: _ -> ())
'''
ANSWER_LEMMAS = '''let rec (seen_with_part @ total) (i : t) (p : part) (o : outline) :
    {u : unit | match with_part i p o, with_part i (outer_seen p) (seen o) with None, None -> true | Some m, Some n -> seen m === n | _ -> false} =
  with_part_def i p o; with_part_def i (outer_seen p) (seen o); seen_def o; if i = 1Z then seen_def (p :: o)
  else match o with [] -> () | q :: r -> seen_with_part (i - 1Z) p r; (match with_part (i - 1Z) p r with None -> () | Some m -> seen_def (q :: m))
let (outer_with_ring @ total) (i : {i : t | 1Z < i}) (h : ring) (p : part) :
    {u : unit | match with_ring i h p, with_ring i h (outer_seen p) with None, None -> true | Some m, Some n -> outer_seen m === n | _ -> false} =
  with_ring_def i h p; with_ring_def i h (outer_seen p); outer_seen_def p; match p with [] -> () | r :: s -> (match with_ring (i - 1Z) h s with None -> () | Some m -> outer_seen_def (r :: m))
let rec (seen_with_hole @ total) (j : t) (i : t) (h : ring) (o : outline) :
    {u : unit | match with_hole j i h o, with_hole j i h (seen o) with None, None -> true | Some m, Some n -> seen m === n | _ -> false} =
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
OUTER_SUM = J(
 T('towns_spec', ('(* The exact centre is X / 3A', SEEN + '(* The exact centre is X / 3A'), ('Body_spec.zone_land (all_parts q.region)', 'Body_spec.zone_land (seen (all_parts q.region))')),
 T('towns_plain', ('land_total axis (land_of o)', 'land_total axis (land_of (seen o))')),
 T('towns_laws', ('let rec (total_is @ total)', SUMS_LEMMAS + 'let rec (total_is @ total)'), ('land_total axis (land_of (all_parts l))}', 'land_total axis (land_of (seen (all_parts l)))}'),
   ('match l with [] -> land_of_def []; land_total_def axis [] | o :: r -> total_is axis r; total_joined axis o (all_parts r)', 'match l with [] -> seen_def []; land_of_def []; land_total_def axis [] | o :: r -> total_is axis r; seen_joined o (all_parts r); total_joined axis (seen o) (seen (all_parts r))'),
   ('(Body_spec.zone_land (all_parts q.region))\n', '(Body_spec.zone_land (seen (all_parts q.region)))\n'), ('let o = all_parts l in let s = sums_of q in sums_of_def q; region_fits_is l;', 'let o = seen (all_parts l) in let s = sums_of q in sums_of_def q; region_fits_is l; seen_fits (all_parts l);')),
 T('answer_laws', ('(* {1 How the parts are shared out}', ANSWER_LEMMAS.split('let rec (without_seen')[0] and '(* {1 How the parts are shared out}'),
   ('let rec (region_part @ total)', ANSWER_LEMMAS + 'let rec (region_part @ total)'),
   ('region_total_def axis []; region_total_def axis l;\n  match l with\n  | [] -> ()\n  | o :: r ->\n    if w = 1Z then begin part_adds axis i p o;', 'region_total_def axis []; region_total_def axis l; seen_def [ p ]; seen_def [];\n  match l with\n  | [] -> ()\n  | o :: r ->\n    if w = 1Z then begin part_adds axis i (outer_seen p) (seen o); seen_with_part i p o;'),
   ('if w = 1Z then begin hole_takes axis j i h o;', 'if w = 1Z then begin hole_takes axis j i h (seen o); seen_with_hole j i h o;'),
   ('ghost_ (same_told 0Z o m; same_told 1Z o m; same_told 2Z o m)', 'ghost_ (same_told 0Z o m; same_seen 0Z o m; same_seen 1Z o m; same_seen 2Z o m)'),
   ('let (rectangle_middle @ total)', FOUR.replace('WHAT', 'seen [ [ r ] ] === [ [ r ] ]').replace('HOW', 'seen_def [ [ r ] ]; seen_def []; outer_seen_def [ r ]') + 'let (rectangle_middle @ total)'), ('all_parts_def l; all_parts_def []; joined_def o []; joined_def [] [];', 'four_corners w s e n; all_parts_def l; all_parts_def []; joined_def o []; joined_def [] [];')))
# ---- a cap on the outer ring in the length
MOST = '''let rec (holes_most @ total) (kx : {k : t | scale k}) (ky : {k : t | scale k}) (b : {b : In_zones.Outline_spec.box | narrow_box b}) (p : {p : part | part_boxed b p}) :
    {u : unit | let w = holes_length kx ky p in 0Z <= w && w <= 400_000_000_000Z * part_size p} =
  holes_length_def kx ky p; part_boxed_def b p; part_size_def p;
  match p with [] -> () | r :: s -> holes_most kx ky b s; ring_length_def kx ky r; ring_boxed_def b r; many_def r; Land_laws.many_up r; (match r with [] -> () | a :: l -> way_most kx ky b a a l)
'''
def outer_length(cond, plain):
    return J(T('round_spec', ('let[@def] rec part_length (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> ring_length kx ky r + part_length kx ky s',
      f'let[@def] outer_ring (r : ring) : ring = {cond}\nlet[@def] rec holes_length (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> ring_length kx ky r + holes_length kx ky s\n'
      'let[@def] part_length (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> ring_length kx ky (outer_ring r) + holes_length kx ky s')),
     T('round_plain', ('let[@def] rec length_of_rings (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> length_of_rings kx ky s + length_around kx ky r',
      'let[@def] rec length_of_holes (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> length_of_holes kx ky s + length_around kx ky r\n'
      'let[@def] length_of_rings (kx : t) (ky : t) (p : part) : t = match p with [] -> 0Z | r :: s -> length_of_holes kx ky s + length_around kx ky (outer_ring r)')),
     T('round_laws', ('let rec (rings_are @ total)', 'let rec (holes_are @ total) (kx : t) (ky : t) (p : part) : {u : unit | holes_length kx ky p = length_of_holes kx ky p} =\n  holes_length_def kx ky p; length_of_holes_def kx ky p; match p with [] -> () | r :: s -> ring_is kx ky r; holes_are kx ky s\nlet (rings_are @ total)'),
      ('match p with [] -> () | r :: s -> ring_is kx ky r; rings_are kx ky s', 'match p with [] -> () | r :: s -> ring_is kx ky (outer_ring r); holes_are kx ky s'),
      ('let rec (part_most @ total) (kx', MOST + 'let (part_most @ total) (kx'), ('r :: s -> part_most kx ky b s; ring_length_def kx ky r; ring_boxed_def b r;', 'r :: s -> holes_most kx ky b s; outer_ring_def r; ring_length_def kx ky []; ring_length_def kx ky r; ring_boxed_def b r;')),
     T('length_laws', ('let rec (ring_length_adds @ total)', 'let rec (ring_length_adds @ total)'), ('Some m -> length_of_rings kx ky m = length_of_rings kx ky p + length_around kx ky h}', 'Some m -> length_of_holes kx ky m = length_of_holes kx ky p + length_around kx ky h}'),
      ('with_ring_def i h p; length_of_rings_def kx ky p; if i = 1Z then length_of_rings_def kx ky (h :: p)', 'with_ring_def i h p; length_of_holes_def kx ky p; if i = 1Z then length_of_holes_def kx ky (h :: p)'),
      ('Some m -> length_of_rings_def kx ky (r :: m))\nlet rec (part_length_adds', 'Some m -> length_of_holes_def kx ky (r :: m))\nlet rec (part_length_adds'),
      ('begin ring_length_adds kx ky i h p; match with_ring i h p with None -> () | Some q -> length_of_parts_def kx ky (q :: s) end',
       'begin with_ring_def i h p; length_of_rings_def kx ky p; match p with [] -> () | r :: l -> ring_length_adds kx ky (i - 1Z) h l; match with_ring (i - 1Z) h l with None -> () | Some m -> let q = r :: m in length_of_rings_def kx ky q; length_of_parts_def kx ky (q :: s) end')),
     T('readers', ('let rec (rings_not_below_0 @ total)', 'let rec (holes_not_below_0 @ total) (kx : t) (ky : t) (p : Land_spec.part) : {u : unit | 0Z <= Round_plain.length_of_holes kx ky p} =\n  Round_plain.length_of_holes_def kx ky p; match p with [] -> () | r :: s -> Length_laws.some_way kx ky r; holes_not_below_0 kx ky s\nlet (rings_not_below_0 @ total)'),
      ('r :: s -> Length_laws.some_way kx ky r; rings_not_below_0 kx ky s', 'r :: s -> Length_laws.some_way kx ky (Round_spec.outer_ring r); holes_not_below_0 kx ky s')))
CAP = outer_length('if 500_000Z < many r then [] else r', '')
PREM = lambda size: T('premises', ('(let o = square () in o :: region_of (Bigint.sub n 1Z)) in ghost_ (', '(let o = square () in ghost_ (long_square ()); o :: region_of (Bigint.sub n 1Z)) in ghost_ ('),
  ('(* A question of section 2 that is not refused', 'let (long_square @ total) (u : unit) : {u : unit | Towns_spec.long_land (square ()) = LAND} =\n  let a = { Area_spec.x = 0Z; y = 0Z } in let b = { Area_spec.x = 1Z; y = 0Z } in let d = { Area_spec.x = 1Z; y = 1Z } in let e = { Area_spec.x = 0Z; y = 1Z } in let l4 : Land_spec.ring = [] in let l3 = e :: l4 in let l2 = d :: l3 in let l1 = b :: l2 in let r = a :: l1 in let p = [ r ] in\n  Towns_spec.long_land_def [ p ]; Towns_spec.long_land_def []; Towns_spec.long_part_def p; Towns_spec.long_part_def []; Land_spec.many_def r; Land_spec.many_def l1; Land_spec.many_def l2; Land_spec.many_def l3; Land_spec.many_def l4\n(* A question of section 2 that is not refused'.replace('LAND', size)),
  ('{o : Land_spec.outline | Land_plain.things_of o = 6Z && not (Land_plain.some_far o)} =', '{o : Land_spec.outline | Land_plain.things_of o = 6Z && not (Land_plain.some_far o) && o === [ [ [ { Area_spec.x = 0Z; y = 0Z }; { Area_spec.x = 1Z; y = 0Z }; { Area_spec.x = 1Z; y = 1Z }; { Area_spec.x = 0Z; y = 1Z } ] ] ]} ='))
SEVEN = T('premises', ('Towns_plain.things_of_region l = Bigint.mul 6Z n', 'Towns_plain.things_of_region l = Bigint.mul 7Z n'))
# ---- a limit that hides in a word of the law
PLACE = lambda c: J(T('towns_spec', ('Some c -> is_place c)', f'Some c -> is_place c && not ({c}))')), T('towns_plain', ('Some c -> Land_plain.is_far c)', f'Some c -> Land_plain.is_far c || {c})')))
# an additive condition on the rings of an outline, which does not depend on how the parts are shared out
AWAY = '''let[@def] away (p : Area_spec.corner option) (l : Area_spec.corner option list) : bool =
  match l with [] -> false | q :: _ -> (match p, q with Some a, Some b -> a.Area_spec.x < 180_000_000_000_000_000Z && b.Area_spec.x < 180_000_000_000_000_000Z && -180_000_000_000_000_000Z < a.Area_spec.x && -180_000_000_000_000_000Z < b.Area_spec.x && (340_000_000_000_000_000Z < b.Area_spec.x - a.Area_spec.x || 340_000_000_000_000_000Z < a.Area_spec.x - b.Area_spec.x) | _ -> false)
'''
LONG = '''let[@def] rec long_part (p : part) : t = match p with [] -> 0Z | r :: s -> COUNT + long_part s
let[@def] rec long_land (o : outline) : t = match o with [] -> 0Z | p :: s -> long_part p + long_land s
'''
JOIN = '''let rec (long_joined @ total) (o : outline) (l : outline) : {u : unit | long_land (joined o l) = long_land o + long_land l} =
  joined_def o l; long_land_def o; long_land_def (joined o l); match o with [] -> () | _ :: r -> long_joined r l
'''
SAME = '''let rec (without_long @ total) (p : part) (o : outline) : {u : unit | match without p o with None -> true | Some m -> long_land o = long_land m + long_part p} @ ghost = ghost_ (
  without_def p o; long_land_def o; match o with [] -> () | q :: r -> without_long p r; (match without p r with None -> () | Some m -> long_land_def (q :: m)))
let rec (same_long_ @ total) (o : outline) (l : {l : outline | same_parts o l}) : {u : unit | long_land o = long_land l} @ ghost = ghost_ (
  same_parts_def o l; long_land_def o; long_land_def l; match o with [] -> () | p :: r -> without_long p l; (match without p l with None -> () | Some m -> same_long_ r m))
'''
SIZE = J(T('towns_spec', ('let[@def] rec region_size (l', LONG.replace('COUNT', '1Z') + 'let[@def] rec region_size (l'), ('o :: r -> land_size o + region_size r', 'o :: r -> land_size o + long_land o + region_size r')),
 T('towns_plain', ('things_of_region r + Land_plain.things_of o', 'things_of_region r + long_land o + Land_plain.things_of o')),
 T('answer_laws', ('let rec (size_joined @ total)', SAME + JOIN + 'let rec (size_joined @ total)'), ('{u : unit | region_size l = land_size (all_parts l)}', '{u : unit | region_size l = land_size (all_parts l) + long_land (all_parts l)}'),
   ('match l with [] -> land_size_def [] | o :: r -> region_size_is r; size_joined o (all_parts r)', 'match l with [] -> land_size_def []; long_land_def [] | o :: r -> region_size_is r; long_joined o (all_parts r); size_joined o (all_parts r)'),
   ('ghost_ (same_told 0Z o m;', 'ghost_ (same_long_ o m; same_told 0Z o m;')))
RANGE = J(T('towns_spec', ('let[@def] rec region_fits (l', LONG.replace('COUNT', '(if 2_000_000Z < many r then 1Z else 0Z)') + 'let[@def] rec region_fits (l'), ('o :: r -> land_fits o && region_fits r', 'o :: r -> land_fits o && long_land o = 0Z && region_fits r')),
 T('towns_plain', ('region_far r || Land_plain.some_far o', 'region_far r || 0Z < long_land o || Land_plain.some_far o')),
 T('towns_laws', ('let rec (region_fits_is @ total)', '''let rec (long_part_up @ total) (p : part) : {u : unit | 0Z <= long_part p} = long_part_def p; match p with [] -> () | _ :: s -> long_part_up s
let rec (long_up @ total) (o : outline) : {u : unit | 0Z <= long_land o} = long_land_def o; match o with [] -> () | p :: s -> long_part_up p; long_up s
''' + JOIN + 'let rec (region_fits_is @ total)'), ('region_fits l === land_fits (all_parts l) && region_fits l === not', 'region_fits l === (land_fits (all_parts l) && long_land (all_parts l) = 0Z) && region_fits l === not'),
   ('match l with [] -> land_fits_def [] | o :: r -> region_fits_is r; fits_joined', 'match l with [] -> land_fits_def []; long_land_def [] | o :: r -> region_fits_is r; long_up o; long_up (all_parts r); long_joined o (all_parts r); fits_joined')),
 T('answer_laws', ('let rec (size_joined @ total)', SAME + 'let rec (size_joined @ total)'), ('ghost_ (same_told 0Z o m;', 'ghost_ (same_long_ o m; same_told 0Z o m;'),
   ('let (rectangle_middle @ total)', FOUR.replace('WHAT', 'long_land [ [ r ] ] = 0Z').replace('HOW', 'long_land_def [ [ r ] ]; long_land_def []; long_part_def [ r ]; long_part_def []') + 'let (rectangle_middle @ total)'), ('region_fits_def l; region_fits_def [];', 'four_corners w s e n; region_fits_def l; region_fits_def [];')))
REF = lambda a, b: J(T('round_spec', ('else if 100_000_000Z < land_size q.rim then', f'else if 100_000_000Z < land_size q.rim || {a} then')), T('round_plain', ('= 100_000_000Z < Land_plain.things_of q.rim', f'= 100_000_000Z < Land_plain.things_of q.rim || {b}')))
LONGB = LONG.replace('COUNT', '(if 100_000Z < many r then 1Z else 0Z)')
CH = {
 'V01 295 an outer ring of more than 2,000,000 corners adds nothing (N01)': (OUTER_SUM, ()),
 'V02 309 an outer ring of more than 500,000 corners has no length (N04)': (CAP, ()),
 'V03 309 an outer ring of 6 corners or more, given with its first corner again, has no length (N05)': (outer_length('match r with a :: b :: c :: d :: e :: f :: s -> if closes a (f :: s) then [] else r | _ -> r', ''), ()),
 'V04 295 a ring of more than 2,000,000 corners is out of range (N06)': (J(RANGE, PREM('0Z')), ()),
 'V05 295 each ring counts twice for the size (N07)': (J(SIZE, PREM('1Z'), SEVEN), ()),
 'V06 295 a place at 0.5 degrees west and north of 59 degrees is out of range': (PLACE('(c.Area_spec.x = -500_000_000_000_000Z && 59_000_000_000_000_000Z < c.Area_spec.y)'), ()),
 'V19 295 two neighbouring places more than 340 degrees apart, none at 180, are out of range': (J(T('towns_spec', ('let[@def] rec places_fit', AWAY + 'let[@def] rec places_fit'), ('Some c -> is_place c) && places_fit r', 'Some c -> is_place c) && not (away p r) && places_fit r')),
    T('towns_plain', ('some_place_far r || (match p', 'some_place_far r || away p r || (match p')), T('premises', ('Towns_plain.some_place_far_def l); l', 'Towns_plain.some_place_far_def l; match l with [] -> () | p :: r -> Towns_spec.away_def p r; (match r with [] -> () | _ :: _ -> ())); l'), ('{l : Area_spec.corner option list | Towns_plain.places_in l = n &&', '{l : Area_spec.corner option list | (match l with [] -> true | q :: _ -> q === p) && Towns_plain.places_in l = n &&'))), ()),
 'V07 295 a blank place counts twice for the size (N11)': (J(T('towns_spec', ('let[@def] rec region_size (l', 'let[@def] rec with_blanks (l : Area_spec.corner option list) : t = match l with [] -> 0Z | p :: r -> (match p with None -> 2Z | Some _ -> 1Z) + with_blanks r\nlet[@def] rec region_size (l'), ('1_000_000Z < many q.places', '1_000_000Z < with_blanks q.places')),
    T('towns_plain', ('1_000_000Z < places_in q.places', '1_000_000Z < with_blanks q.places'))), ()),
 'V08 295 a watershed without a part counts twice for the size (N12)': (J(T('towns_spec', ('let[@def] rec region_size (l', 'let[@def] rec with_empty (l : outline list) : t = match l with [] -> 0Z | o :: r -> (match o with [] -> 2Z | _ :: _ -> 1Z) + with_empty r\nlet[@def] rec region_size (l'), ('not (in_ 1Z (many q.region) 1_000_000Z)', 'not (in_ 1Z (many q.region) 1_000_000Z) || 1_000_001Z < with_empty q.region')),
    T('towns_plain', ('outside 1Z (watersheds_in q.region) 1_000_000Z', 'outside 1Z (watersheds_in q.region) 1_000_000Z || 1_000_001Z < with_empty q.region'))), ('answer_laws',)),
 'V09 309 with drawn a ring of more than 100,000 corners is refused (N18)': (J(T('round_spec', ('let[@def] stored_fits', LONGB + 'let[@def] stored_fits')), REF('q.area = 1Z && 0Z < long_land q.rim', 'q.area = 1Z && 0Z < long_land q.rim')), ()),
 'V10 309 a stored area of 1 to 9 beside seven parts is no answer (N19)': (J(T('round_spec', ('else q.stored\n', 'else if many q.rim = 7Z then (match q.stored with Some v when v < 10Z -> Some 0Z | w -> w) else q.stored\n')), T('round_plain', ('Some v, Some w -> v = w |', 'Some v, Some w -> v = (if many q.rim = 7Z && w < 10Z then 0Z else w) |'))), ('round_laws', 'length_laws', 'round_code')),
 'V11 309 an edge is 300 km at most (N22)': (J(T('round_spec', ('= In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b)', '= let l = In_streams.Stream_spec.length_of kx ky (point_of a) (point_of b) in if 300_000_000_000Z < l then 300_000_000_000Z else l')), T('round_plain', ('  In_streams.Stream_spec.length_of kx ky { In_streams.Region_spec.x = a.Area_spec.x; y = a.Area_spec.y } { In_streams.Region_spec.x = b.Area_spec.x; y = b.Area_spec.y }', '  let l = In_streams.Stream_spec.length_of kx ky { In_streams.Region_spec.x = a.Area_spec.x; y = a.Area_spec.y } { In_streams.Region_spec.x = b.Area_spec.x; y = b.Area_spec.y } in if 300_000_000_000Z < l then 300_000_000_000Z else l'))), ('round_laws', 'length_laws')),
 'V12 309 an outline at 59.9 degrees or more has no scales (N23)': (J(T('round_spec', ('with None -> 14Z | Some _ -> 0Z', 'with None -> 14Z | Some k -> if 59_900_000_000Z < k.Body_spec.north then 14Z else 0Z')), T('round_plain', ('= not (Body_plain.has_scales (Handed.land_of q.rim))', '= not (Body_plain.has_scales (Handed.land_of q.rim)) || 59_900_000_000Z < Body_plain.middle (Handed.land_of q.rim) 2Z'))), ('round_laws', 'length_laws')),
 'V13 309 the drawn area is 10^15 at most (N21)': (J(T('round_spec', ('Some f -> Areas_spec.nearest f', 'Some f -> let v = Areas_spec.nearest f in if 1_000_000_000_000_000Z < v then 1_000_000_000_000_000Z else v')), T('round_plain', ('Some v -> is_nearest f.Area_spec.n f.Area_spec.d v', 'Some v -> let w = Areas_spec.nearest f in v = (if 1_000_000_000_000_000Z < w then 1_000_000_000_000_000Z else w)')),
    T('round_code', ('Areas_spec.nearest (Areas_spec.fit (Quick_area.quick_area Area_spec.Steps (Areas_spec.units ()) o))', 'let v = Areas_spec.nearest (Areas_spec.fit (Quick_area.quick_area Area_spec.Steps (Areas_spec.units ()) o)) in if 1_000_000_000_000_000Z < v then 1_000_000_000_000_000Z else v'))), ('round_laws', 'length_laws')),
 'V14 309 the 301st hole and those behind it have no length (N24)': (J(T('round_spec', ('let[@def] rec part_length (kx : t) (ky : t) (p : part) : t =', 'let[@def] rec first_rings (n : t) (p : part) : part = match p with [] -> [] | r :: s -> if n <= 0Z then [] else r :: first_rings (n - 1Z) s\nlet[@def] rec part_length (kx : t) (ky : t) (p : part) : t ='), ('p :: s -> part_length kx ky p +', 'p :: s -> part_length kx ky (first_rings 301Z p) +')), T('round_plain', ('length_of_parts kx ky s + length_of_rings kx ky p', 'length_of_parts kx ky s + length_of_rings kx ky (first_rings 301Z p)'))), ('round_laws',)),
 'V15 309 a part without a ring has the length 1 (N25)': (J(T('round_spec', ('(p : part) : t = match p with [] -> 0Z | r :: s -> ring_length kx ky r + part_length kx ky s', '(p : part) : t = match p with [] -> 1Z | r :: s -> ring_length kx ky r + part_length kx ky s')), T('round_plain', ('(p : part) : t = match p with [] -> 0Z | r :: s -> length_of_rings', '(p : part) : t = match p with [] -> 1Z | r :: s -> length_of_rings'))), ('round_laws',)),
 'V16 295 the places behind the 100,000th are blank (N13)': (J(T('towns_spec', ('let[@def] towns_answer', 'let[@def] rec first_places (n : t) (l : Area_spec.corner option list) : Area_spec.corner option list = match l with [] -> [] | p :: r -> (if n <= 0Z then None else p) :: first_places (n - 1Z) r\nlet[@def] towns_answer'), ('sides_out q.axis s q.places', 'sides_out q.axis s (first_places 100_000Z q.places)')), T('towns_plain', ('sides_told q q.places a', 'sides_told q (first_places 100_000Z q.places) a'))), ('towns_laws',)),
 'V17 309 the area is 7 when the sum has no denominator above 0': (J(T('round_spec', ('Some f -> Areas_spec.nearest f', 'Some f -> let g = Area_spec.area Area_spec.Steps (Areas_spec.units ()) o in if g.Area_spec.d <= 0Z || g.Area_spec.n < 0Z then 7Z else Areas_spec.nearest f')),
    T('round_plain', ('Some v -> is_nearest f.Area_spec.n f.Area_spec.d v', 'Some v -> let g = Area_spec.area Area_spec.Steps (Areas_plain.hundredth ()) q.rim in if g.Area_spec.d <= 0Z || g.Area_spec.n < 0Z then v = 7Z else is_nearest f.Area_spec.n f.Area_spec.d v'))), ('round_laws', 'round_code')),
}
CLOSES = 'let[@def] rec closes (a : Area_spec.corner) (l : ring) : bool = match l with [] -> false | b :: s -> (match s with [] -> a.Area_spec.x = b.Area_spec.x && a.Area_spec.y = b.Area_spec.y | _ :: _ -> closes a s)\n'
def run(item):
    name, (ch, trust) = item; dir = pathlib.Path('/tmp') / name.split()[0]; shutil.rmtree(dir, ignore_errors=True); shutil.copytree(built, dir, ignore=shutil.ignore_patterns('breaks')); said = []
    for f, pairs in ch.items():
        p = dir / f'{f}.ml'; t = p.read_text()
        for a, b in pairs:
            if t.count(a) != 1: return name, [f'NOT ONCE {t.count(a)} in {f}: {a[:70]}']
            t = t.replace(a, b)
        if 'closes a' in t and f == 'round_spec': t = t.replace('let[@def] outer_ring', CLOSES + 'let[@def] outer_ring')
        p.write_text(t)
    first = min(START.index(f) for f in ch if f in START); shutil.copy2(V / 'rev_tools/more_laws.ml', dir)
    for f in START[first:]:
        code, err, _ = one.compile_(dir, f'{f}.ml', f in trust)
        if code: said.append(f'{f}: {" ".join(err.split())[:420]}'); code, err, _ = one.compile_(dir, f'{f}.ml', True)
        if code: said.append(f'{f} does not compile: {err[:700]}'); break
    else:
        for f in ('readers', 'more_laws', 'premises', 'contract'):
            code, err, took = one.compile_(dir, f'{f}.ml'); said.append(f'{f}: {"passes" if not code else " ".join(err.split())[:420]}')
            if code and f == 'readers':   # the laws one by one
                text = (dir / 'readers.ml').read_text(); laws = text.split('\nlet '); bad = []; good = laws[:1]
                for l in laws[1:]:
                    (dir / 'try_.ml').write_text('\nlet '.join(good + [l])); c, e, _ = one.compile_(dir, 'try_.ml', False)
                    if c: bad.append(l.split(' @')[0].strip('(').replace('rec (', '') + (' COUNTEREXAMPLE' if 'counterexample' in e else ' ' + ' '.join(e.split())[-160:]))
                    else: good.append(l)
                said.append(f'laws of readers.ml that fail: {bad}')
    shutil.rmtree(dir); return name, said
if __name__ == '__main__':
    items = [i for i in CH.items() if not sys.argv[1:] or i[0].split()[0] in sys.argv[1:]]
    with cf.ThreadPoolExecutor(5) as ex:
        for f in cf.as_completed([ex.submit(run, i) for i in items]):
            n, s = f.result(); print('\n' + n); [print('   ', x) for x in s]; sys.stdout.flush()

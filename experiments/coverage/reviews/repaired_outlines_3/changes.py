"""The changes of this review. ALIKE: in the definition, the second statement and the words alike. CODE: in the check alone. WALK: in the way the parts are found."""
rw, sw, pc, tc, rs, rc, pp, pw, ps, qs, ix, wl, gl, fl, sl, rp, sm = 'row_check sweep_check part_check touch_check round_spec ring_check part_plain part_walk part_spec question_spec index written_laws given_laws first_laws reply_laws rule_plain sum_laws'.split()
GIVEN = 'Not_found -> None | Parts l -> Some (given_parts l)'
HEAD = '(* The parts as they are given out, or None when they are not found. *)'
def after(text, call='altered (given_parts l)'):
    """What is given out is changed behind the check."""
    return [(ps, HEAD, text + '\n' + HEAD), (ps, GIVEN, f'Not_found -> None | Parts l -> Some ({call})')]
BACK = '''let[@def] rec back_on (l : Part_plain.part_) (m : Part_plain.part_) : Part_plain.part_ = match l with [] -> m | r :: rest -> back_on rest (r :: m)
'''
EACH = 'let[@def] rec altered (l : Part_plain.part_ list) : Part_plain.part_ list = match l with [] -> [] | p :: rest -> one_altered p :: altered rest'
ALIKE = {
 # condition 5
 'a01 an edge is the same the other way round': [(pp, 'Touch_check.same_spot a.from_ b.from_ && Touch_check.same_spot a.to_ b.to_', '(Touch_check.same_spot a.from_ b.from_ && Touch_check.same_spot a.to_ b.to_) || (Touch_check.same_spot a.from_ b.to_ && Touch_check.same_spot a.to_ b.from_)'), (ps, 'Touch_check.same_spot a.from_ b.from_ && Touch_check.same_spot a.to_ b.to_', '(Touch_check.same_spot a.from_ b.from_ && Touch_check.same_spot a.to_ b.to_) || (Touch_check.same_spot a.from_ b.to_ && Touch_check.same_spot a.to_ b.from_)')],
 'a02 a fraction is the same by its value': [(tc, 'a.Area_spec.n = b.Area_spec.n && a.Area_spec.d = b.Area_spec.d', 'a.Area_spec.n * b.Area_spec.d = b.Area_spec.n * a.Area_spec.d')],
 'a03 the edges of the outer rings alone': [(pp, 'often x (Round_spec.round r) + often_in_part x rest', 'often x (Round_spec.round r) + 0Z * often_in_part x rest'), (ps, 'r :: rest -> arrows_and (arrows_of r.Part_check.pieces) (of_rings rest more)', '_ :: rest -> of_rings rest more')],
 'a04 an edge counts once however often it stands': [(pp, 'often x rest + (if same_edge a x then 1Z else 0Z)', '(if same_edge a x then 1Z else often x rest)')],
 'a05 a ring is not closed': [(rs, '[ { from_ = p; to_ = first } ]', '[]')],
 # condition 6
 'a06 corners on the equator are at no place': [(wl, 'a.px.Area_spec.n * b.px.Area_spec.d = b.px.Area_spec.n * a.px.Area_spec.d\nlet (in_order', 'a.px.Area_spec.n * b.px.Area_spec.d = b.px.Area_spec.n * a.px.Area_spec.d && a.py.Area_spec.n <> 0Z\nlet (in_order'), (tc, 'frac_eq p.px q.px && frac_eq p.py q.py\n', 'frac_eq p.px q.px && frac_eq p.py q.py && p.py.Area_spec.n <> 0Z\n')],
 # condition 7
 'a07 the turns of a ring without their sign': [(pp, ': t = turns_at (Round_spec.round r) w', ': t = let n = turns_at (Round_spec.round r) w in if n < 0Z then 0Z - n else n')],
 'a08 the turns of a ring as odd or even': [(pp, ': t = turns_at (Round_spec.round r) w', ': t = turns_at (Round_spec.round r) w mod 2Z')],
 'a09 the turns of a ring with the other sign': [(pp, ': t = turns_at (Round_spec.round r) w', ': t = 0Z - turns_at (Round_spec.round r) w')],
 # condition 8
 'a10 a point in a hole is in the part': [(pp, 'goes_round_it r w <> 0Z && none_round holes w', 'goes_round_it r w <> 0Z && (none_round holes w || true)'), (pc, 'ring_at p.outer w <> 0Z && no_hole_at p.holes w', 'ring_at p.outer w <> 0Z && (no_hole_at p.holes w || true)')],
 'a11 only the first hole takes points away': [(pp, 'goes_round_it r w = 0Z && none_round rest w', 'goes_round_it r w = 0Z && (none_round rest w || true)')],
 'a12 only the last part has points': [(sm, 'p :: rest -> is_in_part p w || in_some_part rest w', 'p :: rest -> (match rest with [] -> is_in_part p w | _ :: _ -> in_some_part rest w)')],
 # condition 9
 'a13 the order of the rings is that of the answer': [(gl, '| Some f -> place_at f.Part_walk.places j', '| Some _ -> j')],
 'a14 all rings have one place in the order': [(gl, '| Some f -> place_at f.Part_walk.places j', '| Some _ -> 0Z')],
 # the order
 'a15 by the longitude and then by the latitude': [(wl, 'let[@def] by_place (a : point) (b : point) : bool =', 'let[@def] by_place_ (a : point) (b : point) : bool ='), (wl, 'let[@def] at_one_place', 'let[@def] by_place (a : point) (b : point) : bool = a.px.Area_spec.n * b.px.Area_spec.d < b.px.Area_spec.n * a.px.Area_spec.d || a.px.Area_spec.n * b.px.Area_spec.d = b.px.Area_spec.n * a.px.Area_spec.d && a.py.Area_spec.n * b.py.Area_spec.d <= b.py.Area_spec.n * a.py.Area_spec.d\nlet[@def] at_one_place'),
    (pp, 'is_less p.py q.py || (not (is_less q.py p.py) && is_less p.px q.px)', 'is_less p.px q.px || (not (is_less q.px p.px) && is_less p.py q.py)')],
 'a16 a ring begins with its second corner': after('let[@def] rec at_end (p : point) (r : Part_plain.ring_) : Part_plain.ring_ = match r with [] -> [ p ] | q :: rest -> q :: at_end p rest\nlet[@def] rec one_altered (p : Part_plain.part_) : Part_plain.part_ = match p with [] -> [] | r :: rest -> (match r with [] -> [] | c :: s -> at_end c s) :: one_altered rest\n' + EACH),
 'a17 the holes from the last to the first': after(BACK + 'let[@def] one_altered (p : Part_plain.part_) : Part_plain.part_ = match p with [] -> [] | r :: holes -> r :: back_on holes []\n' + EACH),
 'a18 the parts from the last to the first': after('let[@def] rec altered (l : Part_plain.part_ list) (m : Part_plain.part_ list) : Part_plain.part_ list = match l with [] -> m | p :: rest -> altered rest (p :: m)', 'altered (given_parts l) []'),
 'a19 a hole is given out as a part': after('let[@def] rec alone (p : Part_plain.part_) (more : Part_plain.part_ list) : Part_plain.part_ list = match p with [] -> more | r :: rest -> [ r ] :: alone rest more\nlet[@def] rec altered (l : Part_plain.part_ list) : Part_plain.part_ list = match l with [] -> [] | p :: rest -> alone p (altered rest)'),
 'a20 the outer ring stands last': after(BACK + 'let[@def] one_altered (p : Part_plain.part_) : Part_plain.part_ = back_on p []\n' + EACH),
 'a21 the third hole and those behind it are left out': after('let[@def] one_altered (p : Part_plain.part_) : Part_plain.part_ = match p with a :: b :: c :: _ :: _ -> [ a; b; c ] | _ -> p\n' + EACH),
 'a22 a ring stands twice': after('let[@def] one_altered (p : Part_plain.part_) : Part_plain.part_ = match p with a :: b :: rest -> a :: b :: b :: rest | _ -> p\n' + EACH),
 'a23 the third part and those behind it are left out': after('let[@def] altered (l : Part_plain.part_ list) : Part_plain.part_ list = match l with a :: b :: _ :: _ -> [ a; b ] | _ -> l'),
 'a24 a part has an empty ring at its end': after('let[@def] rec one_altered (p : Part_plain.part_) : Part_plain.part_ = match p with [] -> [ [] ] | r :: rest -> r :: one_altered rest\n' + EACH),
 'a25 an empty part at the end': after('let[@def] rec altered (l : Part_plain.part_ list) : Part_plain.part_ list = match l with [] -> [] | p :: rest -> (match rest with [] -> [ p; [] ] | _ :: _ -> p :: altered rest)'),
 'a26 the first corner once more at the end': after('let[@def] rec at_end (p : point) (r : Part_plain.ring_) : Part_plain.ring_ = match r with [] -> [ p ] | q :: rest -> q :: at_end p rest\nlet[@def] rec one_altered (p : Part_plain.part_) : Part_plain.part_ = match p with [] -> [] | r :: rest -> (match r with [] -> [] | c :: _ -> at_end c r) :: one_altered rest\n' + EACH),
 'a27 the parts of the first part of the outline alone': [(ps, 'parts_from (border fill o)', 'parts_from (border fill (match o with p :: _ :: _ -> [ p ] | _ -> o))')],
 'a28 the parts by odd, whatever fill is': [(ps, 'parts_from (border fill o)', 'parts_from (border (match fill with _ -> Odd) o)')],
 'a29 the parts of the outline that comes next': [(qs, 'o :: r -> outline_out fill o (outlines_out fill r)', 'o :: r -> outline_out fill (match r with [] -> o | n :: _ -> n) (outlines_out fill r)'), (ix, 'o :: r -> quick_outline fill o (quick_outlines fill r)', 'o :: r -> quick_outline fill (match r with [] -> o | n :: _ -> n) (quick_outlines fill r)'),
    (rp, 'o :: r -> outline_told fill a i o && outlines_told fill a (i + how_wide fill o) r', 'o :: r -> let n = (match r with [] -> o | n :: _ -> n) in outline_told fill a i n && outlines_told fill a (i + how_wide fill n) r')],
 # the numbers
 'a30 one part more than there are': [(pp, 'let[@def] rec parts_in (l : part_ list) : t = match l with [] -> 0Z', 'let[@def] rec parts_in (l : part_ list) : t = match l with [] -> 1Z')],
 'a31 one ring less than there are': [(pp, 'let[@def] rec rings_in (p : part_) : t = match p with [] -> 0Z', 'let[@def] rec rings_in (p : part_) : t = match p with [] -> -1Z')],
 'a32 one corner more than there are': [(pp, 'let[@def] rec corners_in (r : ring_) : t = match r with [] -> 0Z', 'let[@def] rec corners_in (r : ring_) : t = match r with [] -> 1Z'), (rp, '1Z + 4Z * Part_plain.corners_in r', '4Z * Part_plain.corners_in r - 3Z')],
 'a33 the latitude in front of the longitude': [(qs, 'Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: l', 'Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: l'), (rp, 'fraction_at a i p.px && fraction_at a (i + 2Z) p.py', 'fraction_at a i p.py && fraction_at a (i + 2Z) p.px')],
 'a34 the number below the line first': [(qs, 'Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: l', 'Some p.px.Area_spec.d :: Some p.px.Area_spec.n :: Some p.py.Area_spec.d :: Some p.py.Area_spec.n :: l'), (rp, 'gives a i f.Area_spec.n && gives a (i + 1Z) f.Area_spec.d', 'gives a i f.Area_spec.d && gives a (i + 1Z) f.Area_spec.n')],
 'a35 both numbers of a fraction twice as large': [(qs, 'Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: l', 'Some (2Z * p.px.Area_spec.n) :: Some (2Z * p.px.Area_spec.d) :: Some (2Z * p.py.Area_spec.n) :: Some (2Z * p.py.Area_spec.d) :: l'), (rp, 'gives a i f.Area_spec.n && gives a (i + 1Z) f.Area_spec.d', 'gives a i (2Z * f.Area_spec.n) && gives a (i + 1Z) (2Z * f.Area_spec.d)')],
 'a36 the sign with the number below the line': [(qs, 'Some p.px.Area_spec.n :: Some p.px.Area_spec.d :: Some p.py.Area_spec.n :: Some p.py.Area_spec.d :: l', 'Some (0Z - p.px.Area_spec.n) :: Some (0Z - p.px.Area_spec.d) :: Some (0Z - p.py.Area_spec.n) :: Some (0Z - p.py.Area_spec.d) :: l'), (rp, 'gives a i f.Area_spec.n && gives a (i + 1Z) f.Area_spec.d', 'gives a i (0Z - f.Area_spec.n) && gives a (i + 1Z) (0Z - f.Area_spec.d)')],
 # the reasons
 'a37 reason 3 for each outline': [(ps, GIVEN, 'Not_found -> None | Parts _ -> None')],
 'a38 reason 3 for each outline with a hole': after('let[@def] rec has_hole (l : Part_plain.part_ list) : bool = match l with [] -> false | p :: rest -> (match p with _ :: _ :: _ -> true | _ -> has_hole rest)', 'given_parts l')[:1] + [(ps, GIVEN, 'Not_found -> None | Parts l -> let k = given_parts l in if has_hole k then None else Some k')],
 'a39 reason 3 for an outline without an edge': [(ps, GIVEN, 'Not_found -> None | Parts l -> (match l with [] -> None | _ :: _ -> Some (given_parts l))')],
 'a40 reason 2 where the parts are not found': [(qs, 'None -> Some 3Z :: Some 0Z :: l', 'None -> Some 2Z :: Some 0Z :: l'), (rp, 'None -> 3Z | Some l', 'None -> 2Z | Some l')],
 'a41 reason 0 where the parts are not found': [(qs, 'None -> Some 3Z :: Some 0Z :: l', 'None -> Some 0Z :: Some 0Z :: l'), (rp, 'None -> 3Z | Some l', 'None -> 0Z | Some l')],
 'a42 reason 3 where there is no edge, by the format': [(qs, 'Some (match k with [] -> 2Z | _ -> 0Z)', 'Some (match k with [] -> 3Z | _ -> 0Z)'), (rp, '(match l with [] -> 2Z | _ :: _ -> 0Z)', '(match l with [] -> 3Z | _ :: _ -> 0Z)')],
 'a43 M has reason 2': [(qs, 'None -> Some 1Z :: Some 0Z :: l', 'None -> Some 2Z :: Some 0Z :: l'), (rp, 'None -> 1Z | Some o', 'None -> 2Z | Some o')],
 'a44 what is not found is given out all the same': [(ps, 'then Parts a.Part_walk.found else Not_found', 'then Parts a.Part_walk.found else Parts a.Part_walk.found')],
}
def one(file, old, new): return [(file, old, new)]
CODE = {
 'c01 an outer ring may lie in an outer ring': one(rw, 'top.rank < g.rank && top.hole)', 'top.rank < g.rank)'),
 'c02 a hole may lie in a hole': one(rw, 'not top.hole && top.part = g.part', 'top.part = g.part'),
 'c03 a hole may lie in another part': one(rw, 'not top.hole && top.part = g.part', 'not top.hole'),
 'c04 a hole may lie deeper by any number': one(rw, 'g.rank = top.rank + 1Z', 'top.rank < g.rank'),
 'c05 an outer ring need not have the number of its part': one(rw, '(g.hole || g.number = g.part) && ', ''),
 'c06 a ring is entered over a wall of either side': one(rw, 'differ m.line.wall.north m.tag.hole && ', ''),
 'c07 a ring is left over a wall of either side': one(rw, 'not (differ m.line.wall.north top.hole) && walk below rest', 'walk below rest'),
 'c08 a hole may lie in no ring': one(rw, '(match stack with [] -> not g.hole |', '(match stack with [] -> true |'),
 'c09 walls may cross in a row': one(rw, 'not (is_west e f a) && not (is_west e f b)', 'not (is_west e f a)'),
 'c10 walls may go on over the last height': one(sw, '[] -> is_empty still && is_empty later', '[] -> is_empty later'),
 'c11 a wall may end inside a row': one(sw, 'before m.line.from a && before b m.upto && in_time a b rest', 'before m.line.from a && in_time a b rest'),
 'c12 a wall may begin inside a row': one(sw, 'begins_from b r.later && ordered', 'ordered'),
 'c13 a wall may begin below the first height': one(sw, 'by_begin l && begins_from a l', 'by_begin l'),
 'c14 the walls of a row in any order': one(sw, 'ordered a b r.row && walk', 'walk'),
 'c15 walls may be left over at the end': one(sw, '[] -> is_empty still && is_empty later', '[] -> is_empty still'),
 'c16 the rings of a row are not looked at': one(sw, 'walk [] r.row && sweep', 'sweep'),
 'c17 the depth of a hole is not looked at': one(pc, 'right_parts l && all_deeper l && without_fault', 'right_parts l && without_fault'),
 'c18 the pieces are not looked at': one(pc, 'right_parts l && all_deeper l && without_fault', 'all_deeper l && without_fault'),
 'c19 the holes of a part all have one number': one(pc, 'r :: rest -> walls_and (hole_tag p n r) r.pieces (of_holes p (n + 1Z) rest more)', 'r :: rest -> walls_and (hole_tag p n r) r.pieces (of_holes p n rest more)'),
 'c20 the last edge need not close the ring': one(rc, '[] -> same_spot a.to_ first |', '[] -> true |'),
 'c21 a ring may be empty': one(rc, 'let[@def] closed (l : arrow list) : bool = match l with [] -> false', 'let[@def] closed (l : arrow list) : bool = match l with [] -> true'),
 'c22 a corner may come twice in a ring': one(tc, 'all_right k && strictly false k && ', 'all_right k && '),
 'c23 two corners in common with the rings before': one(tc, 'all_right m && strictly true m', 'all_right m'),
 'c24 of two equal corners the first is met again': one(tc, 'then b :: more else more', 'then a :: more else more'),
 'c25 two rings may have one place in the order': one(rc, 'all_right p && strictly true p', 'all_right p'),
 'c26 the last corner of a ring is not looked at': one(rc, "match l with [] -> more | a :: rest -> { spot = a.from_; turn = k } :: corners_and k rest more", "match l with [] -> more | a :: rest -> (match rest with [] -> more | _ :: _ -> { spot = a.from_; turn = k } :: corners_and k rest more)"),
 'c27 edges may be missing at the end': one(ps, '[] -> (match l with [] -> true | _ :: _ -> false)', '[] -> true'),
 'c28 edges are compared by where they begin': one(ps, 'Touch_check.same_spot a.from_ b.from_ && Touch_check.same_spot a.to_ b.to_', 'Touch_check.same_spot a.from_ b.from_'),
 'c29 only the rings of the first part are looked at': one(ps, 'Ring_check.rings_right (placed_part f) && rings_pass rest', 'Ring_check.rings_right (placed_part f)'),
 'c30 how the parts lie is not looked at': one(ps, 'Part_check.nested a.Part_walk.heights l && ', ''),
 'c31 the order is not looked at': one(ps, ' && Part_plain.in_right_order (given_parts a.Part_walk.found)', ''),
 'c32 the edges are not compared': one(ps, 'same_arrows (in_order (of_all l)) edges && ', ''),
 'c33 the holes are not compared': one(ps, 'r :: rest -> arrows_and (arrows_of r.Part_check.pieces) (of_rings rest more)', '_ :: rest -> of_rings rest more'),
 'c34 the last edge of a ring goes to its own beginning': one(rs, '[ { from_ = p; to_ = first } ]', '[ { from_ = p; to_ = p } ]'),
 'c35 the corners of a ring are the ends of its edges': one(rs, 'a :: rest -> a.from_ :: corners_of rest', 'a :: rest -> a.to_ :: corners_of rest'),
 'c36 the lowest corner is not looked for': one(pp, 'q :: rest -> is_lower p q && all_higher p rest', '_ :: rest -> all_higher p rest'),
 'c37 the order of the holes is not looked at': one(pp, 'all_begin_lowest p && all_in_order (first_edges holes [])', 'all_begin_lowest p && (match holes with _ -> true)'),
 'c38 what does not pass is given out': one(ps, 'then Parts a.Part_walk.found else Not_found', 'then Parts a.Part_walk.found else Parts a.Part_walk.found'),
}
WALK = {
 'w01 the farthest edge out of a corner': one(pw, 'last_out = Some b.edge; waiting', 'last_out = (match j.last_out with None -> Some b.edge | Some e -> Some e); waiting'),
 'w02 a corner that is met again cuts nothing off': one(pw, 'None -> r | Some _ -> let k = cut_off', 'None -> r | Some _ -> if c < 0Z || 0Z < c then r else let k = cut_off'),
 'w03 the places of the rings as they stand': one(pw, '(match look i m with None -> 0Z | Some k -> k) :: list_places', 'i :: list_places'),
 'w04 a ring begins anywhere': one(pw, "i :: rest -> turned (least_of i rest) l []", "_ :: _ -> l"),
 'w05 each ring is a part': one(pw, 'if k.depth mod 2Z = 0Z then', 'if 0Z <= k.depth then'),
 'w06 each hole belongs to the ring 1': one(pw, 'store k.inside_of (Some (n ::', 'store 1Z (Some (n ::'),
 'w07 the holes are left out': one(pw, 'let hs = loops_no (match look i s.holes_in with None -> [] | Some h -> h)', 'let hs = loops_no (match look i s.holes_in with None -> [] | Some _ -> [])'),
 'w08 the holes in the other order': one(pw, 'pieces = pieces_at o.edges_ ps; deep = o.deep_ }; holes = rings_with hs ps', 'pieces = pieces_at o.edges_ ps; deep = o.deep_ }; holes = (match rings_with hs ps with a :: b :: c -> b :: a :: c | x -> x)'),
 'w09 the last height is left out': one(pw, "[] -> [ height y.Area_spec.n y.Area_spec.d ]", "[] -> []"),
}
ALL = {**{k: ('alike', v) for k, v in ALIKE.items()}, **{k: ('code', v) for k, v in CODE.items()}, **{k: ('walk', v) for k, v in WALK.items()}}

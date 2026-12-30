"""The changes of the first review of entry 296, each made everywhere alike: in the definition, in the second statement, and so in the equations of their words.
CHANGES has for each number a kind, what it does and [(file, old, new)]. An old text has to stand there once, or as often as the number behind it says."""
S, P, W, C, R, Q, A = 'named_spec.ml', 'named_plain.ml', 'wide_spec.ml', 'wide_code.ml', 'rule_plain.ml', 'question_spec.ml', 'asked_form.ml'
CHANGES = {
 1: ('least', 'an area of exactly `least` is not large', [(S, 'least * f.Area_spec.d <= f.Area_spec.n', 'least * f.Area_spec.d < f.Area_spec.n'), (P, 'q.least * f.Area_spec.d <= f.Area_spec.n', 'q.least * f.Area_spec.d < f.Area_spec.n')]),
 2: ('order', 'of equal areas the later one is first', [(S, 'else f.place < g.place ||', 'else (if order <> 1Z then g.place < f.place else f.place < g.place) ||'), (P, '(mine = his && i < p)', '(mine = his && p < i)')]),
 3: ('order', 'the smallest is first', [(S, 'if order <> 1Z && larger f g then true', 'if order <> 1Z && larger g f then true'), (S, 'else if order <> 1Z && larger g f then false', 'else if order <> 1Z && larger f g then false'), (P, 'mine < his ||', 'his < mine ||')]),
 4: ('order', '`list` from the last to the first', [(S, 'else f.place < g.place ||', 'else (if order = 1Z then g.place < f.place else f.place < g.place) ||'), (P, 'if q.order = 1Z then i < p else', 'if q.order = 1Z then p < i else')]),
 5: ('cap', 'never more than 1,000 are named', [(S, ':: Some (smaller q.top (how_many sorted))', ':: Some (smaller (smaller q.top 1_000Z) (how_many sorted))'), (S, ':: first_out q.top q.unit_', ':: first_out (smaller q.top 1_000Z) q.unit_'), (P, 'if n < q.top then k = n else k = q.top', 'let top = if q.top < 1_000Z then q.top else 1_000Z in if n < top then k = n else k = top')]),
 6: ('cap', 'the number of large ones is given as 1,000 at most', [(S, 'Some (how_many sorted) ::', 'Some (smaller 1_000Z (how_many sorted)) ::'), (P, 'n = large_count q q.polygons && (if', '(let c = large_count q q.polygons in n = (if c < 1_000Z then c else 1_000Z)) && (let n = large_count q q.polygons in if')]),
 7: ('left out', 'a polygon above 10^12 cm2 is not large', [(S, 'least * f.Area_spec.d <= f.Area_spec.n then', 'least * f.Area_spec.d <= f.Area_spec.n && f.Area_spec.n <= 1_000_000_000_000Z * f.Area_spec.d then'), (P, 'q.least * f.Area_spec.d <= f.Area_spec.n', 'q.least * f.Area_spec.d <= f.Area_spec.n && f.Area_spec.n <= 1_000_000_000_000Z * f.Area_spec.d')]),
 8: ('cut', '`cut` is said for `list` too', [(S, 'one_if (q.order = 0Z && is_cut', 'one_if (is_cut'), (P, 'q.order <> 1Z && (match polygon_at last', '(match polygon_at last')]),
 9: ('cut', '`cut` compares the areas in whole cm2', [(S, 'not (larger f g) && not (larger g f)', '(2Z * f.amount + f.over) / (2Z * f.over) = (2Z * g.amount + g.over) / (2Z * g.over)'), (P, 'g.Area_spec.n * f.Area_spec.d = f.Area_spec.n * g.Area_spec.d)', '(2Z * g.Area_spec.n + g.Area_spec.d) / (2Z * g.Area_spec.d) = (2Z * f.Area_spec.n + f.Area_spec.d) / (2Z * f.Area_spec.d))')]),
 10: ('cut', '`cut` is 1 with `top` 0 when there is a large one', [(S, 'if n <= 0Z then false else if n = 1Z', 'if n <= 0Z then true else if n = 1Z'), (P, 'match polygon_at last q.polygons with None -> false', 'match polygon_at last q.polygons with None -> 0Z < large_count q q.polygons && q.top = 0Z')]),
 11: ('rounding', 'the area in `unit` is taken from the rounded cm2', [(S, 'Some (near f.amount (f.over * unit_))', 'Some (near (near f.amount f.over) unit_)'), (P, 'is_nearest f.Area_spec.n (f.Area_spec.d * q.unit_) w', 'is_nearest v q.unit_ w')]),
 12: ('rounding', 'the two areas of a named one are rounded down', [(S, '(2Z * a + b) / (2Z * b)', 'a / b'), (P, 'is_nearest f.Area_spec.n f.Area_spec.d v && is_nearest f.Area_spec.n (f.Area_spec.d * q.unit_) w', 'v = f.Area_spec.n / f.Area_spec.d && w = f.Area_spec.n / (f.Area_spec.d * q.unit_)')]),
 13: ('left out', 'the area of a polygon that is not large is given as 0', [(S, 'let[@def] rec areas_out (l', 'let[@def] rec areas_out (least : t) (l'), (S, 'Some (Areas_spec.nearest f) :: areas_out r rest', '(if least * f.Area_spec.d <= f.Area_spec.n then Some (Areas_spec.nearest f) else Some 0Z) :: areas_out least r rest'), (S, '(areas_out areas', '(areas_out q.least areas'), (P, 'is_nearest f.Area_spec.n f.Area_spec.d v) && areas_told', 'if is_large q o then is_nearest f.Area_spec.n f.Area_spec.d v else v = 0Z) && areas_told')]),
 14: ('exchanged', '`margin` and `round` exchanged', [(S, 'Wide_spec.region_of q.margin q.round q.region', 'Wide_spec.region_of q.round q.margin q.region'), (P, 'Wide_spec.region_of q.margin q.round q.region', 'Wide_spec.region_of q.round q.margin q.region')]),
 15: ('refusal', 'a margin above 5 * 10^12 is refused', [(S, 'in_ 0Z q.margin 10_000_000_000_000Z', 'in_ 0Z q.margin 5_000_000_000_000Z'), (P, 'outside 0Z q.margin 10_000_000_000_000Z', 'outside 0Z q.margin 5_000_000_000_000Z')]),
 16: ('refusal', '`round` 65 is taken', [(S, 'in_ 1Z q.round 64Z', 'in_ 1Z q.round 65Z'), (P, 'outside 1Z q.round 64Z', 'outside 1Z q.round 65Z')]),
 17: ('refusal', '`least` 0 is taken', [(S, 'in_ 1Z q.least', 'in_ 0Z q.least'), (P, 'outside 1Z q.least', 'outside 0Z q.least')]),
 18: ('refusal', '*Range* has the name of *Size*', [(S, 'then 13Z else 0Z', 'then 12Z else 0Z'), (R, '(Named_plain.named_too_much n) (Named_plain.named_out_of_range n) false', '(Named_plain.named_too_much n || Named_plain.named_out_of_range n) false false')]),
 19: ('refusal', 'a refused question of section 4 gets a figure', [(Q, 'if why <> 0Z then Cell_spec.refuse why else', 'if why <> 0Z then (match q with Named _ -> [ Some why; Some 0Z ] | _ -> Cell_spec.refuse why) else'), ('index.ml', 'if why <> 0Z then Cell_spec.refuse why else', 'if why <> 0Z then (match q with Named _ -> [ Some why; Some 0Z ] | _ -> Cell_spec.refuse why) else'), (R, 'if 0Z < why then alone a why else', 'if 0Z < why then (match q with Named _ -> size a = 2Z && gives a 0Z why && gives a 1Z 0Z | _ -> alone a why) else')]),
 20: ('refusal', 'the margin is not looked at for *Range*', [(S, 'land_wide q.margin q.region', 'land_wide 0Z q.region'), (P, 'land_near_border q.margin q.region', 'land_near_border 0Z q.region')]),
 21: ('refusal', 'a line out of range is taken', [(S, '&& ridges_fit q.ridges', ''), (P, '|| some_ridge_far q.ridges', '')]),
 22: ('refusal', 'a place out of range is taken', [(S, '&& Towns_spec.places_fit q.places', ''), (P, '|| Towns_plain.some_place_far q.places', '')]),
 23: ('refusal', 'more than 1,000,000 lines are taken', [(S, '|| 1_000_000Z < many q.ridges', ''), (P, '|| 1_000_000Z < ridges_in q.ridges', '')]),
 24: ('reason', 'a place that is `M` has the reason 5', [(S, 'Cell_spec.missing 4Z', 'Cell_spec.missing 5Z'), (P, 'why = 4Z', 'why = 5Z')]),
 25: ('left out', 'only the first part of a line is looked at', [(S, 'Wide_spec.line_in g w', 'Wide_spec.line_in g (match w with [] -> [] | p :: _ -> [ p ])'), (P, 'Wide_spec.line_in (wide q) w', 'Wide_spec.line_in (wide q) (match w with [] -> [] | p :: _ -> [ p ])')]),
 26: ('margin', 'a line is judged by the outline without its margin', [(S, 'Wide_spec.line_in g w', 'Wide_spec.line_in { g with Wide_spec.hems = [] } w'), (P, 'Wide_spec.line_in (wide q) w', 'Wide_spec.line_in { (wide q) with Wide_spec.hems = [] } w')]),
 27: ('margin', 'a place is judged by the outline without its margin', [(S, 'Wide_spec.place_in g c', 'Wide_spec.place_in { g with Wide_spec.hems = [] } c'), (P, 'Wide_spec.place_in (wide q) c', 'Wide_spec.place_in { (wide q) with Wide_spec.hems = [] } c')]),
 28: ('margin', 'the areas are those in the outline without its margin', [('named_code.ml', 'Wide_code.quick_area_in g', 'Wide_code.quick_area_in { g with Wide_spec.hems = [] }'), (S, 'Wide_spec.area_in g', 'Wide_spec.area_in { g with Wide_spec.hems = [] }'), (P, 'Wide_spec.area_in (wide q)', 'Wide_spec.area_in { (wide q) with Wide_spec.hems = [] }')]),
 29: ('left out', 'only the first part of a polygon is looked at', [('named_code.ml', '(Areas_spec.units ()) o)', '(Areas_spec.units ()) (match o with [] -> [] | p :: _ -> [ p ]))'), (S, '(Areas_spec.units ()) o)', '(Areas_spec.units ()) (match o with [] -> [] | p :: _ -> [ p ]))'), (P, '(Areas_plain.hundredth ()) o)', '(Areas_plain.hundredth ()) (match o with [] -> [] | p :: _ -> [ p ]))')]),
 30: ('left out', 'only the first part of the outline is looked at', [(S, 'Wide_spec.region_of q.margin q.round q.region', 'Wide_spec.region_of q.margin q.round (match q.region with [] -> [] | p :: _ -> [ p ])'), (P, 'Wide_spec.region_of q.margin q.round q.region', 'Wide_spec.region_of q.margin q.round (match q.region with [] -> [] | p :: _ -> [ p ])')]),
 31: ('cap', 'a margin above 5 * 10^12 counts as 5 * 10^12', [(S, 'Wide_spec.region_of q.margin', 'Wide_spec.region_of (if 5_000_000_000_000Z < q.margin then 5_000_000_000_000Z else q.margin)'), (P, 'Wide_spec.region_of q.margin', 'Wide_spec.region_of (if 5_000_000_000_000Z < q.margin then 5_000_000_000_000Z else q.margin)')]),
 32: ('refusal', 'a line counts in the 100,000,000 itself, and is refused above 999,999 empty ones', [(S, '1_000_000Z < many q.ridges', '1_000_000Z <= many q.ridges'), (P, '1_000_000Z < ridges_in q.ridges', '1_000_000Z <= ridges_in q.ridges')]),
 33: ('format', '`least` and `unit` exchanged in the line of a question', [(A, 'Word (Some n.least) :: Word (Some n.top) :: Word (Some n.unit_)', 'Word (Some n.unit_) :: Word (Some n.top) :: Word (Some n.least)'), ('reading.ml', 'Word (Some least) :: Word (Some top) :: Word (Some unit_) :: r', 'Word (Some unit_) :: Word (Some top) :: Word (Some least) :: r')]),
 # What wide_spec.ml says. The code takes its words from there, but for the areas.
 41: ('wide', 'the margin lies around the first end of an edge only', [(W, 'both_put (moved a r) (moved b r)', 'both_put (moved a r) (moved a r)')]),
 42: ('wide', 'the margin is doubled', [(W, 'all_hems m o', 'all_hems (2Z * m) o'), (W, 'then rim m n', 'then rim (2Z * m) n')]),
 43: ('wide', 'a hole is not narrowed', [(W, 'ring_hems m a a more (part_hems m later rest)', 'ring_hems m a a more rest')]),
 44: ('wide', 'the side from the last corner to the first has no margin', [(W, '[] -> hem_of m a first :: rest', '[] -> rest')]),
 45: ('wide', 'only the first part has a margin', [(W, 'part_hems m p (all_hems m later)', 'part_hems m p []')]),
 46: ('wide', 'the border of the margin is out for a place', [(W, '0Z <= w.start && all_granted later', '0Z < w.start && all_granted later')]),
 47: ('wide', 'a line that touches the margin is inside', [(W, '| [] -> low.n * high.d < high.n * low.d', '| [] -> low.n * high.d <= high.n * low.d')]),
 48: ('wide', 'the area is in degrees and not on the ellipsoid', [(W, 'times (cell Steps j)', 'times (cell Degrees j)'), (C, 'times (cell Steps j)', 'times (cell Degrees j)'), (W, 'area Steps u polygon', 'area Degrees u polygon'), (C, 'quick_area Steps u polygon', 'quick_area Degrees u polygon')]),
 49: ('wide', 'the corners of the margin are rounded down', [(W, '(2Z * a + b) / (2Z * b)', 'a / b')]),
 50: ('wide', 'the box of a piece ends one unit early in the east', [(W, 'most a.x b.x + m, least a.y', 'most a.x b.x + m - 1Z, least a.y')]),
 51: ('wide', 'the four corners on the axes are missing', [(W, 'by_height (arc_corners m n 0Z)', 'by_height (arc_corners m n (if n = 1Z then 0Z else 1Z))')]),
 52: ('wide', 'three quarters of the circle', [(W, 'a :: b :: c :: d :: arc_corners', 'a :: b :: c :: arc_corners')]),
 53: ('wide', 'only the first part of the outline counts', [(W, ':: wings_of later', ':: []')]),
 54: ('wide', 'the holes of the outline are filled', [(W, 'wing_edges = part_edges 0Z p []', 'wing_edges = part_edges 0Z (match p with [] -> [] | r :: _ -> [ r ]) []')]),
 55: ('wide', 'the west side of the outline is out and the east side in', [(W, 'x * e.rise < e.cut * d + y * e.lean', 'x * e.rise <= e.cut * d + y * e.lean')]),
 56: ('wide', 'a sheet with one edge through a band always fills it', [(W, '[] -> is_east last east low high', '[] -> true')]),
 57: ('wide', 'of two sheets, one in the other, the larger is left out', [(W, 'is_held g (strait_of h low high) low high || some_holds', 'is_held (strait_of h low high) g low high || some_holds')]),
 58: ('wide', 'a polygon that shares something with the outline itself gets nothing for the margin', [(W, 'if at_most (area Steps u polygon) first then', 'if 0Z < first.n || at_most (area Steps u polygon) first then'), (C, 'if at_most (quick_area Steps u polygon) first then', 'if 0Z < first.n || at_most (quick_area Steps u polygon) first then')]),
 59: ('wide', 'the last strip of a polygon is left out when it is not whole', [(W, 'if 0Z < u && low < north then', 'if 0Z < u && low + u <= north then'), (C, 'if 0Z < u && low < north then', 'if 0Z < u && low + u <= north then')]),
 60: ('wide', 'only the first piece of an edge of a line is looked at', [(W, '|| middle_in l p q b later', '')]),
 61: ('wide', 'only the first edge of a part of a line is looked at', [(W, 'edge_in g p q || way_in g later', 'edge_in g p q')]),
 62: ('wide', 'a margin of 1 counts as none', [(W, 'if 0Z < m then', 'if 1Z < m then', 2)]),
 63: ('wide', 'a ring of one corner has no margin', [(W, 'a :: more -> ring_hems m a a more (part_hems m later rest)', 'a :: more -> (match more with [] -> part_hems m later rest | _ :: _ -> ring_hems m a a more (part_hems m later rest))')]),
 70: ('two meanings', 'an oblique edge of a line is never inside; Lean reads the text in another way and proves it', []),
 64: ('wide', 'parts and pieces that overlap take each other away', [(W, '{ part = number; low', '{ part = 0Z - 1Z; low')]),
}
import pathlib as _p
def changed(number, text_of):
    """{file: new text}, from a function that gives the text of a file."""
    out = {}
    if number == 70: return {W: (_p.Path(__file__).parent / 'trick.ml').read_text()}
    for file, old, new, *often in CHANGES[number][2]:
        text = out.get(file) or text_of(file); n = text.count(old)
        if n != (often or [1])[0]: raise SystemExit(f'{number}: {n} times in {file}: {old}')
        out[file] = text.replace(old, new)
    return out

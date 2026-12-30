"""Changes in Vox. Each edit is (file, old, new); alike() makes the ones of the definition, of the second statement and of their words in build.sh."""
import re
CHANGES = []
D, P, W, A = 'day_spec.ml', 'day_plain.ml', 'words.ml', 'day_asked.ml'
def add(n, what, *edits, **k): CHANGES.append(dict(n=n, what=what, edits=list(edits), **k))
# the second statement alone
add('s1', 'a zone is right when it is touched, also behind another one', (P, "else not (meets_area c z) && is_first c number r", "else is_first c number r"))
add('s2', 'the reasons 3 and 4 change places', (P, "if land_unknown c.bands then 3Z else if not (some_near c c.weather) then 4Z", "if not (some_near c c.weather) then 4Z else if land_unknown c.bands then 3Z"))
add('s3', 'without a figure each reason is right', (P, "| None, _ -> reason_for c zone <> 0Z", "| None, _ -> true"), (P, "is_same why (Some (reason_for c zone))", "(is_same why (Some (reason_for c zone)) || is_same figure None)"))
add('s4', 'three numbers of a group count 765 each', (P, "then 764Z", "then 765Z"))
add('s5', 'with degree one of the 16 cells has to be there', (P, " || not (in_block c.block (4Z * column + 3Z) (4Z * row + 3Z))", ""))
add('s6', 'the divisor counts each image of the day', (P, "(if (worth_in c k column row i).shares = 0Z then 0Z else 1Z)", "(if in_day c.time i.at then 1Z else 0Z)"))
add('s7', 'two images may have one time', (P, "n.at <= i.at", "n.at < i.at"))
add('s8', 'only 16 quantities have to be there', (P, "if one_lost c 17Z", "if one_lost c 16Z"))
add('s9', 'the last quantity but one stands for the last', (P, "excess limit (parts_at c (n - 9Z))", "excess limit (parts_at c (if n = 25Z then 15Z else n - 9Z))"))
add('s10', 'two numbers alike in the zones are fine when no forest has it', (P, "holds_ = bad_zones (names_of c.zones) ||", "holds_ = (bad_zones (names_of c.zones) && 1Z <= amount_of c.stock) ||"))
# everywhere alike
def alike(n, what, d, p, *more):
    """[d] and [p] are lists of (old, new). In words.ml the same words stand with their files in front."""
    e = [(D, *x) for x in d] + [(P, *x) for x in p]; add(n, what, *e, *more, go=True)
NZ = "(match c.zones with [] -> false | _ :: _ -> true)"; NZW = "(match c.Day_asked.zones with [] -> false | _ :: _ -> true)"
alike('v1', 'Weather is not asked without a zone', [("not (all_weather c.weather) then", f"not (all_weather c.weather) && {NZ} then")], [("holds_ = bad_sheets c.weather", f"holds_ = bad_sheets c.weather && {NZ}")],
      (W, "not (Day_spec.all_weather c.Day_asked.weather) then", f"not (Day_spec.all_weather c.Day_asked.weather) && {NZW} then"), (W, "holds_ = Day_plain.bad_sheets c.Day_asked.weather", f"holds_ = Day_plain.bad_sheets c.Day_asked.weather && {NZW}"))
alike('v2', 'the corners of the area are not looked at without a zone', [("not (parts_in c.area.parts && lands_in c.zones)", f"not ((parts_in c.area.parts || not {NZ}) && lands_in c.zones)")], [("holds_ = bad_parts c.area.parts ||", f"holds_ = (bad_parts c.area.parts && {NZ}) ||")],
      (W, "not (Day_spec.parts_in c.Day_asked.area.Day_asked.parts && ", f"not ((Day_spec.parts_in c.Day_asked.area.Day_asked.parts || not {NZW}) && "), (W, "holds_ = Day_plain.bad_parts c.Day_asked.area.Day_asked.parts ||", f"holds_ = (Day_plain.bad_parts c.Day_asked.area.Day_asked.parts && {NZW}) ||"))
alike('v3', 'a ring of more than 1,000 corners is not looked at', [("marks_in c.corners && rings_in r", "(marks_in c.corners || 1000Z < many c.corners) && rings_in r")], [("bad_rings r || bad_marks c.corners", "bad_rings r || (bad_marks c.corners && not (1000Z < many c.corners))")],
      (W, "Day_spec.marks_in c.Day_asked.corners && Day_spec.rings_in r", "(Day_spec.marks_in c.Day_asked.corners || 1000Z < Asked_spec.many c.Day_asked.corners) && Day_spec.rings_in r"),
      (W, "Day_plain.bad_rings r || Day_plain.bad_marks c.Day_asked.corners", "Day_plain.bad_rings r || (Day_plain.bad_marks c.Day_asked.corners && not (1000Z < Asked_spec.many c.Day_asked.corners))"))
alike('v4', 'the times of the images are not looked at without a zone', [("Range_spec.times_rise (-100_000_000_000_001Z) (all_times c.weather))", f"(Range_spec.times_rise (-100_000_000_000_001Z) (all_times c.weather) || not {NZ}))")], [("bad_moment c.time || bad_order c.weather", f"bad_moment c.time || (bad_order c.weather && {NZ})")],
      (W, "Range_spec.times_rise (-100_000_000_000_001Z) (Day_spec.all_times c.Day_asked.weather))", f"(Range_spec.times_rise (-100_000_000_000_001Z) (Day_spec.all_times c.Day_asked.weather) || not {NZW}))"), (W, "Plain_range.bad_moment c.Day_asked.time || Day_plain.bad_order c.Day_asked.weather", f"Plain_range.bad_moment c.Day_asked.time || (Day_plain.bad_order c.Day_asked.weather && {NZW})"))
B1 = "(match c.bands.b1 with None -> false | Some _ -> true)"; B1W = "(match c.Day_asked.bands.Day_asked.b1 with None -> false | Some _ -> true)"
alike('v5', 'Scene is not asked when the first number is missing', [("not (Range_spec.scenes_in [ pixel_of c s ])", f"not (Range_spec.scenes_in [ pixel_of c s ]) && {B1}")], [("holds_ = bad_land c.bands", f"holds_ = bad_land c.bands && {B1}")],
      (W, "not (Range_spec.scenes_in [ Day_spec.pixel_of c s ])", f"not (Range_spec.scenes_in [ Day_spec.pixel_of c s ]) && {B1W}"), (W, "holds_ = Day_plain.bad_land c.Day_asked.bands", f"holds_ = Day_plain.bad_land c.Day_asked.bands && {B1W}"))
NI = NZ.replace('zones', 'weather'); NIW = NZW.replace('zones', 'weather')
alike('v6', 'Block is not asked without an image', [("not (block_in_grid c.block)", f"not (block_in_grid c.block) && {NI}")], [("holds_ = bad_block c.block", f"holds_ = bad_block c.block && {NI}")],
      (W, "not (Place_spec.block_in_grid c.Day_asked.block)", f"not (Place_spec.block_in_grid c.Day_asked.block) && {NIW}"), (W, "holds_ = Day_plain.bad_block c.Day_asked.block", f"holds_ = Day_plain.bad_block c.Day_asked.block && {NIW}"))
NF = NZ.replace('zones', 'stock'); NFW = NZW.replace('zones', 'stock')
alike('v7', 'more than 100 zones are fine without a forest', [("many c.zones <= 100Z", f"(many c.zones <= 100Z || not {NF})")], [("101Z <= amount_of c.zones", f"(101Z <= amount_of c.zones && {NF})")],
      (W, "Asked_spec.many c.Day_asked.zones <= 100Z", f"(Asked_spec.many c.Day_asked.zones <= 100Z || not {NFW})"), (W, "101Z <= Plain_range.amount_of c.Day_asked.zones", f"(101Z <= Plain_range.amount_of c.Day_asked.zones && {NFW})"))
def shared(n, what, old, new, oldw, neww): add(n, what, (A, old, new), (W, oldw, neww), go=True)
ALL, ALLW = "| c :: r -> let p = rings_of c.rings in p :: all_parts r", "| c :: r -> let p = Day_asked.rings_of c.Day_asked.rings in p :: Day_asked.all_parts r"
def parts(cond): return ALL.replace("rings_of c.rings", cond), ALLW.replace("Day_asked.rings_of c.Day_asked.rings", re.sub(r'(?<!_)\brings_of\b', 'Day_asked.rings_of', re.sub(r'\.(rings|corners)\b', r'.Day_asked.\1', cond)).replace('many ', 'Pet_asked.many ' if 0 else 'Asked_spec.many '))
def outl(n, what, cond): x, y = parts(cond); shared(n, what, ALL, x, ALLW, y)
outl('v8', 'a single hole of one or two corners is skipped', "(match c.rings with a :: b :: [] -> if 3Z <= many b.corners then rings_of c.rings else rings_of (a :: []) | _ -> rings_of c.rings)")
outl('v9', 'a part whose first ring is empty has no sides', "(match c.rings with a :: _ -> if many a.corners = 0Z then [] else rings_of c.rings | [] -> [])")
shared('v10', 'an outline ends at a part without a ring', ALL, "| c :: r -> let p = rings_of c.rings in (match c.rings with [] -> [] | _ :: _ -> p :: all_parts r)", ALLW, "| c :: r -> let p = Day_asked.rings_of c.Day_asked.rings in (match c.Day_asked.rings with [] -> [] | _ :: _ -> p :: Day_asked.all_parts r)")
RI, RIW = "let p = corners_of c.corners in p :: rings_of r", "let p = Day_asked.corners_of c.Day_asked.corners in p :: Day_asked.rings_of r"
shared('v11', 'a ring of more than 1,000 and fewer than 4,000 corners is skipped', RI, "let p = (if 1000Z < many c.corners && many c.corners < 4000Z then [] else corners_of c.corners) in p :: rings_of r", RIW, "let p = (if 1000Z < Asked_spec.many c.Day_asked.corners && Asked_spec.many c.Day_asked.corners < 4000Z then [] else Day_asked.corners_of c.Day_asked.corners) in p :: Day_asked.rings_of r")
# on the way to the figure: the laws should refuse these
alike('v12', 'a weather of -9999 units is missing', [("sum_over c k column row r (if is_near c.time i.at then with_mean y (number_held c (list_at k i.stored) column row) else y)", "sum_over c k column row r (if is_near c.time i.at && not ((number_held c (list_at k i.stored) column row).total = -9_999_000_000_000Z) then with_mean y (number_held c (list_at k i.stored) column row) else y)")],
      [("if in_day c.time i.at then cell_worth c", "if in_day c.time i.at && not ((cell_worth c (quantity_of k i.stored) column row).adds = -9_999_000_000_000Z) then cell_worth c")])
alike('v13', 'an image without rain at the cell counts for no quantity there', [("if is_near c.time i.at then with_mean y (number_held c (list_at k i.stored) column row)", "if is_near c.time i.at && not ((number_held c (list_at 0Z i.stored) column row).count = 0Z) then with_mean y (number_held c (list_at k i.stored) column row)")],
      [("if in_day c.time i.at then cell_worth c", "if in_day c.time i.at && not ((cell_worth c (quantity_of 0Z i.stored) column row).shares = 0Z) then cell_worth c")])
alike('v14', 'a pixel less than a millionth of a cell from the left centres lies on them', [("right = c - left * whole;", "right = (if (c - left * whole) * 1_000_000Z < whole then 0Z else c - left * whole);")], [("= from_west c - cell_long c * west_cell c", "= (let v = from_west c - cell_long c * west_cell c in if v * 1_000_000Z < cell_long c then 0Z else v)")])
CHANGES[-1]['edits'] = [('place_spec.ml', *CHANGES[-1]['edits'][0][1:]), CHANGES[-1]['edits'][1]]
C17 = "not (has_all c s) then 17Z"
alike('v15', 'Cells is not asked when the first number of the pixel is missing', [(C17, f"not (has_all c s) && {B1} then 17Z")], [("holds_ = lacks_cell c }", f"holds_ = lacks_cell c && {B1} }}")])
alike('v16', 'only the first 100,000,000 of a leaf: the scale is at most 10^6 when the zone is above 20', [("told_for c zone in [ Some 0Z; a.number;", "told_for c (match zone with Some z -> if 20Z < z then None else zone | None -> None) in [ Some 0Z; a.number;")], [("| Some z -> if times_there z", "| Some z -> if 20Z < z then 1Z else if times_there z")])
alike('v17', 'Cells: the pixel that is on the last row of the block is refused with degree', [("if c.degree then has_cell b (4Z * column) (4Z * row) &&", "if c.degree then has_cell b (4Z * column) (4Z * row) && (c.block.height <> 7Z) &&")], [("if c.degree then not (in_block c.block (4Z * column) (4Z * row)) ||", "if c.degree then c.block.height = 7Z || not (in_block c.block (4Z * column) (4Z * row)) ||")])

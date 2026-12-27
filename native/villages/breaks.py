"""Deliberate mistakes. Each has to be rejected, and the output says by what: by Vox in a file of the
code, by Vox in a law, or by an example of `edges.ml` or `examples.py`, which is a test and no proof.

C: in the code alone. B: the same mistake in the definition and in the code, which then agree, so
only a law or an example can find it. A: as B, and the proofs before the laws are changed too, so that
they fit the mistake. D: in the definition alone. Needs `build.sh` first."""
import pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/villages'
OWN = ('by_key keyed tables figures results columns bounds people carry works water whole format reading writing answer totals people_laws works_laws '
       'again people_meaning works_meaning water_meaning status_meaning witness format_meaning one_outcome shares_range').split()
LAWS = {'bounds', *OWN[OWN.index('totals'):]}
OTHER = 'vox_sequence vox_int_sequence vox_iarray borrow_iarray values rounding shares best fill'.split()
F, C = 'figures', 'carry'
CHANGES = {
 # code alone
 'C adds every line twice': [('by_key', 'let r = v + get values i in', 'let r = v + get values i + get values i in')],
 'C takes the larger name of equal scores': [('keyed', 'then get names i < get names b else', 'then get names i > get names b else')],
 'C skips the last line of a table': [('by_key', '  if i = n then a\n', '  if i >= n - 1 then a\n')],
 'C lets a missing score win': [('keyed', 'let r = if 0 <= x && (b < 0', 'let r = if (b < 0')],
 'C does not ask for a village with too many people': [('people', '    Fill.every (small_after a) t.villages 0 m\n', '    true\n')],
 'C does not add up the overlaps of a village': [('people', '\n  && Fill.every ((fits_after a) t.a.slack) t.villages 0 m\n', '\n')],
 'C forgets the slack': [('people', '\n  && Fill.every ((fits_after a) t.a.slack) t', '\n  && Fill.every ((fits_after a) 0) t')],
 'C takes a village with a gap for one without rows': [('people', 'if l = 0 || 0 < g then -1 else s', 'if l = 0 then -1 else s')],
 'C divides by the area alone': [(C, 'floor x p (if area < all then all else area)', 'floor x p area')],
 'C takes people of all watersheds for the home': [(C, 'if h = w then x else 0', 'x')],
 'C gives 0 people to a watershed without known villages': [(C, 'if j = 0 then folk (-1) (-1) (-1) (-1) else folk x0', 'if j = 0 then folk 0 0 0 0 else folk x0')],
 'C swaps open and double': [(C, 'opened = (if covered < area then area - covered else 0)', 'opened = (if area < covered then covered - area else 0)')],
 'C reads the watershed for the village of the largest overlap': [(C, 'if i < 0 then 0 else overlap_village t i in', 'if i < 0 then 0 else overlap_watershed t i in')],
 'C leaves the last year out': [('works', 'else if y < t.a.first_year || t.a.last_year < y then 1', 'else if y < t.a.first_year || t.a.last_year <= y then 1')],
 'C counts an unknown category as 7 always': [('works', '(if c = 0 && t.a.unknown = 1 then 7 else c)', '(if c = 0 then 7 else c)')],
 'C counts a work in each village always': [('works', 'if t.a.shared = 1 || two = low then two else 0', 'two')],
 'C has 7 numbers for a year': [('works', '800 * region + 8 * (work_year', '800 * region + 7 * (work_year')],
 'C has no watershed without works among the low ones': [('works', 'else if r.total < least then 1 else 0', 'else if r.total < least && r.total > 0 then 1 else 0')],
 'C gives the first body of several to a point without area': [('water', 'if a = -1 && t.a.noarea = 1 && c <> 1 then 0', 'if a = -1 && t.a.noarea = 1 && c < 1 then 0')],
 'C keeps the first point always': [('water', 'if t.a.keep = 1 then 0 else from_area', 'if t.a.keep <= 1 then 0 else from_area')],
 'C names a point from 0': [('water', '    let v = l + 1 in', '    let v = l in')],
 'C checks the overlaps before the rows': [('whole', 'else if not (People.rows_are_right t p.numbers) then refuse 4', 'else if not (People.overlaps_are_right t (People.overlapped_of t p.numbers)) then refuse 5\n  else if not (People.rows_are_right t p.numbers) then refuse 4')],
 'C accepts what the census check refuses': [('whole', 'else if not (census_right t) then refuse 8\n', '')],
 'C gives the villages for the watersheds': [('whole', 'Works.regions_of t p.numbers Figures.Watersheds p.regions (Works.slots_of t p.numbers Figures.Watersheds lows fates)', 'Works.regions_of t p.numbers Figures.Villages p.regions (Works.slots_of t p.numbers Figures.Villages lows fates)')],
 'C adds the same cell for ever': [('works', 'add_all cells n (i + 1) (s + get cells i) end', 'add_all cells n i s end')],
 # definition alone
 'D lets a refusal have any number': [('results', 'Refused s -> s = status t && s <> 0', 'Refused s -> s <> 0')],
 'D lets a refusal come for accepted tables': [('results', 'Refused s -> s = status t && s <> 0', 'Refused s -> s = status t || s = 9')],
 'D says nothing about the length of the points': [('results', 'Iarray.length r.points = Iarray.length t.points && Fill.every (is_choice t) r.points', 'Fill.every (is_choice t) r.points')],
 'D says nothing about the length of low': [('results', '  && Iarray.length r.low = Iarray.length t.watersheds\n', '')],
 'D has low without a link to the works': [('results', '| Some r -> v = (if r.total = -1 then -1 else if r.total < least then 1 else 0)', '| Some r -> v = -1 || v = (if r.total < least then 1 else 0)')],
 'D counts the first year as another year': [(F, 'if work_year t i < t.a.first_year ||', 'if work_year t i <= t.a.first_year ||')],
 'D takes the smallest overlap for the home': [(F, 'Keyed.best true (overlap_village t) (overlap_area t) (overlap_watershed t)', 'Keyed.best false (overlap_village t) (overlap_area t) (overlap_watershed t)')],
 # the same mistake in both
 'B carries the people twice where the area decides': [(F, 'then floor (100 * count t c village) area', 'then floor (200 * count t c village) area'), (C, 'floor x p (if area', 'floor (2 * x) p (if area')],
 'B divides by the area of the village alone': [(F, 'let[@def] larger (a : int) (b : int) = if a < b then b else a', 'let[@def] larger (a : int) (b : int) = a'), (C, 'if area < all then all else area', 'area')],
 'B gives a whole village to each watershed with carry 2': [(F, 'else if home t village = watershed then 100', 'else if home t village >= 0 then 100'), (C, 'if h = w then x else 0', 'if h >= 0 then x else 0')],
 'B has the rest without what was given': [(F, '100 * count t 0 village - given t village', '100 * count t 0 village'), (C, 'else 100 * x0 - g)', 'else 100 * x0)')],
 'B carries persons and not hundredths with carry 2': [(F, 'if home t village = watershed then 100 * count', 'if home t village = watershed then count'), (C, 'if h = w then x else 0', 'if h = w then count_in t r c k else 0')],
 'B adds the counted works to the outside ones': [(F, '  else if not (placed t s i) then 3\n  else 4', '  else 3'), ('works', 'then 4 else 3 in', 'then 3 else 3 in')],
 'B loses the undated works': [(F, 'if work_year t i = -1 then 0\n', 'if work_year t i = -1 then 5\n'), ('works', 'if y = -1 then 0\n', 'if y = -1 then 5\n')],
 'B counts works outside as counted': [(F, '  else if not (placed t s i) then 3\n', ''), ('works', 'then 4 else 3 in', 'then 4 else 4 in')],
 'B counts the works of all villages with shared 0': [(F, 'if t.a.shared = 1 || pair_two t.work_villages l = lowest', 'if t.a.shared <= 1 || pair_two t.work_villages l = lowest'), ('works', 'if t.a.shared = 1 || two = low then', 'if t.a.shared <= 1 || two = low then')],
 'B accepts overlaps in any order': [('tables', '  && (i = 0 || before (overlap_watershed t (i - 1)) (overlap_village t (i - 1)) o.o_watershed o.o_village)', '')],
 'B accepts any sum of the overlaps': [('tables', 'overlapped t (i + 1) <= area + t.a.slack', 'overlapped t (i + 1) <= area + t.a.slack || true'), ('people', 'item a (i + 1) <= area + slack', 'item a (i + 1) <= area + slack || true')],
 'B accepts more literate than people': [('tables', 'at_most r.r_literate r.r_people && ', '')],
 'B accepts SC and ST above the people': [('tables', '\n  && (r.r_people = -1 || r.r_sc = -1 || r.r_st = -1 || r.r_sc + r.r_st <= r.r_people)', '')],
 'B takes the last of equal overlaps': [('keyed', 'then name i < name b else', 'then name i > name b else'), ('keyed', 'then get names i < get names b else', 'then get names i > get names b else')],
 'B takes the row with the fewest people': [(F, 'Keyed.best true (row_village t)', 'Keyed.best false (row_village t)'), ('people', 'Keyed.bests_as (is_fullest t) true', 'Keyed.bests_as (is_fullest t) false'), ('people', 'Keyed.same_best true (item keys) (item scores) (item names) (row_village', 'Keyed.same_best false (item keys) (item scores) (item names) (row_village'), ('bounds', 'fullest_def t v; Keyed.best_range true', 'fullest_def t v; Keyed.best_range false')],
 'B leaves out the metres of the depth': [(F, 'floor p.capacity (unit * 1_000) p.depth', 'floor p.capacity unit p.depth', 2)],
 'B takes a share of all people with gaps as known': [(F, 'if By_key.sum (overlap_watershed t) (joins t) watershed (Iarray.length t.overlaps) = 0 then -1', 'if 0 < gaps t watershed then -1'), (C, 'if j = 0 then folk (-1)', 'if 0 < gaps then folk (-1)')],
 'B calls a watershed with the least number low': [('results', 'else if r.total < least then 1', 'else if r.total <= least then 1'), ('works', 'else if r.total < least then 1', 'else if r.total <= least then 1')],
 'B gives a point without area to the smallest body': [(F, '<> 1 then 0\n', '= 0 then 0\n'), ('water', 'c <> 1 then 0', 'c = 0 then 0')],
 'B has one year too few': [('results', 't.a.last_year - t.a.first_year + 1\n', 't.a.last_year - t.a.first_year\n'), ('works', 'let width = 8 * (t.a.last_year - t.a.first_year + 1) in', 'let width = 8 * (t.a.last_year - t.a.first_year) in'), ('works', 'let years = t.a.last_year - t.a.first_year + 1 in', 'let years = t.a.last_year - t.a.first_year in')],
 'B takes no area for the closest one': [(F, 'then 4_000_000_000_000_000_000 else apart', 'then 0 else apart'), ('water', 'then 4_000_000_000_000_000_000 else if', 'then 0 else if')],
 'B refuses every slack': [('tables', 'within 0 1_000_000 a.slack', 'within 0 (-1) a.slack')],
 'B refuses a work without a watershed': [('tables', 'within 0 watersheds w.w_watershed', 'within 1 watersheds w.w_watershed')],
 'B refuses a village without people': [('tables', 'missing_or 0 10_000_000 r.r_people', 'missing_or 1 10_000_000 r.r_people')],
 'B gives the works the status of the bodies': [('tables', 'not (works_right t) then 6', 'not (works_right t) then 7'), ('whole', 'then refuse 6', 'then refuse 7')],
 'B calls no watershed low': [('results', 'else if r.total < least then 1', 'else if r.total < least then 0'), ('works', 'else if r.total < least then 1', 'else if r.total < least then 0')],
 'B has no gaps': [(F, 'if takes_part t (overlap_village t i) then 0 else 1', 'if takes_part t (overlap_village t i) then 0 else 0'), (C, 'if takes t r (overlap_village t i) then 0 else 1', 'if takes t r (overlap_village t i) then 0 else 0')],
 'B counts an unknown category as 7 always': [(F, 'if work_category t i = 0 && t.a.unknown = 1 then 7', 'if work_category t i = 0 then 7'), ('works', '(if c = 0 && t.a.unknown = 1 then 7 else c)', '(if c = 0 then 7 else c)')],
 'B keeps the first point always': [(F, 'if t.a.keep = 1 then 0 else difference', 'if t.a.keep <= 1 then 0 else difference'), ('water', 'if t.a.keep = 1 then 0 else from_area', 'if t.a.keep <= 1 then 0 else from_area')],
 'B gives a point the body with the largest difference': [(F, 'Keyed.best false (pair_one t.near)', 'Keyed.best true (pair_one t.near)'), ('water', 'Keyed.bests false ones differences', 'Keyed.bests true ones differences'), ('water', 'Keyed.is_best false) ones', 'Keyed.is_best true) ones'), ('water', 'Keyed.is_best_def false ones', 'Keyed.is_best_def true ones'), ('water', 'Keyed.same_best false (item ones)', 'Keyed.same_best true (item ones)')],
 'B has SC alone as SC and ST': [(F, 'else count t 2 village + count t 3 village', 'else count t 2 village'), (C, 'then -1 else x2 + x3)', 'then -1 else x2)')],
 'B has no open area': [('results', 'w.opened = above (item t.watersheds i) (covered t (i + 1))', 'w.opened = 0'), (C, 'opened = (if covered < area then area - covered else 0)', 'opened = 0')],
 'B rounds shares to the nearest': [(F, 'Shares.is_share Rounding.Down', 'Shares.is_share Rounding.Nearest'), (C, 'Shares.share_of Rounding.Down', 'Shares.share_of Rounding.Nearest')],
 # the same mistake in both, and the proofs before the laws changed so that they fit it
 'A leaves a missing count out of a sum unless all rows miss it': [('tables', '= 0 || 0 < By_key.sum (row_village t) ((row_gap t) c) village n then -1', '= By_key.sum (row_village t) ((row_gap t) c) village n || (c <> 0 && 10_000_000 < By_key.sum (row_village t) ((row_known t) c) village n) then -1'),
   ('people', 'if l = 0 || 0 < g then -1', 'if l = g || (c <> 0 && 10_000_000 < s) then -1'),
   ('bounds', 'count t c v <= 1_000_000_000_000 && -1 <= count t 0 v', 'count t c v <= 10_000_000 && -1 <= count t 0 v'),
   ('bounds', '\n      && (count t c v = -1 || count t 0 v = -1 || count t c v <= count t 0 v)} =', '} ='),
   ('bounds', '0 <= count t c v && count t c v <= count t 0 v && count', '0 <= count t c v && count t c v <= 10_000_000 && count')],
 'A leaves a missing count out of a sum': [('tables', '= 0 || 0 < By_key.sum (row_village t) ((row_gap t) c) village n then -1', '= 0 || (c <> 0 && 10_000_000 < By_key.sum (row_village t) ((row_known t) c) village n) then -1'),
   ('people', 'if l = 0 || 0 < g then -1', 'if l = 0 || (c <> 0 && 10_000_000 < s) then -1'),
   ('bounds', 'count t c v <= 1_000_000_000_000 && -1 <= count t 0 v', 'count t c v <= 10_000_000 && -1 <= count t 0 v'),
   ('bounds', '\n      && (count t c v = -1 || count t 0 v = -1 || count t c v <= count t 0 v)} =', '} ='),
   ('bounds', '0 <= count t c v && count t c v <= count t 0 v && count', '0 <= count t c v && count t c v <= 10_000_000 && count')],
 'A has no rest for a village that takes no part': [('figures', 'if t.a.carry = 1 || count t 0 village = -1 then -1', 'if t.a.carry = 1 || not (takes_part t village) then -1'),
   ('carry', 'if t.a.carry = 1 || x0 = -1 then -1', 'if t.a.carry = 1 || x0 = -1 || x1 = -1 || x2 = -1 || x3 = -1 then -1'),
   ('carry', 'both_def t k; rest_def t k);', 'both_def t k; rest_def t k; takes_part_def t k);'),
   ('people_laws', 'v <= Iarray.length t.villages && count t 0 v <> -1})', 'v <= Iarray.length t.villages && takes_part t v})'),
   ('people_laws', 'all_got_given t v; rest_def t v;', 'all_got_given t v; rest_def t v; takes_part_def t v;')],
 'A has rest 0 for a village without literate': [('figures', 'then -1 else 100 * count t 0 village - given t village', 'then -1 else if count t 1 village = -1 then 0 else 100 * count t 0 village - given t village'),
   ('carry', 'then -1 else 100 * x0 - g)', 'then -1 else if x1 = -1 then 0 else 100 * x0 - g)'),
   ('people_laws', 'v <= Iarray.length t.villages && count t 0 v <> -1})', 'v <= Iarray.length t.villages && takes_part t v})'),
   ('people_laws', 'all_got_given t v; rest_def t v;', 'all_got_given t v; rest_def t v; takes_part_def t v;')],
 'A carries whole persons only': [('figures', 'then floor (100 * count t c village) area (larger (item t.villages (village - 1)) (overlapped t village))', 'then 100 * floor (count t c village) area (larger (item t.villages (village - 1)) (overlapped t village))'),
   ('carry', 'floor x p (if area < all then all else area)', '100 * floor (count_in t r c k) p (if area < all then all else area)'),
   ('bounds', 'then floor_most (100 * count t c v) p', 'then floor_most (count t c v) p'),
   ('people_laws', 'Bounds.floor_is (100 * count t 0 v) a d; Bounds.Exact.part_def (floor (100 * count t 0 v) a d) d (100 * count t 0 v) a', 'Bounds.floor_most (count t 0 v) a d; Bounds.floor_is (count t 0 v) a d; Bounds.Exact.part_def (floor (count t 0 v) a d) d (count t 0 v) a')],
 'A divides literate, SC and ST by the area of the village alone': [('figures', 'area (larger (item t.villages (village - 1)) (overlapped t village))', 'area (if c = 0 then larger (item t.villages (village - 1)) (overlapped t village) else item t.villages (village - 1))'),
   ('carry', 'floor x p (if area < all then all else area)', 'floor x p (if c = 0 && area < all then all else area)'),
   ('bounds', 'p (larger s (overlapped t v)) else ()', 'p (if c = 0 then larger s (overlapped t v) else s) else ()')],
 'A takes the row with the most literate': [('figures', 'Keyed.best true (row_village t) ((row_count t) 0) place', 'Keyed.best true (row_village t) ((row_count t) 1) place'),
   ('people', 'Columns.column room t (Columns.Row_count 0) n in', 'Columns.column room t (Columns.Row_count 1) n in'),
   ('people', '(row_village t) ((row_count t) 0) place k n', '(row_village t) ((row_count t) 1) place k n'),
   ('people', 'Columns.at t (Columns.Row_count 0) scores i', 'Columns.at t (Columns.Row_count 1) scores i'),
   ('bounds', 'Keyed.best_range true (row_village t) ((row_count t) 0) place', 'Keyed.best_range true (row_village t) ((row_count t) 1) place')],
 'A accepts the same pair twice': [('tables', '(pair_two l (i - 1)) p.one p.two)', '(pair_two l (i - 1)) p.one (p.two + 1))'),
   ('bounds', 'pair_two l (i - 1) < pair_two l i))} =', 'pair_two l (i - 1) <= pair_two l i))} ='),
   ('bounds', 'before_def (pair_one l (i - 1)) (pair_two l (i - 1)) p.one p.two', 'before_def (pair_one l (i - 1)) (pair_two l (i - 1)) p.one (p.two + 1)')],
 'A lets the overlaps exceed a village by twice the slack': [('tables', 'overlapped t (i + 1) <= area + t.a.slack', 'overlapped t (i + 1) <= area + 2 * t.a.slack'),
   ('people', 'item a (i + 1) <= area + slack', 'item a (i + 1) <= area + 2 * slack'),
   ('bounds', 'item t.villages (v - 1) + t.a.slack}', 'item t.villages (v - 1) + 2 * t.a.slack}')],
 'A divides people by the area of the village alone': [('figures', 'area (larger (item t.villages (village - 1)) (overlapped t village))', 'area (item t.villages (village - 1))'),
   ('carry', 'floor x p (if area < all then all else area)', 'floor x p area'),
   ('bounds', 'p (larger s (overlapped t v)) else ()', 'p s else ()'),
   ('people_laws', '(d : {d : int | d = larger (item t.villages (v - 1)) (overlapped t v)})', '(d : {d : int | d = item t.villages (v - 1)})'),
   ('people_laws', 'let d = larger (item t.villages (v - 1)) (overlapped t v) in', 'let d = item t.villages (v - 1) in')],
 'A lets a village without ST take part, with 0': [('figures', '&& 0 <= count t 2 village && 0 <= count t 3 village', '&& 0 <= count t 2 village'),
   ('carry', '&& 0 <= count_in t r 2 k && 0 <= count_in t r 3 k', '&& 0 <= count_in t r 2 k'),
   ('figures', 'if takes_part t (overlap_village t i) then portion', 'if takes_part t (overlap_village t i) && count t c (overlap_village t i) <> -1 then portion'),
   ('carry', '      if takes t r k then begin', '      if takes t r k && count_in t r c k <> -1 then begin'),
   ('bounds', 'v <= Iarray.length t.villages && takes_part t v})', 'v <= Iarray.length t.villages && takes_part t v && count t c v <> -1})'),
   ('bounds', '  if takes_part t v then begin', '  if takes_part t v && count t c v <> -1 then begin'),
   ('people_laws', '  opened t; overlaps_right_def t;\n  let s =', '  opened t; overlaps_right_def t; takes_part_def t v;\n  let s ='),
   ('people_laws', '  opened t; given_def t v; home_def t v;', '  opened t; given_def t v; home_def t v; takes_part_def t v;')],
 'A takes the village with the highest number with shared 0': [('figures', 'Keyed.best false (pair_one t.work_villages) (pair_two t.work_villages) (pair_two t.work_villages) (i + 1)', 'Keyed.best true (pair_one t.work_villages) (pair_two t.work_villages) (pair_two t.work_villages) (i + 1)'),
   ('works', 'Keyed.bests false ones twos twos', 'Keyed.bests true ones twos twos'),
   ('works', '(((Keyed.is_best false) ones) twos) twos)', '(((Keyed.is_best true) ones) twos) twos)'),
   ('works', 'Keyed.is_best_def false ones twos twos', 'Keyed.is_best_def true ones twos twos'),
   ('works', 'Keyed.same_best false (item ones)', 'Keyed.same_best true (item ones)'),
   ('works', 'Keyed.best_range false', 'Keyed.best_range true'),
   ('works', 'let b = Keyed.best false', 'let b = Keyed.best true'),
   ('works_laws', 'Keyed.best_range false (pair_one l)', 'Keyed.best_range true (pair_one l)'),
   ('works_laws', 'Keyed.best false (pair_one l)', 'Keyed.best true (pair_one l)'),
   ('works_laws', 'Totals.no_line false (pair_one l)', 'Totals.no_line true (pair_one l)')],
 'A has a depth in tenths of a metre': [('figures', '(if 1 <= floor p.capacity (unit * 1_000) p.depth then floor p.capacity (unit * 1_000) p.depth else -1)', '(if 1 <= floor p.capacity (unit * 100) p.depth then floor p.capacity (unit * 100) p.depth else -1)'),
   ('bounds', 'unit * 1_000', 'unit * 100', 4)],
 'A compares a body with the area plus 1': [('figures', 'else apart (item t.bodies (body - 1)) (point_area t i)', 'else apart (item t.bodies (body - 1)) (point_area t i + 1)'),
   ('water', 'else if b < a then a - b else b - a', 'else (let h = a + 1 in if b < h then h - b else b - h)'),
   ('water', 'apart_def b a)', 'apart_def b (a + 1))'),
   ('bounds', 'apart_def b a', 'apart_def b (a + 1)')],
 'A accepts 101 years': [('tables', 'a.last_year - a.first_year + 1 <= 100', 'a.last_year - a.first_year <= 100'),
   ('works', 'n <= 100})', 'n <= 101})', 2),
   ('works_meaning', 'y <= 100 && 8', 'y <= 101 && 8'),
   ('works_meaning', 'y < 100', 'y < 101', 2),
   ('works', '800', '808', 13),
   ('works_laws', '800', '808', 6),
   ('columns', '800 *', '808 *', 2),
   ('columns', '+ 800', '+ 808', 2),
   ('writing', '800', '808', 12),
   ('reading', '800 * regions + 800', '808 * regions + 808'),
   ('answer', 'm <= 8_000_800', 'm <= 8_080_808'),
   ('answer', '800 * k + 800', '808 * k + 808')],
 # the format, the lengths, and what [Answer.run] does
 'C reads ST for SC': [('reading', 'r_sc = get w (j + 3); r_st = get w (j + 4)', 'r_st = get w (j + 3); r_sc = get w (j + 4)')],
 'C reads shared and unknown in the wrong order': [('reading', 'unknown = get w 5; shared = get w 6;', 'shared = get w 5; unknown = get w 6;')],
 'C writes double for open': [('writing', '| 2 -> w.opened |', '| 2 -> w.doubled |')],
 'C writes SC and ST of villages in the wrong order': [('writing', '| 20 -> x.living.sc | 21 -> x.living.st\n', '| 20 -> x.living.st | 21 -> x.living.sc\n')],
 'C writes 0 villages for a body without a watershed': [('writing', '33 -> x.in_villages', '33 -> (if x.in_watersheds = 0 then 0 else x.in_villages)')],
 'C writes one body too many': [('writing', '      Fill.tabulate ((body_cell a) line) (Iarray.length a) (fun i ->\n        let x', '      Fill.tabulate ((body_cell a) line) (Iarray.length a + 1) (fun i -> if i = Iarray.length a then 7 else\n        let x'),
   ('writing', 'let v = match line with 32 -> x.in_watersheds | 33 -> x.in_villages | _ -> x.point in\n        ghost_ (Vox_iarray.at_get a i; body_cell_def a line i v; of_body_def line x); v) (Keyed.space room (Iarray.length a))', 'let v = match line with 32 -> x.in_watersheds | 33 -> x.in_villages | _ -> x.point in\n        ghost_ (Vox_iarray.at_get a i; body_cell_def a line i v; of_body_def line x); v) (Keyed.space room (Iarray.length a + 1))')],
 'C writes one point too many': [('writing', 'Fill.tabulate (same_cell a) (Iarray.length a) (fun i ->', 'Fill.tabulate (same_cell a) (Iarray.length a + 1) (fun i -> if i = Iarray.length a then 7 else'),
   ('writing', 'v) (Keyed.space room (Iarray.length a))\n\nlet (totals', 'v) (Keyed.space room (Iarray.length a + 1))\n\nlet (totals')],
 'B has no line for any body': [('results', 'Iarray.length r.bodies = Iarray.length t.bodies && Fill.every (is_body t) r.bodies 0 (Iarray.length t.bodies)', 'Iarray.length r.bodies = 0 && Fill.every (is_body t) r.bodies 0 0'),
   ('whole', '  let r = { watersheds; watershed_works;', '  let bodies = Vox_iarray.sub bodies 0 0 in ghost_ (Fill.every_def (is_body t) bodies 0 0);\n  let r = { watersheds; watershed_works;'),
   ('water_meaning', 'Fill.every_at (is_body t) r.bodies i 0 (Iarray.length t.bodies)', 'Fill.every_at (is_body t) r.bodies i 0 0', 2)],
 'C does not end for 5 points': [('answer', 'let run (w : words)', 'let rec spin (w : words) : {a : answer | is_answer w a} = spin w\n\nlet run (w : words)'),
   ('answer', 'match f with Answer a -> a | Go_on s -> answer_in w (rooms w s)', 'match f with Answer a -> a | Go_on s -> if s.points = 5 then spin w else answer_in w (rooms w s)')],
 'C raises for 5 points': [('answer', 'match f with Answer a -> a | Go_on s -> answer_in w (rooms w s)', 'match f with Answer a -> a | Go_on s -> if s.points = 5 then raise Not_found else answer_in w (rooms w s)')],
 'C raises for 3 watersheds': [('answer', 'match f with Answer a -> a | Go_on s -> answer_in w (rooms w s)', 'match f with Answer a -> a | Go_on s -> if s.watersheds = 3 then failwith "too long" else answer_in w (rooms w s)')],
 'C raises when a check fails': [('answer', 'match f with Answer a -> a | Go_on s -> answer_in w (rooms w s)', 'match f with Answer a -> a | Go_on s -> (match answer_in w (rooms w s) with Answered { outcome = Refused _; _ } -> failwith "refused" | a -> a)')],
 'B reads ST for SC': [('format', 'r.r_sc = item w (j + 3) && r.r_st = item w (j + 4)', 'r.r_sc = item w (j + 4) && r.r_st = item w (j + 3)'),
   ('reading', 'r_sc = get w (j + 3); r_st = get w (j + 4)', 'r_sc = get w (j + 4); r_st = get w (j + 3)')],
 'B reads shared and unknown in the wrong order': [('format', 'a.unknown = item w 5 && a.shared = item w 6', 'a.unknown = item w 6 && a.shared = item w 5'),
   ('reading', 'unknown = get w 5; shared = get w 6;', 'unknown = get w 6; shared = get w 5;')],
 'B writes double for open': [('format', '| 2 -> w.opened | 3 -> w.doubled', '| 2 -> w.doubled | 3 -> w.opened'),
   ('writing', '| 2 -> w.opened | 3 -> w.doubled', '| 2 -> w.doubled | 3 -> w.opened')],
 'B writes counted for outside': [('format', '| 3 -> n.outside | _ -> n.counted', '| 3 -> n.counted | _ -> n.outside'),
   ('writing', '| 3 -> n.outside | _ -> n.counted', '| 3 -> n.counted | _ -> n.outside')],
 'B reads the watersheds of the bodies for the villages': [('format', 'pairs_are w (start w 7) t.body_watersheds\n  && pairs_are w (start w 8) t.body_villages', 'pairs_are w (start w 8) t.body_watersheds\n  && pairs_are w (start w 7) t.body_villages'),
   ('reading', 'body_watersheds = read_pairs w 7 p.pairs; body_villages = read_pairs w 8 p.pairs', 'body_watersheds = read_pairs w 8 p.pairs; body_villages = read_pairs w 7 p.pairs'),
   ('answer', 'pairs_are_def w (start w 7) tables.body_watersheds; pairs_are_def w (start w 8) tables.body_villages', 'pairs_are_def w (start w 8) tables.body_watersheds; pairs_are_def w (start w 7) tables.body_villages')],
 'D says nothing about numbers after the last table': [('format', 'start w 11 = Iarray.length w', '0 <= start w 11')],
 'D lets every input be malformed': [('format', ' && not (well_formed w)\n', '\n')],
 'D says nothing about the lines of an answer': [('format', ' && is_output x.outcome x.lines', '')],
 'D does not tie the tables to the words': [('format', ' && is_tables w x.tables', '')],
 'C names open and double the wrong way round': [('run', '"open"; "double"', '"double"; "open"')],
 'C names both numbers of works the wrong way round': [('run', '"watershed_numbers"; "village_numbers"', '"village_numbers"; "watershed_numbers"')],
 'C takes 0x10 and 1_000 for numbers': [('run', 'if !good then int_of_string_opt s', 'if !good || true then int_of_string_opt s')],
 'C wraps numbers that are too large': [('run', 'if !good then int_of_string_opt s else None', "if !good then Some (String.fold_left (fun n c -> if c = '-' then n else 10 * n + Char.code c - 48) 0 s * (if s.[0] = '-' then -1 else 1)) else None")],
}

def run(args, cwd): return subprocess.run(args, cwd=cwd, capture_output=True, text=True, stdin=subprocess.DEVNULL)

def one(item):
    name, changes = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem in OTHER + OWN: shutil.copy(f, t)
        for m in OWN + ['edges', 'run']: shutil.copy(here.parent/'library/by_key.ml' if m == 'by_key' else here/f'{m}.ml', t)
        first = len(OWN)
        for part, a, b, *times in changes:
            p = t/f'{part}.ml'; s = p.read_text(); want = times[0] if times else 1
            if s.count(a) != want: return name, None, f'the text to change is there {s.count(a)} times in {part}: {a}'
            p.write_text(s.replace(a, b))
            if part in OWN: first = min(first, OWN.index(part))
        voxc = str(here.parent/'areas/voxc')
        for m in OWN[first:]:
            r = run(['perl', '-e', 'alarm 200; exec @ARGV', voxc, '-c', m + '.ml'], t); text = r.stdout + r.stderr
            if r.returncode:
                proof = 'could not be proved' in text or 'timed out' in text or r.returncode < 0
                where = re.findall(r'File "(\w+)\.ml", lines? (\d+)', re.sub(r'(?s)File "[^"]*", lines? [\d-]+, [^\n]*\n(?:(?!File ").)*?Warning.*?(?=File "|\Z)', '', text))
                law = ''
                if where and where[0][0] == m:
                    for l in (t/f'{m}.ml').read_text().split('\n')[:int(where[0][1])]:
                        g = re.match(r'let (?:rec )?\(?(\w+)', l); law = g[1] if g else law
                return name, ('a law, ' if m in LAWS else 'the code, ') + m + '.' + law + ('' if 'could not' in text else ' (no answer in time)') if proof else None, text
        for main, out in ('edges', 'edges'), ('run', 'villages'):
            r = run([voxc] + [m + '.cmx' for m in OTHER + OWN] + [main + '.ml', '-o', out], t)
            if r.returncode: return name, None, r.stdout + r.stderr
        for args in ['./edges'], [sys.executable, '-B', str(here/'examples.py'), './villages']:
            r = run(args, t)
            if r.returncode: return name, 'an example: ' + r.stdout.split('\n')[0][:90], r.stdout + r.stderr
        return name, '', ''

if __name__ == '__main__':
    wanted = {n: c for n, c in CHANGES.items() if not sys.argv[1:] or any(a in n for a in sys.argv[1:])}
    name, by, text = one(('nothing changed', []))
    if by != '': sys.exit('the unchanged files are rejected:\n' + text[:600])
    print('accepted: nothing changed'); bad = 0
    with ThreadPoolExecutor(2) as pool:
        for name, by, text in pool.map(one, wanted.items()):
            bad += not by
            print(f'{name}: {by}' if by else f'ACCEPTED {name}' if by == '' else f'OTHER ERROR {name}: {text[:500]}', flush=True)
    print(f'{len(wanted) - bad} of {len(wanted)} rejected'); sys.exit(bad > 0)

"""Deliberate mistakes. Vox has to reject each, with a proof that fails. A mistake in a definition that
the code runs, or one in BOTH, can only break a law or an example. Needs `build.sh` first."""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/indicators'
ALL = [p.rsplit('/', 1)[1] for p in (here/'order.txt').read_text().split()]
PARTS = [p.split('/')[1] for p in (here/'order.txt').read_text().split() if p.startswith('indicators/')]
VOX = {
 # rounding
 'rounds halves down': ('exact', 'let q = (of_int 2 * a + b) /', 'let q = (of_int 2 * a + b - of_int 1) /'),
 'does not round': ('exact', 'let q = (of_int 2 * a + b) / (of_int 2 * b) in', 'let q = a / b in'),
 'definition rounds halves down': ('exact', '<= of_int 2 * a + b && of_int 2 * a + b < ', '< of_int 2 * a + b && of_int 2 * a + b <= '),
 'takes a quotient that does not fit': ('exact', '(b : {b : positive | of_int (-4_000_000_000_000_000_000) * b <= a && a <= of_int 4_000_000_000_000_000_000 * b})', '(b : positive)'),
 # trend: the code runs the definition
 'counts equal values as a rise': ('tools', 'if item a i < item a j then 1', 'if item a i <= item a j then 1'),
 'takes a fall for a rise': ('tools', 'else if item a j < item a i then -1 else 0', 'else if item a j < item a i then 1 else 0'),
 'leaves out the correction for ties': ('tools', '= Bigint.sub (spread (Means.count r a 0 n)) (ties r a n n)', '= spread (Means.count r a 0 n)'),
 'counts a group once for each value': ('tools', 'known r a (i - 1) && alike r a (item a (i - 1)) (i - 1) = 0 then', 'known r a (i - 1) then'),
 'takes 2t + 6 for 2t + 5': ('tools', 'of_int 2 * of_int t + of_int 5', 'of_int 2 * of_int t + of_int 6'),
 'leaves out the correction for continuity': ('tools', '((size - of_int 1) * (size - of_int 1))', '(size * size)'),
 'takes 1 off a negative S': ('tools', '~- (of_int s) else', '~- (of_int s) + of_int 2 else'),
 'calls equality a trend': ('tools', '* of_int 100_000_000 <= of_int crit * v', '* of_int 100_000_000 < of_int crit * v'),
 'tests four values': ('tools', 'if Means.count r a 0 n < 5 then', 'if Means.count r a 0 n < 4 then'),
 # slope: definition
 'takes the distance 1 for every pair': ('tools', 'steps = q - (p - 1) } :: row', 'steps = 1 } :: row'),
 'sorts from the largest': ('tools', 'if less y x then y ::', 'if less x y then y ::'),
 'takes the sum of the two in the middle': ('tools', '(of_int 2 * (of_int x.steps * of_int y.steps))', '(of_int x.steps * of_int y.steps)'),
 'takes the place after the middle': ('tools', 'nth (sort l) ((m - of_int 1) / of_int 2)', 'nth (sort l) ((m + of_int 1) / of_int 2)'),
 'gives the median, not 100 times it': ('tools', 'Exact.is_r (of_int 100 * of_int x.rise)', 'Exact.is_r (of_int 1 * of_int x.rise)'),
 # slope: code
 'counts the quotients below the spot': ('slope', '(if there && (y - x) * 67_600 <= t then', '(if there && (y - x) * 67_600 < t then'),
 'counts a missing value': ('slope', '(if there && (y - x) * 67_600 <= t then', '(if (y - x) * 67_600 <= t then'),
 'forgets a step': ('slope', 'count_row top r a v q y (p - 1) (t + v)', 'count_row top r a v q y (p - 1) t'),
 'goes to the wrong half': ('slope', 'if count top r a n v <= k then', 'if count top r a n v < k then'),
 'takes any quotient below the spot': ('slope', 'if there && wide <= t && t - (q - (p - 1)) < wide then', 'if there && wide <= t then'),
 'takes the upper one twice': ('slope', 'let x = at_place top r a n (h - 1) low in', 'let x = at_place top r a n h low in'),
 'takes a grid that is too coarse': [('sorted', '67_600', '30_000')],
 'allows values that overflow the products': ('slope', 't <= 100_000_000_000}', 't <= 200_000_000_000}'),
 'allows 300 places': ('slope', 'type length = {n : int | 0 <= n && n <= 260}', 'type length = {n : int | 0 <= n && n <= 300}'),
 # means and shares
 'divides the mean by all years': ('report', 'rain_mean = Means.mean_of Rounding.Nearest water i.rain 0 i.n i.least missing', 'rain_mean = Means.mean_of Rounding.Nearest water i.rain 0 i.n i.n missing'),
 'gives the runoff for the rain': ('report', 'rain_mean = Means.mean_of Rounding.Nearest water i.rain', 'rain_mean = Means.mean_of Rounding.Nearest water i.runoff'),
 'wants more dates for the mean of NDVI': ('report', 'green i.ndvi 0 i.k 1 missing', 'green i.ndvi 0 i.k i.least missing'),
 'ignores the least number of years of rain': ('report', 'if how_many ((both_present kharif) rain) n < least then', 'if how_many ((both_present kharif) rain) n < 1 then'),
 'turns the kharif share round': ('report', 'Shares.Per_ten_thousand rains kharif rain 0 n missing in', 'Shares.Per_ten_thousand rains rain kharif 0 n missing in'),
 'multiplies areas in 63 bits': ('report', 'let q = Exact.r_of (of_int 1_000_000 * of_int sum)', 'let q = Exact.r_of (of_int (Stdlib.( * ) 1_000_000 sum))'),
 'gives a share of 0 without farmland': ('report', 'let q = Bigint.of_int missing in ghost_', 'let q = Bigint.of_int 0 in ghost_'),
 'divides by the farmland of one year': ('report', '(of_int count * of_int farmland) in\n', '(of_int farmland) in\n'),
 'swaps two crops': ('report', 'one_share = land_share_of i.one', 'one_share = land_share_of i.two'),
 # drought, spells, onset
 'gives the mean spell in whole weeks': ('report', 'Rounding.divide Rounding.Nearest (10_000 * s) count', 'Rounding.divide Rounding.Nearest s count'),
 'swaps the first and the last onset': ('report', 'onset_first = onset_at false', 'onset_first = onset_at true'),
 'ignores weeks': ('report', 'i.labels i.n i.least i.weeks i.sure', 'i.labels i.n i.least 5 i.sure'),
 'ignores peak': ('report', 'i.labels i.n i.least i.peak', 'i.labels i.n i.least 0'),
 'takes the least score for the largest': ('report_spec', 'Best.best { Best.largest = true; tie = Best.First; range = r } score', 'Best.best { Best.largest = false; tie = Best.First; range = r } score'),
 'gives April 31 days': ('report_spec', '| 1 | 3 | 5 | 7 | 8 | 10 | 12 -> 31 | 4 | 6', '| 1 | 3 | 4 | 5 | 7 | 8 | 10 | 12 -> 31 | 6'),
 'takes the latest onset for the first': ('report_spec', '{ Best.largest = last; tie', '{ Best.largest = not last; tie'),
 # lists for a trend
 'starts the running total in the second year': ('report', 'Means.total_of change storage 0 (y + 1)', 'Means.total_of change storage (if y > 0 then 1 else 0) (y + 1)'),
 'skips a gap in the running total': ('report_spec', 'v = Means.total change storage 0 (y + 1) missing', 'v = Means.sum change storage 0 (y + 1)'),
 'takes the trend of the change for level 1': ('report', 'else trend totals running i.n i.crit', 'else trend change i.storage i.n i.crit'),
 'ignores drop': ('report', 'else line_of 30_000 crops i.intensity (i.n - i.drop) i.crit', 'else line_of 30_000 crops i.intensity i.n i.crit'),
 'takes every date for by = 1': ('report', 'else line_of 1_000_000 green yearly i.n i.crit in', 'else line_of 1_000_000 green i.ndvi i.k i.crit in'),
 'ignores dates': ('report', 'if 0 < count && i.dates <= count then', 'if 0 < count then'),
 'takes the NDVI of the year before': ('report', 'Rounding.divide Rounding.Nearest (year_sum i (y + 1)) count', 'Rounding.divide Rounding.Nearest (year_sum i y) count'),
 # what is refused
 'refuses nothing': ('report', 'if not (valid i) then None', 'if false then None'),
 'refuses everything': ('report', 'if not (valid i) then None', 'if true then None'),
 'allows 300 dates': ('report_spec', 'between 0 260 i.k', 'between 0 300 i.k'),
 'allows 200 years': ('report_spec', 'between 1 100 i.n', 'between 1 200 i.n'),
 'allows 54 labels': ('report_spec', 'Iarray.length l <= 53', 'Iarray.length l <= 54'),
 # definitions that the code runs
 'counts a year with an unknown week': ('report_spec', '0 < Iarray.length l && Fill.every is_class l 0 (Iarray.length l)', '0 < Iarray.length l'),
 'counts a year without labels as a good one': ('report_spec', '0 < Iarray.length l && Fill.every', 'Fill.every'),
 'takes mild weeks for moderate ones': ('report_spec', 'fun labels weeks y ->\n  known_year labels y && weeks <= weeks_of labels 2 y', 'fun labels weeks y ->\n  known_year labels y && weeks <= weeks_of labels 1 y'),
 'takes more than weeks for at least': ('report_spec', 'known_year labels y && weeks <= weeks_of', 'known_year labels y && weeks < weeks_of'),
 'counts up to 3 drought years': ('report_spec', 'if d < 2 then d else 2', 'if d < 3 then d else 3'),
 'is sure of an unknown year': ('report_spec', 'up_to_two (d + u) <> up_to_two d', 'up_to_two d <> up_to_two d'),
 'turns peak round': ('report_spec', 'else if peak = 0 then largest', 'else if peak = 1 then largest'),
 'gives the last onset as a day number': ('report_spec', 'then missing else item onset (onset_year last onset n)', 'then missing else day_number onset (onset_year last onset n)'),
 'counts the range with both ends': ('report_spec', 'else day_number onset (onset_year true onset n) - day_number', 'else 1 + day_number onset (onset_year true onset n) - day_number'),
 'allows an onset in February': ('report_spec', '0 <= v && between 3 12 (month_of v)', '0 <= v && between 2 12 (month_of v)'),
 'lets the season fall': ('report_spec', '(i = 0 || item season (i - 1) <= v)', '(i = 0 || item season (i - 1) <> v + 5)'),
 # what is refused
 'refuses more than two crops a year': ('report_spec', 'crops : {r : Means.small | r.low = 0 && r.high = 30_000} = let r = { low = 0; high = 30_000 }', 'crops : {r : Means.small | r.low = 0 && r.high = 20_000} = let r = { low = 0; high = 20_000 }'),
 'does not check kharif': ('report_spec', 'list_of water i.kharif i.n && ', ''),
 # characters and the format
 'reads a tab as no blank': ('digits', 'c = 32 || c = 10 || c = 9 || c = 13  (*', 'c = 32 || c = 10 || c = 13  (*'),
 'takes a minus inside a number': ('digits', '| Minus | Digits _ -> Wrong)', '| Minus -> Wrong | Digits (_, size) -> numbers (Digits (true, size)) rest)'),
 'takes a minus alone for 0': ('digits', '| Sign -> { back; count; wrong = true }\n     | Figures', '| Sign -> { back; count; wrong = false }\n     | Figures'),
 'loses the last number': ('digits', '{ back = v :: back; count = Bigint.add 1Z count; wrong = false }', '{ back; count; wrong = false }'),
 'writes the digits from the last to the first': ('digits', 'if v < 10 then c :: rest else small_digits (Int.Refined.div v 10) (c :: rest)', 'if v < 10 then c :: rest else c :: small_digits (Int.Refined.div v 10) rest'),
 'takes a list one word too long': ('program', '0 <= n && n < Iarray.length w - k then', '0 <= n && n <= Iarray.length w - k then'),
 'goes on behind malformed words': ('program', '| Nothing -> ghost_ (outcome_def w k [] k;', '| Nothing when k + 1 < Iarray.length w -> answer w room (k + 1) n\n    | Nothing -> ghost_ (outcome_def w k [] k;'),
 'stops after one watershed': ('program', 'let later = answer w room next (n + 1) in', 'let later = { all = []; at = next; of_cases = ghost_ [] } in'),
 'gives every watershed the same number': ('program', 'answer w room next (n + 1)', 'answer w room next n'),
 'says that a text was read to its end': ('program', 'whole = not s.wrong && o.at = Iarray.length words', 'whole = not s.wrong'),
 'lets the text stop anywhere': ('program', '| [] -> stop = k && (k = Iarray.length w || start w k 13 = -1)', '| [] -> stop = k'),
 'asks nothing of a refusal': ('program', 'None -> not (accepted c.input)', 'None -> true'),
}
# The same mistake in the definition and in the code, at every place. The second definition in `plain*.ml` is
# what stands in the way.
BOTH = {
 'takes 101 times the median': [('tools', 'of_int 100 *', 'of_int 101 *'),
  ('slope', 'of_int 100 *', 'of_int 101 *'),
  ('laws', 'of_int 100 *', 'of_int 101 *'),
  ('plain_slope', 'of_int 100 *', 'of_int 101 *')],
 'takes the share of land in tenths of the unit': [('report_spec', 'of_int 1_000_000 * of_int sum', 'of_int 100_000 * of_int sum'),
  ('report', 'of_int 1_000_000 * of_int sum', 'of_int 100_000 * of_int sum'),
  ('laws', 'of_int 1_000_000 * of_int sum', 'of_int 100_000 * of_int sum')],
 'takes the kharif share in thousandths': [('report_spec', 'Shares.Per_ten_thousand', 'Shares.Per_thousand'),
  ('report', 'Shares.Per_ten_thousand', 'Shares.Per_thousand'),
  ('laws', 'Shares.Per_ten_thousand', 'Shares.Per_thousand')],
 'gives the mean spell in thousandths': [('report_spec', '(10_000 * Means.sum', '(1_000 * Means.sum'),
  ('report', '(10_000 * s)', '(1_000 * s)'),
  ('laws', '(10_000 * Means.sum', '(1_000 * Means.sum')],
 'takes the NDVI of the next year': [('report_spec', 'year_sum i (y + 1)', 'year_sum i (y + 2)'),
  ('report', 'year_sum i (y + 1)', 'year_sum i (y + 2)')],
 'takes the total of the year before': [('report_spec', 'storage 0 (y + 1) missing', 'storage 0 y missing'),
  ('report', 'storage 0 (y + 1) missing', 'storage 0 y missing')],
 'leaves out one year fewer': [('report_spec', '(i.n - i.drop)', '(i.n - i.drop + 1)'),
  ('report', '(i.n - i.drop)', '(i.n - i.drop + 1)'),
  ('laws', '(i.n - i.drop)', '(i.n - i.drop + 1)')],
 'swaps rain and runoff': [('report_spec', 'water i.rain 0 i.n i.least', 'water i.runoff 0 i.n i.least'),
  ('report', 'water i.rain 0 i.n i.least', 'water i.runoff 0 i.n i.least'),
  ('laws', 'water i.rain 0 i.n i.least', 'water i.runoff 0 i.n i.least')],
 'takes one year of rain for enough': [('report_spec', 'how_many ((both_present kharif) rain) n < least', 'how_many ((both_present kharif) rain) n < 1'),
  ('report', 'how_many ((both_present kharif) rain) n < least', 'how_many ((both_present kharif) rain) n < 1'),
  ('laws', 'how_many ((both_present kharif) rain) n < least', 'how_many ((both_present kharif) rain) n < 1')],
 'reads a number beyond 63 bits as 0, also in the definition': [('digits', 'then -4_611_686_018_427_387_904 else if v > of_int 4_611_686_018_427_387_903 then 4_611_686_018_427_387_903', 'then -4_611_686_018_427_387_904 else if v > of_int 4_611_686_018_427_387_903 then 0'),
  ('digits', 'small = -4_611_686_018_427_387_904 then 4_611_686_018_427_387_903 else -small', 'small = -4_611_686_018_427_387_904 then 0 else -small')],
 'reads sure and peak in the other order': [('format', 'One i.sure; One i.peak', 'One i.peak; One i.sure'), ('format', 'i.sure = item w (k + 7) && i.peak = item w (k + 8)', 'i.peak = item w (k + 7) && i.sure = item w (k + 8)'),
  ('format_facts', 'let m8 = One i.peak :: m9 in let m7 = One i.sure :: m8 in', 'let m8 = One i.sure :: m9 in let m7 = One i.peak :: m8 in'), ('program', 'sure = get 7; peak = get 8', 'sure = get 8; peak = get 7')],
 'reads two before one': [('format', 'Row i.one; Row i.two', 'Row i.two; Row i.one'), ('format', 'row_is w (start w k 5) i.one && row_is w (start w k 6) i.two', 'row_is w (start w k 6) i.one && row_is w (start w k 5) i.two'),
  ('format_facts', 'let l6 = Row i.two :: l7 in let l5 = Row i.one :: l6 in', 'let l6 = Row i.one :: l7 in let l5 = Row i.two :: l6 in'),
  ('format_facts', 'row_same w (start w k 5) i.one j.one; row_same w (start w k 6) i.two j.two', 'row_same w (start w k 6) i.one j.one; row_same w (start w k 5) i.two j.two'),
  ('program', 'one = read_row w s5; two = read_row w s6', 'one = read_row w s6; two = read_row w s5')],
 'gives the last onset the name of the first': [('format', 'small "onset_first" r.onset_first', 'small "onset_first" r.onset_last'), ('format_facts', '"onset_first" -> small r.onset_first', '"onset_first" -> small r.onset_last'),
  ('format_facts', 'small_def "onset_first" r.onset_first', 'small_def "onset_first" r.onset_last')],
 'writes nothing for a refusal, also in the law': [('format', '| None -> [{ name = "refused"; value = None }]', '| None -> []'),
  ('format_facts', 'value = Some (Bigint.of_int number) }; { name = "refused"; value = None }]', 'value = Some (Bigint.of_int number) }]')],
 'begins with watershed 0': [('program', 'pages 1 cases', 'pages 0 cases'), ('program', 'answer words room 0 1', 'answer words room 0 0'),
  ('one_output', 'r.words 0 1 r.cases', 'r.words 0 0 r.cases')],
}
# The changes of the first reviewer, by their numbers. 5, 6 and 47 were made in the unproved runner of an earlier
# version and are made here where that work is done.
REVIEW_1 = {
 '1 refuses more than ten years': [
  ('report', 'if not (valid i) then None', 'if not (valid i) || (i.n > 10 && i.n < 100) then None')],
 '2 gives a spell_max of 0 as missing': [
  ('report', 'spell_max = spell_max i.spell i.n i.least;', 'spell_max = (let m = spell_max i.spell i.n i.least in if m = 0 then missing else m);')],
 '3 turns peak off when sure is 1': [
  ('report', 'drought_weeks = drought_weeks i.labels i.n i.least i.peak;', 'drought_weeks = drought_weeks i.labels i.n i.least (if i.sure = 1 then 0 else i.peak);')],
 '4 leaves the first yearly mean open': [
  ('report', '(* {1 The report} *)', 'let (first_loose @ total) (i : {i : input | 0 <= i.k && i.k <= 260}) (n : {n : years | 1 <= n}) (t : {t : int iarray | Iarray.length t = n && Fill.every (is_year_mean i) t 0 n}) :\n    {t : int iarray | Iarray.length t = n && Fill.every (is_year_mean i) t 1 n} =\n  let v = year_mean_of { i with dates = 1 } 0 in\n  ghost_ (Fill.every_def (is_year_mean i) t 0 n; Fill.keeps (is_year_mean i) t 1 n 0 v; Vox_iarray.updated_length t 0 v);\n  Borrow_iarray.Owned_array.into_iarray (Borrow_iarray.Owned_array.set (Borrow_iarray.Owned_array.of_iarray t) 0 v)\n\n(* {1 The report} *)'),
  ('report', 'let yearly = yearly_of i i.n i.rain in', 'let yearly = first_loose i i.n (yearly_of i i.n i.rain) in')],
 '5 swaps the shares of two and three crops': [
  ('format', '{ name = "two_share"; value = Some r.two_share }; { name = "three_share"; value = Some r.three_share }', '{ name = "two_share"; value = Some r.three_share }; { name = "three_share"; value = Some r.two_share }')],
 '6 reads a number beyond 63 bits as 0': [
  ('digits', 'small = -4_611_686_018_427_387_904 then 4_611_686_018_427_387_903 else -small', 'small = -4_611_686_018_427_387_904 then 0 else -small')],
 # 7 gives the value 1/1 for 0/1 in a branch that is proved never to run, so no result changes and it has no place here.
 '8 goes to the wrong half': [
  ('slope', 'if count top r a n v <= k then halve', 'if count top r a n v < k then halve')],
 '9 takes the wrong neighbour of the middle': [
  ('slope', 'let y = at_place top r a n h (x.v - 1) in', 'let y = at_place top r a n (h - 1) (x.v - 1) in')],
 '10 swaps the crops of three': [
  ('report', 'three_share = land_share_of i.three', 'three_share = land_share_of i.two')],
 '11 rounds shares down': [
  ('report', 'Ratios.share_of Rounding.Nearest', 'Ratios.share_of Rounding.Down')],
 '12 starts the running total a year late': [
  ('report', 'Means.total_of change storage 0 (y + 1) missing', 'Means.total_of change storage 0 y missing')],
 '13 ignores drop': [
  ('report', 'line_of 30_000 crops i.intensity (i.n - i.drop) i.crit', 'line_of 30_000 crops i.intensity i.n i.crit')],
 '14 turns by round': [
  ('report', 'if i.by = 0 then line_of', 'if i.by = 1 then line_of')],
 '15 swaps the onsets': [
  ('report', 'onset_first = onset_at false', 'onset_first = onset_at true')],
 '16 ignores crit for cropping': [
  ('report', 'i.drop) i.crit\n\n', 'i.drop) 384_145_882\n\n')],
 '17 wants more dates for the mean of NDVI': [
  ('report', 'green i.ndvi 0 i.k 1 missing', 'green i.ndvi 0 i.k i.least missing')],
 '18 refuses a mean of exactly least spells': [
  ('report', 'if count < least then begin ghost_ (is_spell', 'if count <= least then begin ghost_ (is_spell')],
 '19 ignores dates': [
  ('report', 'if 0 < count && i.dates <= count then', 'if 0 < count then')],
 '20 does not check farmland, labels and onset': [
  ('report', 'if not (valid i) then None', 'if not (between 1 100 i.n && between 0 260 i.k && good_arguments i && good_lists i) then None')],
 '21 compares with a missing value': [
  ('tools', 'if known r a i && known r a j then', 'if known r a j then')],
 '22 counts missing values in V': [
  ('tools', '(spread (Means.count r a 0 n))', '(spread n)')],
 '23 tests four values': [
  ('tools', '0 n < 5 then missing', '0 n < 4 then missing')],
 '24 allows a longer season': [
  ('report_spec', 'Iarray.length i.season = i.k &&', 'i.k <= Iarray.length i.season &&')],
 '25 allows more labels than years': [
  ('report_spec', 'Iarray.length i.labels = i.n &&', 'i.n <= Iarray.length i.labels &&')],
 '26 allows more onsets than years': [
  ('report_spec', 'Iarray.length i.onset = i.n &&', 'i.n <= Iarray.length i.onset &&')],
 '27 takes the mean of rain for the runoff': [
  ('report_spec', 'water i.runoff 0 i.n', 'water i.rain 0 i.n'),
  ('report', 'water i.runoff 0 i.n', 'water i.rain 0 i.n')],
 '28 takes one crop for two': [
  ('report_spec', 'is_land_share i.two', 'is_land_share i.one'),
  ('report', 'land_share_of i.two', 'land_share_of i.one')],
 '29 ignores crit for rain': [
  ('report_spec', 'trend water i.rain i.n i.crit', 'trend water i.rain i.n 384_145_882'),
  ('report', 'trend water i.rain i.n i.crit', 'trend water i.rain i.n 384_145_882')],
 '30 asks least dates of the mean of NDVI': [
  ('report_spec', 'green i.ndvi 0 i.k 1 missing', 'green i.ndvi 0 i.k i.least missing'),
  ('report', 'green i.ndvi 0 i.k 1 missing', 'green i.ndvi 0 i.k i.least missing')],
 '31 counts one unknown year too many': [
  ('report_spec', 'n - how_many (known_year labels) n in', 'n - how_many (known_year labels) n + 1 in')],
 '32 gives August 30 days': [
  ('report_spec', '| 1 | 3 | 5 | 7 | 8 | 10 | 12 -> 31 | 4 | 6 | 9 | 11 -> 30', '| 1 | 3 | 5 | 7 | 9 | 10 | 12 -> 31 | 4 | 6 | 8 | 11 -> 30')],
 '33 ignores least for the mean of storage': [
  ('report_spec', 'change i.storage 0 i.n i.least', 'change i.storage 0 i.n 1'),
  ('report', 'change i.storage 0 i.n i.least', 'change i.storage 0 i.n 1')],
 '34 calls equality a trend': [
  ('tools', 'of_int 100_000_000 <= of_int crit * v', 'of_int 100_000_000 < of_int crit * v')],
 '35 limits the running total too low': [
  ('report_spec', 'let totals : {r : Means.small | r.low = -10_000_000_000 && r.high = 10_000_000_000} = let r = { low = -10_000_000_000; high = 10_000_000_000 }', 'let totals : {r : Means.small | r.low = -100_000_000 && r.high = 100_000_000} = let r = { low = -100_000_000; high = 100_000_000 }')],
 '36 takes 4 for a class': [
  ('report_spec', 'fun _ v -> between 0 3 v', 'fun _ v -> between 0 4 v')],
 '37 counts a missing NDVI in the mean of a year': [
  ('report_spec', 'if known green ndvi i then 1 else 0', '1')],
 '38 takes years of rain alone for the kharif share': [
  ('report_spec', 'if how_many ((both_present kharif) rain) n < least', 'if Means.count water rain 0 n < least'),
  ('report', 'if how_many ((both_present kharif) rain) n < least', 'if Means.count water rain 0 n < least')],
 '39 divides the area by all years': [
  ('report_spec', 'Land.of_farmland (Means.sum area a 0 n) (Means.count area a 0 n)', 'Land.of_farmland (Means.sum area a 0 n) n'),
  ('report', 'Land_code.divide (Means.sum area a 0 n) count', 'Land_code.divide (Means.sum area a 0 n) n')],
 '40 drops two years more': [
  ('report_spec', 'if i.n <= i.drop then r.', 'if i.n <= i.drop + 2 then r.'),
  ('report', '{l : line | if i.n <= i.drop then', '{l : line | if i.n <= i.drop + 2 then'),
  ('report', '  if i.n <= i.drop then {', '  if i.n <= i.drop + 2 then {')],
 '41 takes the most spells of ten years': [
  ('report', 'spell_max = spell_max i.spell i.n i.least;', 'spell_max = spell_max i.spell (if i.n > 10 then 10 else i.n) i.least;')],
 '42 rounds rain down': [
  ('report_spec', 'Means.is_mean Rounding.Nearest water i.rain', 'Means.is_mean Rounding.Down water i.rain'),
  ('report', 'Means.mean_of Rounding.Nearest water i.rain', 'Means.mean_of Rounding.Down water i.rain')],
 '43 is unsure when all years are known': [
  ('report_spec', 'let u : int = n - how_many (known_year labels) n in', 'let u : int = (if how_many (known_year labels) n = n then 1 else n - how_many (known_year labels) n) in')],
 '44 counts years of rain for least': [
  ('report_spec', 'if how_many ((both_present kharif) rain) n < least', 'if Means.count water rain 0 n < least'),
  ('report', 'if how_many ((both_present kharif) rain) n < least', 'if Means.count water rain 0 n < least'),
  ('laws', 'if how_many ((both_present kharif) rain) n < least', 'if Means.count water rain 0 n < least')],
 '45 drops the slope of two years': [
  ('report_spec', 'if i.n <= i.drop then r.', 'if i.n - i.drop <= 2 then r.'),
  ('report', '{l : line | if i.n <= i.drop then', '{l : line | if i.n - i.drop <= 2 then'),
  ('report', '  if i.n <= i.drop then {', '  if i.n - i.drop <= 2 then {')],
 '46 leaves out the last total in the trend': [
  ('report_spec', 'trend totals r.running i.n i.crit', 'trend totals r.running (i.n - 1) i.crit'),
  ('report', 'trend totals running i.n i.crit', 'trend totals running (i.n - 1) i.crit')],
 '47 swaps sure and peak': [
  ('program', 'sure = get 7; peak = get 8', 'sure = get 8; peak = get 7')],
 '48 leaves the first yearly mean open, written after': [
  ('report', '{t : int iarray | Iarray.length t = n && Fill.every (is_year_mean i) t 0 n} =\n  Fill.tabulate (is_year_mean i) n (fun y -> year_mean_of i y) t', '{t : int iarray | Iarray.length t = n && Fill.every (is_year_mean i) t 1 n} =\n  let t = Fill.tabulate (is_year_mean i) n (fun y -> year_mean_of i y) t in\n  ghost_ (Fill.every_def (is_year_mean i) t 0 n; Vox_iarray.updated_length t 0 missing; Fill.every_def (is_year_mean i) t 1 n; if 0 < n then Fill.keeps (is_year_mean i) t 1 n 0 missing else ());\n  if n = 0 then t else Borrow_iarray.Owned_array.into_iarray (Borrow_iarray.Owned_array.set (Borrow_iarray.Owned_array.of_iarray t) 0 missing)')],
 '49 takes missing weeks when the category is missing': [
  ('report', 'drought_weeks = drought_weeks i.labels i.n i.least i.peak;', 'drought_weeks = (if i.sure = 1 && drought_category i.labels i.n i.least i.weeks 1 = missing then missing else drought_weeks i.labels i.n i.least i.peak);')],
}
# The changes of the second reviewer. 1 to 8 were made in the runner.
REVIEW_2 = {
 '1 reads two for one': [
  ('program', 'one = read_row w s5; two = read_row w s6', 'one = read_row w s6; two = read_row w s5')],
 '2 prints the last onset as the first': [
  ('format', 'small "onset_first" r.onset_first', 'small "onset_first" r.onset_last')],
 '3 reads a number beyond 63 bits as 0': [
  ('digits', 'small = -4_611_686_018_427_387_904 then 4_611_686_018_427_387_903 else -small', 'small = -4_611_686_018_427_387_904 then 0 else -small')],
 '4 reads -1 as missing': [
  ('digits', 'if negative then small else', 'if negative then (if small = -1 then -1_000_000_000_000 else small) else')],
 '5 writes nothing for a refusal': [
  ('format', '| None -> [{ name = "refused"; value = None }]', '| None -> []')],
 '6 drops the weeks without a class': [
  ('program', '(fun k -> read_row w k)', '(fun k -> let l = read_row w k in if 0 < Iarray.length l && Values.get l 0 < 0 then Vox_iarray.sub l 1 (Iarray.length l - 1) else l)')],
 '7 cuts a share at 63 bits': [
  ('format', '{ name = "one_share"; value = Some r.one_share }', 'small "one_share" (match Bigint.to_int_opt r.one_share with Some v -> v | None -> 4_611_686_018_427_387_903)')],
 '8 repairs least = 0': [
  ('program', 'least = get 2;', 'least = (let v = get 2 in if v = 0 then 1 else v);')],
 '9 wants more dates than dates': [
  ('report', 'if 0 < count && i.dates <= count then begin', 'if 0 < count && i.dates < count then begin')],
 '10 refuses a kharif share with exactly least years': [
  ('report', 'if how_many ((both_present kharif) rain) n < least then begin', 'if how_many ((both_present kharif) rain) n <= least then begin')],
 '11 gives a share of 0 without farmland': [
  ('report', 'let q = Bigint.of_int missing in ghost_', 'let q = if farmland = 0 then 0Z else Bigint.of_int missing in ghost_')],
 '12 rounds the mean spell down': [
  ('report', 'let q = Rounding.divide Rounding.Nearest (10_000 * s) count in', 'let q = Rounding.divide Rounding.Down (10_000 * s) count in')],
 '13 starts the running total a year late': [
  ('report', 'let v = Means.total_of change storage 0 (y + 1) missing in', 'let v = Means.total_of change storage 0 y missing in')],
 '14 counts below the spot': [
  ('slope', 'if there && (y - x) * 67_600 <= t then c + 1 else c', 'if there && (y - x) * 67_600 < t then c + 1 else c')],
 '15 takes the upper one twice': [
  ('slope', 'let y = at_place top r a n h (x.v - 1) in', 'let y = at_place top r a n (h - 1) low in')],
 '16 takes any quotient below the spot': [
  ('slope', 'if there && wide <= t && t - (q - (p - 1)) < wide then', 'if there && wide <= t then')],
 '17 ignores drop when no year is left': [
  ('report', 'if i.n <= i.drop then { trend = missing; slope = missing } else', 'if i.n <= i.drop then line_of 30_000 crops i.intensity i.n i.crit else')],
 '18 swaps the onsets': [
  ('report', 'onset_first = onset_at false i.onset i.n i.least; onset_last = onset_at true i.onset i.n i.least;', 'onset_first = onset_at true i.onset i.n i.least; onset_last = onset_at false i.onset i.n i.least;')],
 '19 gives yearly NDVI the range of cropping': [
  ('report', 'else line_of 1_000_000 green yearly i.n i.crit in', 'else line_of 30_000 crops yearly i.n i.crit in')],
 '20 refuses an input without NDVI': [
  ('report', 'if not (valid i) then None', 'if not (valid i) || i.k = 0 then None')],
 '21 takes 4 for a class': [
  ('report_spec', 'fun _ v -> between 0 3 v', 'fun _ v -> between 0 4 v'),
  ('season_examples', 'between_def 0 3 (item l i)', 'between_def 0 3 (item l i); between_def 0 4 (item l i)')],
 '22 wants two labels for a known year': [
  ('report_spec', 'Some l -> 0 < Iarray.length l && Fill.every is_class l 0', 'Some l -> 1 < Iarray.length l && Fill.every is_class l 0')],
 '23 takes the trend of the change for level 1': [
  ('report_spec', 'else trend totals r.running i.n i.crit)', 'else trend change r.running i.n i.crit)'),
  ('report', 'else trend totals running i.n i.crit)', 'else trend change running i.n i.crit)')],
 '24 counts years with rain alone': [
  ('report_spec', 'if how_many ((both_present kharif) rain) n < least then q', 'if how_many ((both_present rain) rain) n < least then q'),
  ('report', 'if how_many ((both_present kharif) rain) n <', 'if how_many ((both_present rain) rain) n <'),
  ('laws', 'if how_many ((both_present kharif) rain) n <', 'if how_many ((both_present rain) rain) n <')],
 '25 rounds the kharif share down': [
  ('report_spec', 'Ratios.is_share Rounding.Nearest', 'Ratios.is_share Rounding.Down'),
  ('report', 'Ratios.share_of Rounding.Nearest', 'Ratios.share_of Rounding.Down'),
  ('laws', 'let near = Rounding.Nearest in let unit', 'let near = Rounding.Down in let unit')],
 '26 lets the season fall': [
  ('report_spec', 'between 1 n v && (i = 0 || item season (i - 1) <= v)', 'between 1 n v')],
 '27 refuses by = 1 without NDVI': [
  ('report_spec', 'between 1 100 i.n && between 0 260 i.k && good_arguments i && good_lists i', 'between 1 100 i.n && between 0 260 i.k && good_arguments i && good_lists i && (i.by = 0 || 0 < i.k)')],
 '28 allows a longer season': [
  ('report_spec', '&& Iarray.length i.season = i.k &&', '&& i.k <= Iarray.length i.season &&')],
 '29 is unsure of every unknown year': [
  ('report_spec', 'up_to_two (d + u) <> up_to_two d then', '0 < u then')],
 '30 does not check the first week': [
  ('report_spec', 'Fill.every is_class l 0 (Iarray.length l)', 'Fill.every is_class l 1 (Iarray.length l)')],
 '31 gives the mean spell in thousandths': [
  ('report_spec', '(10_000 * Means.sum spells a 0 n)', '(1_000 * Means.sum spells a 0 n)'),
  ('report', '(10_000 * s)', '(1_000 * s)'),
  ('laws', '(10_000 * Means.sum spells a 0 n)', '(1_000 * Means.sum spells a 0 n)')],
 '32 tests four values': [
  ('tools', 'if Means.count r a 0 n < 5 then', 'if Means.count r a 0 n < 4 then')],
 '33 leaves out the correction for ties': [
  ('tools', 'Bigint.sub (spread (Means.count r a 0 n)) (ties r a n n)', 'spread (Means.count r a 0 n)')],
 '34 turns level round': [
  ('report_spec', '(if i.level = 0 then trend change', '(if i.level = 1 then trend change'),
  ('report', '(if i.level = 0 then trend change', '(if i.level = 1 then trend change')],
 '35 leaves out the last total': [
  ('report_spec', 'else trend totals r.running i.n i.crit)', 'else trend totals r.running (i.n - 1) i.crit)'),
  ('report', 'else trend totals running i.n i.crit)', 'else trend totals running (i.n - 1) i.crit)')],
 '36 leaves out years without rain': [
  ('report_spec', 'r.bottom.low = 0 &&', 'r.bottom.low = 1 &&'),
  ('report_spec', '{ Ratios.top = water; bottom = water }', '{ Ratios.top = water; bottom = (let r = { low = 1; high = 100_000_000 } in ghost_ (Means.fits_def r); r) }')],
 '37 ignores dates': [
  ('report_spec', 'if 0 < year_count i (y + 1) && i.dates <= year_count i (y + 1) then', 'if 0 < year_count i (y + 1) then'),
  ('report', 'if 0 < count && i.dates <= count then', 'if 0 < count then'),
  ('bounds', 'if 0 < year_count i (y + 1) && i.dates <= year_count i (y + 1) then', 'if 0 < year_count i (y + 1) then'),
  ('laws', 'if 0 < year_count i (y + 1) && i.dates <= year_count i (y + 1) then', 'if 0 < year_count i (y + 1) then')],
 '38 takes moderate weeks for both': [
  ('report_spec', 'else largest spells (dry_weeks labels) n', 'else largest spells (moderate labels) n')],
 '39 swaps one and two crops': [
  ('report_spec', 'is_land_share i.two i.n i.farmland i.least r.two_share', 'is_land_share i.one i.n i.farmland i.least r.two_share'),
  ('report', 'two_share = land_share_of i.two', 'two_share = land_share_of i.one'),
  ('laws', 'land_unique i.two i.n', 'land_unique i.one i.n')],
 '40 counts unknown years as drought years': [
  ('report_spec', 'known_year labels y && weeks <= weeks_of', 'weeks <= weeks_of')],
 '41 says nothing of a refusal': [
  ('report', 'match r with None -> not (valid i) | Some r -> valid i && right i r}', 'match r with None -> true | Some r -> valid i && right i r}'),
  ('report', 'if not (valid i) then None', 'if not (valid i) || i.k = 0 && i.by = 1 then None')],
 '42 leaves the kharif share out': [
  ('report_spec', 'is_kharif_share i.kharif i.rain i.n i.least r.kharif_share\n  && ', ''),
  ('report', 'kharif_share = kharif_share_of i.kharif i.rain i.n i.least;', 'kharif_share = 0;')],
 '43 gives the kharif share in millionths': [
  ('report_spec', 'Shares.Per_ten_thousand rains kharif rain 0 n missing q', 'Shares.Per_million rains kharif rain 0 n missing q'),
  ('report', 'Shares.Per_ten_thousand rains kharif rain 0 n missing in', 'Shares.Per_million rains kharif rain 0 n missing in'),
  ('report', '(Shares.most Shares.Per_ten_thousand)', '(Shares.most Shares.Per_million)'),
  ('laws', 'let unit = Shares.Per_ten_thousand in', 'let unit = Shares.Per_million in')],
 '44 ignores crit for level 1': [
  ('report_spec', 'else trend totals r.running i.n i.crit)', 'else trend totals r.running i.n 384_145_882)'),
  ('report', 'else trend totals running i.n i.crit)', 'else trend totals running i.n 384_145_882)')],
 '45 refuses 57 years': [
  ('report_spec', 'between 1 100 i.n && between 0 260 i.k && good_arguments i', 'between 1 100 i.n && i.n <> 57 && between 0 260 i.k && good_arguments i')],
 '46 does not know a mild year': [
  ('report_spec', 'Some l -> 0 < Iarray.length l && Fill.every is_class l 0 (Iarray.length l)', 'Some l -> 0 < Iarray.length l && Fill.every is_class l 0 (Iarray.length l) && not (Mode.votes l 1 (Iarray.length l) = Iarray.length l)'),
  ('season_examples', 'Mode.votes_def l 3 4;', 'Mode.votes_def l 1 4; Mode.votes_def l 1 3; Mode.votes_def l 1 2; Mode.votes_def l 1 1; Mode.votes_def l 1 0; Mode.votes_def l 3 4;')],
 '47 asks least dates of the mean of NDVI, in all four places': [
  ('report_spec', 'green i.ndvi 0 i.k 1 missing', 'green i.ndvi 0 i.k i.least missing'),
  ('report', 'green i.ndvi 0 i.k 1 missing', 'green i.ndvi 0 i.k i.least missing'),
  ('laws', 'green i.ndvi 0 i.k 1 missing', 'green i.ndvi 0 i.k i.least missing'),
  ('plain_report', 'is_mean 1Z i.ndvi i.k 1 r.ndvi_mean', 'is_mean 1Z i.ndvi i.k i.least r.ndvi_mean'),
  ('plain_whole', 'green i.ndvi i.k 1 r.ndvi_mean', 'green i.ndvi i.k i.least r.ndvi_mean')],
}
def text(change):  # a list of one is a change at every place, and not only at the first
    return change if isinstance(change, list) else [change]
def one(item):
    name, change = item
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); changed = {p for p, _, _ in text(change)} if change else set(PARTS); first = min(map(PARTS.index, changed))
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem in ALL and f.stem not in PARTS[first:]: shutil.copy(f, t)
        for p in PARTS[first:]: shutil.copy(here/f'{p}.ml', t)
        for part, a, b in text(change) if change else []:
            p = t/f'{part}.ml'; s = p.read_text(); assert a in s, f'{name}: the text to change is not there'
            p.write_text(s.replace(a, b, -1 if isinstance(change, list) else 1))
        vox = lambda *a: subprocess.run([str(here.parent/'areas/voxc'), *a], cwd=t, capture_output=True, text=True)
        for f in PARTS[first:]:
            r = vox('-c', f + '.ml')
            if r.returncode: return name, 'vox' if any(w in r.stdout + r.stderr for w in ('could not be proved', 'exceeded its resource limit')) else 'error', f + ': ' + r.stdout + r.stderr
        shutil.copy(here/'edges.ml', t); r = vox(*[f'{m}.cmx' for m in ALL], 'edges.ml', '-o', 'edges')
        if r.returncode: return name, 'error', r.stdout + r.stderr
        r = subprocess.run([t/'edges'], capture_output=True, text=True)
        return name, 'run' if r.returncode else 'accepted', r.stdout
if __name__ == '__main__':
    name, by, out = one(('nothing changed', None))
    if by != 'accepted': sys.exit('the unchanged files do not pass:\n' + out[:600])
    print('accepted           nothing changed'); bad = laws = 0
    with ThreadPoolExecutor(3) as pool:
        for want, changes in (('vox', VOX), ('vox', BOTH), ('vox', REVIEW_1), ('vox', REVIEW_2)):
            for name, by, out in pool.map(one, changes.items()):
                ok = by == want; bad += not ok; laws += ok and 'examples' not in out.split(':')[0]
                where = out.split(':')[0] if by == 'vox' else out.split('\n')[0]
                print({'vox': 'rejected by Vox   ', 'run': 'fails the examples'}.get(by, by.upper()) + ('' if ok else ' (NOT EXPECTED)'), f'{name} [{where}]' if ok else name + '\n' + out[:400])
    n = len(VOX) + len(BOTH) + len(REVIEW_1) + len(REVIEW_2)
    print(f'{n - bad} of {n} rejected by Vox: {len(VOX)} of our own in one place, {len(BOTH)} in definition and code, {len(REVIEW_1)} and {len(REVIEW_2)} of two reviewers')
    print(f'{laws} by a contract or a law, {n - bad - laws} by a proved example'); sys.exit(bad > 0)

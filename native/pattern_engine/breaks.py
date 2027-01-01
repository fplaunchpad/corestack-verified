"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, and in the code where that says the same. A proof in a file of laws has to fail. Then the program is built with the mistake and without the
laws, as if every statement had it, and the answers that are written out in examples.py have to find it, without model.py.
HAND: the same, in the table of conditions and the rows of native/watershed_texts. Its own breaks.py plants more of these.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition, in the second statement and in laws that say the same words. All laws between them hold. A statement of contract.ml has to be false for a question of
examples.py, with the changed definition: the statements are made into programs for this, so no step of a proof that lacks a hint counts. A file of READERS or contract.ml has
to be refused with a counterexample. words.ml of build.sh, which has the text of the second statement, has to fail in a proof, without the equations of the words of the definition, and the answers that are written out in
examples.py have to find it. Many of these add a condition that the rule does not have: a cap, a least share, the first so many, an item that is skipped. For those marked TRUST
the files between are compiled on trust, so that only the laws for a reader are asked.
READ: in the statements or in a type or a word of one, so that they say less, or could. All proofs hold. marks.py or said.py has to refuse it with the words that are given.
MODEL: in model.py alone. examples.py has to find it with the program as it is.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
run.ml is that of native/watershed_texts but for its name, and its mistakes are planted there.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once, or as many as POOL says. Each text to change has to be in its file
exactly once, or the run stops before it begins. No tool is waited for longer than LIMIT seconds. That a proof fails does not show that the law is false.
GAVE UP: the solver ended a step without an answer, or the limit was reached, and no step has a counterexample. Then no law has refused the change, so this counts as not as it
should be. With a counterexample beside such a step the change is refused."""
import os, pathlib, re, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/pattern_engine'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'; LIMIT = 1200
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); sys.dont_write_bytecode = True
sys.path.insert(0, str(here)); import examples; examples.written(); QUESTIONS = [examples.m.text(q) for _, _, q, _ in examples.asked]
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / f'{f}.ml') for f in CHECKED} | {'run': here / 'run.ml'}; TEXT = {m: f.read_text() for m, f in SOURCE.items()}
def of(file): return lambda a, b, *every: [(file, a, b, *every)]
ly, re_, en, ix, pa, ro, li, pp, ru = map(of, ('layers_spec', 'reduce_spec', 'engine_spec', 'index', 'pattern_spec', 'rows_spec', 'lines_plain', 'patterns_plain', 'rule_plain'))
la, ki, el, rf = map(of, ('layer_laws', 'kind_laws', 'engine_laws', 'refuse_laws')); rl = of('reduce_laws'); rp, rw, sl, vl, fl, tl = map(of, ('rows_plain', 'rows_laws', 'stand_laws', 'value_laws', 'fit_laws', 'trend_laws')); ns, np, nl, rs, ak = map(of, ('names_spec', 'names_plain', 'names_laws', 'reason_laws', 'asked_laws'))
WORDS = ['figure_plain', 'asked_plain', 'reason_plain']; READERS = WORDS + ['figure_laws', 'value_laws', 'fit_laws', 'close_laws', 'trend_laws', 'asked_laws', 'taken_laws', 'written_laws', 'reason_laws']
LAWS = [m for m in ALL[ALL.index('text_laws'):] if 'plain' not in m]
both = lambda a, b: en(a, b) + ix(a, b)  # the same words in the definition and in the code
BOTH = {
 # The layers
 'an absent layer of lists has no line': ly('No_lists -> Unlisted 1Z', 'No_lists -> Unlisted 2Z') + ix('No_tree -> Unlisted 1Z', 'No_tree -> Unlisted 2Z'), 'a watershed without a line has no village': ly('[] -> Unlisted 2Z', '[] -> Listed []'), 'the first of two lists counts': ly('if not (all_same_bags b rest) then Unlisted 3Z else ', ''),
 'only two lists are compared': ly('same_bag b c && all_same_bags b rest', 'same_bag b c'), 'a blank list is an empty one': ly('Blank -> Unlisted 4Z', 'Blank -> Listed []'), 'a list is the same as its beginning': ly('x :: a, y :: b -> same_word x y && same_entries a b | _ -> false', 'x :: a, y :: b -> same_word x y && same_entries a b | _ -> true'),
 'the mark in a list is no other mark': ly('Word None, Word None -> true', 'Word None, Word None -> false'), 'two lists are the same by their first entry': ly('same_word x y && same_entries a b', 'same_word x y'), 'an entry of 0 is a village': ly('if v < 1Z', 'if v < 0Z') + ix('if v < 1Z', 'if v < 0Z'), 'the village 1 is none': ly('if v < 1Z', 'if v < 2Z') + ix('if v < 1Z', 'if v < 2Z'),
 'only the first village is looked at': ly('v :: different (v :: seen) rest', '[ v ]') + ix('let more = quick_different (ghost_ (v :: seen)) (grow i place v) rest in v :: more', '[ v ]'), 'the first of two amounts counts': ly('if not (all_same_words v rest) then missing 3Z else ', ''), 'only two amounts are compared': ly('same_word v w && all_same_words v rest', 'same_word v w'),
 'a blank amount is 0': ly('Word None -> missing 4Z', 'Word None -> known 0Z'), 'a village without a line is blank': ly('[] -> missing 2Z', '[] -> missing 4Z'), 'an absent layer of amounts has no line': ly('No_layer -> missing 1Z', 'No_layer -> missing 2Z') + ix('No_values_tree -> missing 1Z', 'No_values_tree -> missing 2Z'),
 # The figures
 'the first two columns are one': re_('match l with [] -> [] | x :: rest -> if i <= 1Z then x else row_at', 'match l with [] -> [] | x :: rest -> if i <= 2Z then x else row_at'), 'the first two columns of names are one': re_('| x :: rest -> if i <= 1Z then x else name_at', '| x :: rest -> if i <= 2Z then x else name_at'),
 'the first two layers of amounts are one': re_('if i <= 1Z then x else values_at', 'if i <= 2Z then x else values_at') + ix('if i <= 1Z then x else kept_at', 'if i <= 2Z then x else kept_at'), 'a part of itself': re_('match l with _ :: i :: _ -> number i', 'match l with i :: _ :: _ -> number i'),
 'the last column gives the reason of a total': re_('row :: rest -> before row (joined rest)', 'row :: rest -> before (joined rest) row'), 'the sum of a year leaves out what is missing': re_('as_cell (total_of 0Z (single (one_year l)))', 'as_cell (total_of 1Z (single (one_year l)))'), 'a year has to be above the limit': re_('limit <= num s', 'limit < num s'), 'a year that is not known counts as none': re_('in over s.why (one_if', 'in over 0Z (one_if'),
 'the years from the second on': re_('single (year_tests (number f.extra) (count row) (rows_at own.rows f.columns))', 'single (year_tests (number f.extra) (count row - 1Z) (later_years (rows_at own.rows f.columns)))'), 'the years without the last': re_('(count row) (rows_at', '(count row - 1Z) (rows_at'), 'the limit of the years is 0': re_('year_tests (number f.extra)', 'year_tests 0Z'),
 'lines that differ are no line': re_('if c.why = 0Z || c.why = 3Z || c.why = 4Z then known 1Z else', 'if c.why = 0Z || c.why = 4Z then known 1Z else if c.why = 3Z then known 0Z else'), 'a line that is blank is no line': re_('c.why = 3Z || c.why = 4Z then known 1Z else', 'c.why = 3Z then known 1Z else if c.why = 4Z then known 0Z else'), 'an absent layer is no line': re_('if c.why = 2Z then known 0Z', 'if c.why = 2Z || c.why = 1Z then known 0Z'), 'no line is not known': re_('if c.why = 2Z then known 0Z else missing c.why', 'missing c.why'),
 'blank and stressed change places': re_('if unrated = 1Z', 'if unrated = 0Z'), 'a class that is over exploited is not assessed': re_('num c = 4Z then', 'num c = 3Z then'), 'not assessed has no answer': re_('num c = 4Z then missing 4Z', 'num c = 4Z then missing 5Z'), 'every class is blank with blank': re_('&& c.why = 0Z && num c = 4Z', '&& c.why = 0Z'),
 'the mean is strict': re_('mean_of gaps', 'mean_of 0Z'), 'the mean always skips': re_('mean_of gaps', 'mean_of 1Z'), 'the mean is the total': re_('mean_of gaps', 'total_of gaps'), 'the trend is strict': re_('trend_of 1Z gaps', 'trend_of 1Z 0Z'), 'the trend always skips': re_('trend_of 1Z gaps', 'trend_of 1Z 1Z'), 'the trend without crit': re_('gaps q.crit', 'gaps 384_145_882Z'), 'the trend of the sums': re_('trend_of 1Z gaps', 'trend_of 2Z gaps'),
 'the share of the sums': re_('ratios_of gaps (beside', 'ratio_of gaps (beside'), 'the share is strict': re_('ratios_of gaps', 'ratios_of 0Z'), 'the share always skips': re_('ratios_of gaps', 'ratios_of 1Z'), 'the whole of the part': re_('(beside row (row_at own.rows (second_of f.columns)))', '(beside (row_at own.rows (second_of f.columns)) row)'),
 'the total is strict': re_('then total_of gaps (single (joined', 'then total_of 0Z (single (joined'), 'the total always skips': re_('then total_of gaps (single (joined', 'then total_of 1Z (single (joined'), 'the total of the first column': re_('(joined (rows_at own.rows f.columns))', 'row'), 'the total is a mean': re_('then total_of gaps (single (joined', 'then mean_of gaps (single (joined'),
 'the years are strict': re_('then total_of gaps (single (year_tests', 'then total_of 0Z (single (year_tests'), 'the years always skip': re_('then total_of gaps (single (year_tests', 'then total_of 1Z (single (year_tests'), 'the share of the years': re_('then total_of gaps (single (year_tests', 'then mean_of gaps (single (year_tests'),
 'the table of the aquifers for all names': re_('Names_spec.code_of (number f.extra)', 'Names_spec.code_of 0Z'), 'a watershed without a list has no village': re_('Unlisted r -> Pattern_spec.Absent r', 'Unlisted _ -> Pattern_spec.Any []') + ix('Unlisted r -> Pattern_spec.Absent r', 'Unlisted _ -> Pattern_spec.Any []'),
 # The arguments
 'a limit up to 10^16 - 1': en('w 10_000_000_000_000_000Z', 'w 9_999_999_999_999_999Z'), 'a limit from -10^16 - 1': en('is_from_to (-10_000_000_000_000_000Z)', 'is_from_to (-10_000_000_000_000_001Z)'), 'a third table': en('if kind = 7Z then is_from_to 0Z w 1Z', 'if kind = 7Z then is_from_to 0Z w 2Z'), 'another kind has a limit': en('else is_from_to 0Z w 0Z', 'else is_from_to 0Z w 1Z'), 'a part of three columns': en('if kind = 3Z then n = 2Z', 'if kind = 3Z then 2Z <= n'),
 'a total of 21 columns': en('n <= 20Z', 'n <= 21Z'), 'a total of at most 19 columns': en('n <= 20Z', 'n <= 19Z'), 'a total of no column': en('1Z <= n && n <= 20Z', 'n <= 20Z'), 'a total of one column alone': en('kind = 4Z || kind = 5Z then 1Z <= n', 'kind = 5Z then 1Z <= n'), 'a mean of two columns': en('else n = 1Z', 'else 1Z <= n && n <= 2Z'),
 'a name among the columns': en('if kind = 7Z then n.names_there', 'if kind = 7Z then n.columns_there'), 'a layer of amounts among the columns': en('if kind = 8Z then n.values_there', 'if kind = 8Z then n.columns_there'), 'a column 0': en('is_from_to 1Z i high', 'is_from_to 0Z i high'), 'a column behind the last': en('is_from_to 1Z i high', 'is_from_to 1Z i (high + 1Z)'), 'only the first column is looked at': en('is_from_to 1Z i high && all_among high rest', 'is_from_to 1Z i high'),
 'a column twice': en('else none_twice l && (', 'else ('), 'only the first column cannot come twice': en('not (among (number i) rest) && none_twice rest', 'not (among (number i) rest)'), 'a part not of one column': en('if kind = 3Z then same_years columns (years_at columns (first_of l)) l', 'if kind = 3Z then none_twice l && same_years columns (years_at columns (first_of l)) l'),
 'parts of other years': en('if kind = 3Z then same_years columns (years_at columns (first_of l)) l', 'if kind = 3Z then true'), 'sums of other years': en('(if kind = 5Z then same_years columns (years_at columns (first_of l)) l else kind <> 6Z', '(kind <> 6Z'), 'a total only of the same years': en('(if kind = 5Z then', '(if kind = 5Z || kind = 4Z then'), 'only two columns have the same years': en('years_at columns (number i) = years && same_years columns years rest', 'years_at columns (number i) = years'),
 'a line in two years': en('<= 1Z)\n', '<= 2Z)\n'), 'a line without a year': en('kind <> 6Z || years_at columns (first_of l) <= 1Z', 'kind <> 6Z || years_at columns (first_of l) = 1Z'), 'a ninth kind': en('is_from_to 1Z f.kind 8Z', 'is_from_to 1Z f.kind 9Z'), 'a kind 0': en('is_from_to 1Z f.kind 8Z', 'is_from_to 0Z f.kind 8Z'), 'a third way for gaps': en('is_from_to 0Z f.gaps 1Z', 'is_from_to 0Z f.gaps 2Z'), 'only the first figure is looked at': en('is_wanted columns n f && are_wanted columns n rest', 'is_wanted columns n f'),
 'a third answer to unknown': both('is_from_to 0Z unknown 1Z', 'is_from_to 0Z unknown 2Z'), 'a third answer to unrated': both('is_from_to 0Z unrated 1Z', 'is_from_to 0Z unrated 2Z'), 'crit up to 10^9 - 1': both('is_from_to 0Z crit 1_000_000_000Z', 'is_from_to 0Z crit 999_999_999Z'), 'crit one above 10^9': both('is_from_to 0Z crit 1_000_000_000Z', 'is_from_to 0Z crit 1_000_000_001Z'), 'crit from -1': both('is_from_to 0Z crit', 'is_from_to (-1Z) crit'),
 # The sizes and ranges
 'columns of 999 years': en('x.years <= 1_000Z', 'x.years <= 999Z'), 'columns of 1,001 years': en('x.years <= 1_000Z', 'x.years <= 1_001Z'), 'columns of no year': en('1Z <= x.years &&', '0Z <= x.years &&'), 'lists of 9,999': en('words e <= 10_000Z', 'words e <= 9_999Z'), 'lists of 10,001': en('words e <= 10_000Z', 'words e <= 10_001Z'), 'only the first list is short': en('(match x.bag with Blank -> true | Full e -> words e <= 10_000Z) && short_lines rest', '(match x.bag with Blank -> true | Full e -> words e <= 10_000Z)'),
 'names of any length': en(' && all_short_names q.names_', ''), 'only the first column of names is short': en('Names_spec.short_names x && all_short_names rest', 'Names_spec.short_names x'), '1,001 figures': en('k.some_f <= 1_000Z', 'k.some_f <= 1_001Z'), '999 figures': en('k.some_f <= 1_000Z', 'k.some_f <= 999Z'), '101 patterns': en('k.some_p <= 100Z', 'k.some_p <= 101Z'), '99 patterns': en('k.some_p <= 100Z', 'k.some_p <= 99Z'), 'patterns of any length': en(' && Pattern_spec.none_long q.table', ''),
 'cells up to 10^14 - 1': en('are_cells low 100_000_000_000_000Z', 'are_cells low 99_999_999_999_999Z'), 'cells one above 10^14': en('are_cells low 100_000_000_000_000Z', 'are_cells low 100_000_000_000_001Z'), 'cells from -10^14 - 1': en('0Z else -100_000_000_000_000Z', '0Z else -100_000_000_000_001Z'), 'cells from 0 on': en('(if is_second i wanted then 0Z else -100_000_000_000_000Z)', '0Z'), 'a whole below 0': en('(if is_second i wanted then 0Z else -100_000_000_000_000Z)', '(-100_000_000_000_000Z)'),
 'the first number of a part is not below 0': en('second_of f.columns = i)', 'first_of f.columns = i)'), 'only the first figure has a whole': en('second_of f.columns = i) || is_second i rest', 'second_of f.columns = i)'), 'only the first row is in range': en('100_000_000_000_000Z row && rows_fit low rest', '100_000_000_000_000Z row'), 'only the first column is in range': en('x.rows_ && columns_fit wanted (i + 1Z) rest', 'x.rows_'),
 'names of any signs': en('all_names q.names_ && ', ''), 'a key 0': en('Word (Some k) -> 1Z <= k | Word None', 'Word (Some k) -> 0Z <= k | Word None'), 'a key can be the mark': en('1Z <= k | Word None | Odd -> false', '1Z <= k | Word None -> true | Odd -> false'), 'keys of lists are not looked at': en('Lists l -> list_keys l', 'Lists _ -> true'), 'only the first key of the lists': en('is_right_key x.watershed && list_keys rest', 'is_right_key x.watershed'),
 'amounts one above 10^14': en('x.amount 100_000_000_000_000Z', 'x.amount 100_000_000_000_001Z'), 'amounts up to 10^14 - 1': en('x.amount 100_000_000_000_000Z', 'x.amount 99_999_999_999_999Z'), 'amounts from -10^14 - 1': en('is_from_to (-100_000_000_000_000Z) x.amount', 'is_from_to (-100_000_000_000_001Z) x.amount'), 'no amount is the mark': en('(match x.amount with Word None -> true | _ -> is_from_to', '(match x.amount with Word None -> false | _ -> is_from_to'), 'keys of amounts are not looked at': en('is_right_key x.village && ', ''),
 'only the first layer is in range': en('Layer l -> value_lines l) && layers_fit rest', 'Layer l -> value_lines l)'), 'Size before Argument': en('then refuse 11Z\n              else if not (right_sizes k q) then refuse 12Z', 'then (if not (right_sizes k q) then refuse 12Z else refuse 11Z)\n              else if not (right_sizes k q) then refuse 12Z') + ix('then refuse 11Z\n          else if not (right_sizes k q) then refuse 12Z', 'then (if not (right_sizes k q) then refuse 12Z else refuse 11Z)\n          else if not (right_sizes k q) then refuse 12Z'),
 'Range before Size': en('if not (right_sizes k q) then refuse 12Z else if not (right_ranges q) then refuse 13Z', 'if not (right_ranges q) then refuse 13Z else if not (right_sizes k q) then refuse 12Z') + ix('if not (right_sizes k q) then refuse 12Z else if not (right_ranges q) then refuse 13Z', 'if not (right_ranges q) then refuse 13Z else if not (right_sizes k q) then refuse 12Z'),
 'W is looked at behind the other words': en('if not (is_from_to 0Z w 100_000Z) then refuse 11Z\n    else if some_odd rest then refuse 2Z', 'if some_odd rest then refuse 2Z\n    else if not (is_from_to 0Z w 100_000Z) then refuse 11Z'), '100,001 watersheds': en('is_from_to 0Z w 100_000Z', 'is_from_to 0Z w 100_001Z') + [('index', '0Z w 100_000Z', '0Z w 100_001Z', True)], 'a mark for W is no question': en('| _ :: _ :: Odd :: _ -> refuse 2Z', '| _ :: _ :: (Odd | Word None) :: _ -> refuse 2Z'),
 # The reading
 'a list can have a negative length': en('| watershed :: Word (Some k) :: rest when 0Z <= k ->', '| watershed :: Word (Some k) :: rest ->'), 'layers can say 2': en('| Word (Some k) :: rest when there = 1Z && 0Z <= k ->', '| Word (Some k) :: rest when 0Z <= k ->'), 'the lists can say 2': en('Word (Some n) :: rest when there = 1Z && 0Z <= n', 'Word (Some n) :: rest when 0Z <= n'), 'words behind the last pattern': en('Pattern_spec.Table (table, []) -> Some', 'Pattern_spec.Table (table, _) -> Some'), 'gaps and extra change places': en('| kind :: gaps :: extra :: Word (Some k)', '| kind :: extra :: gaps :: Word (Some k)'),
 # The watersheds and the tehsil
 'every watershed has the first row': en('(w + 1Z) last (later_rows columns)', '(w + 1Z) last columns') + ix('let later = later_rows columns in', 'let later = columns in'), 'every watershed has the first name': en('(later_rows columns) (later_names names)', '(later_rows columns) names') + ix('let more = later_names names in', 'let more = names in'), 'every watershed has the first list': en('villages = list_at lists w }', 'villages = list_at lists 1Z }') + ix('quick_list (ghost_ lists) tree w', 'quick_list (ghost_ lists) tree 1Z'),
 'the lists are one watershed late': en('villages = list_at lists w }', 'villages = list_at lists (w - 1Z) }') + ix('quick_list (ghost_ lists) tree w', 'quick_list (ghost_ lists) tree (w - 1Z)'), 'the tehsil counts those that fail': en('one_if (s.why = 0Z && num s = 1Z) + holds_in', 'one_if (s.why = 0Z && num s = 0Z) + holds_in'), 'the tehsil counts the known ones as unknown': en('.why <> 0Z) + unknown_in', '.why = 0Z) + unknown_in'),
 'a pattern of the tehsil holds in two watersheds': en('one_if (0Z < n)', 'one_if (1Z < n)'), 'a pattern of the tehsil holds everywhere': en('one_if (0Z < n)', 'one_if (0Z < n && unknown_in unknown p l = 0Z)'), 'the two numbers change places': en('Some n :: Some (unknown_in unknown p l) ::', 'Some (unknown_in unknown p l) :: Some n ::'), 'the tehsil stands in front': en('watersheds_answers unknown table l (tehsil unknown table l)', 'before_ (tehsil unknown table l) (watersheds_answers unknown table l [])') + en('let[@def] engine_answer', 'let[@def] rec before_ (a : t option list) (b : t option list) : t option list = match a with [] -> b | v :: more -> v :: before_ more b\nlet[@def] engine_answer'),
}
HAND = {
 'one known village that fails is enough': pa('then known 1Z else over (first_unknown l) 0Z', 'then known 1Z else known 0Z'), 'a blank village hides one that meets': pa('if some_holds op limit l then', 'if some_holds op limit l && first_unknown l = 0Z then'), 'the last unknown village gives the reason': pa('if x.r <> 0Z then x.r else first_unknown rest', 'if first_unknown rest <> 0Z then first_unknown rest else x.r'),
 'an absent list fails': pa('Absent r -> missing r', 'Absent _ -> known 0Z'), 'open and fails change places': pa('unknown = 1Z then known 0Z', 'unknown = 0Z then known 0Z'), 'unknown conditions hold': pa('unknown = 1Z then known 0Z', 'unknown = 1Z then known 1Z'), 'one condition that holds is enough': pa('if some_fails l then known 0Z', 'if some_fails l && how_many_hold l = 0Z then known 0Z'), 'unknown comes before fails': pa('if some_fails l then known 0Z', 'if some_fails l && first_missing l = 0Z then known 0Z'),
 'the conditions that do not hold are counted': pa('one_if (s.why = 0Z && num s = 1Z) + how_many_hold', 'one_if (s.why = 0Z && num s = 0Z) + how_many_hold'), 'every pattern counts': pa('let counts = number p.counted = 1Z in', 'let counts = true in'), 'the intensity counts the unknown ones': pa('(hold + one_if (counts && x.why = 0Z && num x = 1Z))', '(hold + one_if (counts && (x.why <> 0Z || num x = 1Z)))'), 'the intensity behind the unknown ones': pa('[] -> Some hold :: Some open_ :: rest', '[] -> Some open_ :: Some hold :: rest'),
 'the first figure for all conditions': pa('entry_at l (number c.figure_)', 'entry_at l 1Z'), 'the limit upside down': pa('{ up = number c.up_; down = number c.down_ }', '{ up = number c.down_; down = number c.up_ }'), 'limits without what they are divided by': pa('(x.up * y.down) (y.up * x.down)', 'x.up (y.up * x.down)'), 'limits up to 10^299': pa('is_from_to (0Z - top) c.up_ top', 'is_from_to (0Z - top) c.up_ (ten_to 299Z)'), 'a seventh sign': pa('is_from_to 1Z c.op 6Z', 'is_from_to 1Z c.op 7Z'),
 '21 conditions': pa('how_many_conditions p.conditions <= 20Z', 'how_many_conditions p.conditions <= 21Z'), 'no condition': pa('1Z <= how_many_conditions p.conditions && ', ''), 'four years make a trend': ro('answered (why_pairs gaps l) (5Z <= length v)', 'answered (why_pairs gaps l) (4Z <= length v)'), 'six years make a trend': ro('answered (why_pairs gaps l) (5Z <= length v)', 'answered (why_pairs gaps l) (6Z <= length v)'), 'a whole of 0 is a year': ro('(r.m * r.below)', '((used_pairs l) * r.below)'),
}
SAME = {
 'the range of the years is written the other way': en('1Z <= x.years && x.years <= 1_000Z', 'x.years <= 1_000Z && x.years >= 1Z'), 'the numbers of a part': en('if kind = 3Z then n = 2Z', 'if kind = 3Z then 2Z = n'), 'the limit of the years': re_('limit <= num s', 'num s >= limit'), 'the reasons of a line in another order': re_('c.why = 0Z || c.why = 3Z || c.why = 4Z', 'c.why = 4Z || c.why = 0Z || c.why = 3Z'), 'the tests of a class in another order': re_('unrated = 1Z && table = 1Z', 'table = 1Z && unrated = 1Z'),
 'a flag of the tehsil': en('one_if (0Z < n)', 'one_if (n > 0Z)'), 'the lowest key': en('Word (Some k) -> 1Z <= k | Word None', 'Word (Some k) -> 0Z < k | Word None'), 'a year that is known and reaches': pp('flag (year_lack l w j i stop = 0Z && limit <= year_sum l w j i stop)', 'flag (limit <= year_sum l w j i stop && year_lack l w j i stop = 0Z)'),
}
LOOSE = {
 'nothing is said of the answer': pp('= shows a 1Z (engine_items l)', '= 1Z <= amount_ a || shows a 1Z (engine_items l)') + pp('let[@def] engine_says', 'let[@def] rec amount_ (a : t option list) : t = match a with [] -> 0Z | _ :: more -> 1Z + amount_ more\nlet[@def] engine_says') + el('engine_says_def l a;', 'engine_says_def l a; amount__def a;'), 'a watershed can lack its patterns': pp('pattern_items l w p n (Number (intensity', 'pattern_items l w p 0Z (Number (intensity'), 'the tehsil is not said': pp('watershed_items l 1Z (tehsil_items l (patterns_at l) (number_at l 10Z))', 'watershed_items l 1Z []'),
 'Argument without the figures': li(' || bad_wanteds l (wanteds_at l) (number_at l 9Z)', ''), 'Argument without the table': li(' || wrong_table l (patterns_at l) (number_at l 10Z)', ''), 'Argument without crit': li(' || bad_argument l 5Z 0Z 1_000_000_000Z', ''), 'Size without the years': li(' || bad_years l 11Z (number_at l 6Z)', ''), 'Size without the names': li('\n  || some_long_name l (names_at l) (all_names_there l)', ''), 'Size without the lists': li(' || long_list l (lists_at l + 2Z) (how_many_lists l)', ''), 'Size without the number of patterns': li('101Z <= number_at l 10Z || ', ''),
 'Range without the columns': li('bad_columns_ l 1Z 11Z (number_at l 6Z) || ', ''), 'Range without the names': li(' || some_bad_name l (names_at l) (all_names_there l)', ''), 'Range without the lists': li(' || bad_list_key l (lists_at l + 2Z) (how_many_lists l)', ''), 'Range without the amounts': li(' || bad_layers l (layers_at l) (number_at l 8Z)', ''), 'the last column is not looked at': li('bad_columns_ l 1Z 11Z (number_at l 6Z)', 'bad_columns_ l 1Z 11Z (number_at l 6Z - 1Z)'), 'the end of the line is not looked at': li(' = amount l\n', ' <= amount l\n'),
 'a word that is none is not looked at': li('not (some_strange l 3Z) && ', ''), 'a figure with a column twice': li('(kind <> 3Z && repeated l first stop) || ', ''), 'a figure with uneven columns': li('((kind = 3Z || kind = 5Z) && uneven', '(kind = 3Z && uneven'), 'the whole of a part can be below 0': li('if divides l c (wanteds_at l) (number_at l 9Z) then 0Z else', 'if divides l c (wanteds_at l) (number_at l 9Z) then -1Z else'),
 'the reason of a total is not said': pp('else if kind = 4Z then skipping gaps (known_in l w i stop) (lack_in l w i stop)', 'else if kind = 4Z then 0Z'), 'the first column of a total': pp('else if kind = 4Z then sum_in l w i stop', 'else if kind = 4Z then sum_in l w i (i + 1Z)'), 'the years up to the last but one': pp('i stop 1Z (years_in l c)\n  else if kind = 6Z then flag', 'i stop 1Z (years_in l c - 1Z)\n  else if kind = 6Z then flag'), 'a trend is 0': pp('else if kind = 2Z then trend l r 1Z (number_at l 5Z)', 'else if kind = 2Z then 0Z'),
 'lists that differ are not seen': pp('else if other_list l w q (lists_at l + 2Z) (how_many_lists l) then 3Z', ''), 'amounts that differ are not seen': pp('else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z', ''), 'the first village alone': pp('1Z) || one_fulfils l c p (i + 1Z) stop)', '1Z))'), 'an unknown village is not said': pp('or_else (list_why l w) (first_silent l (layer_at l (number_at l (p + 4Z))) (q + 2Z) (list_end l q))', 'list_why l w'),
 'the last condition is not looked at': pp('one_fails l w (p + 2Z) (pattern_end l p)', 'one_fails l w (p + 2Z) (pattern_end l p - 4Z)'), 'a number of conditions is not said': pp('Number (fulfilled l w (p + 2Z) (pattern_end l p)) ::', ''), 'patterns that do not count': pp('flag (number_at l p = 1Z && holds_at l w p) + intensity', 'flag (holds_at l w p) + intensity'), 'the last watershed of the tehsil': pp('if number_at l 2Z < w then 0Z else places_held', 'if number_at l 2Z <= w then 0Z else places_held'),
 'every line has its answer': ru('if is_engine l then engine_right l a else alone a 2Z', 'if is_engine l then engine_right l a else true'), 'a wrong W is not said': ru('if bad_argument l 2Z 0Z 100_000Z then alone a 11Z', 'if bad_argument l 2Z 0Z 100_000Z then true'),
}
FEW = lambda pairs, all_, e: f'(let e = {e} in if e.lack = 0Z && 100Z * used_pairs ({pairs}) < {all_} then {{ e with lack = 4Z }} else e)'
CAPPED = 'let[@def transparent] capped (v : t) : t = if 2_000Z < v then 2_000Z else v\n'; FIFTY = 'let[@def transparent] fifty (v : t) : t = if 50Z < v then 50Z else v\n'
def LEAST(at, cond):  # another number for chance than the line gives
    pick = lambda c: f'(if {c} {cond} then {at} else {c})'
    return (re_('trend_of 1Z gaps q.crit (single row)', f"trend_of 1Z gaps {pick('q.crit')} (single row)") + pp('trend l r 1Z (number_at l 5Z)', f"trend l r 1Z {pick('number_at l 5Z')}") + ki('  turns_is l r 1Z gaps x.q.crit e;', f"  let crit = {pick('x.q.crit')} in turns_is l r 1Z gaps crit e;")
            + ki('(trend_of 1Z gaps x.q.crit e)', '(trend_of 1Z gaps crit e)') + fl('then turn_told gaps q.crit row', f"then turn_told gaps {pick('q.crit')} row"))
SOFT = 'let[@def] soft (w : word) : word = match w with Word (Some v) -> if v = 0Z then Word None else w | Word None | Odd -> w\n'
FIRST = 'let[@def] rec firsts (n : t) (l : list_line list) : list_line list = match l with [] -> [] | x :: rest -> if n <= 0Z then [] else x :: firsts (n - 1Z) rest\n'
SIGN = 'let[@def] trend_sign'
HINT = vl('known_def v; missing_def 2Z;', 'known_def v; missing_def 0Z; missing_def 2Z;') + rs('why_no_amount_def values k; missing_def 1Z;', 'why_no_amount_def values k; missing_def 0Z; known_def 0Z; missing_def 1Z;')
def ZERO(when):  # the number of a village without an amount is 0, and stands at no place
    return (pp('\n(* {1 A condition}', f'\nlet[@def] amount_number (l : word list) (p : t) (k : t) : t = let n = number_at l (p + 1Z) in let q = value_home l k (p + 2Z) n in if {when} then 0Z else number_at l (amount_place l p k)\n\n(* {{1 A condition}}')
            + pp('fulfils l c (number_at l (amount_place l p (number_at l i))) 1Z', 'fulfils l c (amount_number l p (number_at l i)) 1Z') + la('num c = number_at l (amount_place l p k)', 'num c = amount_number l p k')
            + la('fulfils q.l q.c (number_at q.l (amount_place q.l q.p v)) 1Z', 'fulfils q.l q.c (amount_number q.l q.p v) 1Z') + la('num_def c; missing_def 1Z;', 'num_def c; amount_number_def l p k; missing_def 0Z; known_def 0Z; missing_def 1Z;'))
ALIKE = {
 'the first of two lists counts': ly('if not (all_same_bags b rest) then Unlisted 3Z else ', '') + pp('else if other_list l w q (lists_at l + 2Z) (how_many_lists l) then 3Z ', ''),
 'the first of two amounts counts': ly('if not (all_same_words v rest) then missing 3Z else ', '') + pp('else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z ', ''),
 'a blank list is an empty one': ly('Blank -> Unlisted 4Z', 'Blank -> Listed []') + pp('(how_many_lists l) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z', '(how_many_lists l) then 3Z else 0Z') + la('let q = home_of l k in list_end_def l q;', 'let q = home_of l k in Latest_laws.words_stand_def l (q + 2Z) []; words_def []; list_end_def l q;'),
 'a blank amount is 0': ly('Word None -> missing 4Z', 'Word None -> known 0Z') + pp('(number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z', '(number_at l (p + 1Z)) then 3Z else 0Z') + la('missing_def 1Z;', 'known_def 0Z; missing_def 1Z;'),
 'a line that is blank is not known': re_('c.why = 3Z || c.why = 4Z then', 'c.why = 3Z then') + pp('2Z <= r && r <= 4Z', '2Z <= r && r <= 3Z'),
 'a class that is over exploited is not assessed': re_('num c = 4Z then', 'num c = 3Z then') + pp('code_at l table p = 4Z then', 'code_at l table p = 3Z then'),
 'a year has to be above the limit': re_('limit <= num s', 'limit < num s') + pp('limit <= year_sum', 'limit < year_sum') + rl('limit <= num v', 'limit < num v') + rl('limit <= year_sum', 'limit < year_sum'),
 'the village 1 is none': ly('if v < 1Z', 'if v < 2Z') + ix('if v < 1Z', 'if v < 2Z') + pp('1Z <= number_at l i', '2Z <= number_at l i', 'every') + la('if v < 1Z', 'if v < 2Z', 'every') + la('argument_is q.l i 1Z 1Z', 'argument_is q.l i 2Z 2Z', 'every'),
 'one that meets beside one that is not known': pa('if some_holds op limit l then', 'if some_holds op limit l && first_unknown l = 0Z then') + pp('(q + 2Z) (list_end l q))\n  else number_why l w p = 0Z', '(q + 2Z) (list_end l q) && first_silent l (layer_at l (number_at l (p + 4Z))) (q + 2Z) (list_end l q) = 0Z)\n  else number_why l w p = 0Z') + el('if Pattern_spec.some_holds op limit e then state_told', 'if Pattern_spec.some_holds op limit e && r = 0Z then state_told'),
 'an absent list fails': pa('Absent r -> missing r', 'Absent _ -> known 0Z') + pp('or_else (list_why l w) (first_silent l (layer_at l (number_at l (p + 4Z))) (q + 2Z) (list_end l q))', 'if list_why l w <> 0Z then 0Z else first_silent l (layer_at l (number_at l (p + 4Z))) (q + 2Z) (list_end l q)')
   + el('Pattern_spec.Absent r -> missing r', 'Pattern_spec.Absent _ -> known 0Z') + el('over_def r (one_if false); one_if_def false; state_told l w c k.unknown r false\n', 'over_def 0Z (one_if false); one_if_def false; state_told l w c k.unknown 0Z false\n'),
 'a list of more than 5,000 villages is not known': ly('Full e -> Listed e', 'Full e -> if 5_000Z < words e then Unlisted 4Z else Listed e') + pp('(how_many_lists l) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z', '(how_many_lists l) then 3Z else if is_mark l (q + 1Z) then 4Z else if 5_000Z < number_at l (q + 1Z) then 4Z else 0Z'),
 'a mean needs one known year of a hundred': re_('mean_of gaps (single row)', FEW('single row', 'count row', 'mean_of gaps (single row)')) + pp('if kind = 1Z then row_why l r gaps', 'if kind = 1Z then (let y = row_why l r gaps in if y = 0Z && 100Z * used_from l r 1Z < years_in l c then 4Z else y)')
   + ki('tells_def l w p (mean_of gaps e); no_answer', 'row_is_here x.h c; tells_def l w p (single_figure x.q (own_of x v) x.f); no_answer'),
 'a trend needs six known years': re_('trend_of 1Z gaps q.crit (single row)', '(let e = trend_of 1Z gaps q.crit (single row) in if e.lack = 0Z && used_pairs (single row) < 6Z then { e with lack = 5Z } else e)') + pp('then trend_why l r 1Z gaps', 'then (let y = trend_why l r 1Z gaps in if y = 0Z && used_from l r 1Z < 6Z then 5Z else y)')
   + ki('tells_def l w p (trend_of 1Z gaps x.q.crit e)', 'sums_are l r 1Z e; tells_def l w p (single_figure x.q (own_of x v) x.f)'),
 'a share needs one known year of a hundred': re_('ratios_of gaps (beside row (row_at own.rows (second_of f.columns)))', FEW('beside row (row_at own.rows (second_of f.columns))', 'count row', 'ratios_of gaps (beside row (row_at own.rows (second_of f.columns)))'))
   + pp('or_else (row_why l r gaps) (no_answer_if (quotient_count l r 1Z = 0Z))', 'let y = or_else (row_why l r gaps) (no_answer_if (quotient_count l r 1Z = 0Z)) in if y = 0Z && 100Z * used_from l r 1Z < years_in l c then 4Z else y') + ki('tells_def l w p (ratios_of gaps e)', 'sums_are l r 1Z e; row_is_here x.h c; tells_def l w p (single_figure x.q (own_of x v) x.f)'),
 'a total is at most 2 . 10^14': re_('then total_of gaps (single (joined (rows_at own.rows f.columns)))', 'then (let e = total_of gaps (single (joined (rows_at own.rows f.columns))) in if 200_000_000_000_000Z < e.top then { e with top = 200_000_000_000_000Z } else e)') + pp('else if kind = 4Z then sum_in l w i stop', 'else if kind = 4Z then (let s = sum_in l w i stop in if 200_000_000_000_000Z < s then 200_000_000_000_000Z else s)')
   + ki('tells_def l w p (total_of gaps e)\nlet (years_tell', 'tells_def l w p (single_figure x.q (own_of x v) x.f)\nlet (years_tell'),
 'the years need one known of a hundred': re_('then total_of gaps (single (year_tests (number f.extra) (count row) (rows_at own.rows f.columns)))', 'then ' + FEW('single (year_tests (number f.extra) (count row) (rows_at own.rows f.columns))', 'count row', 'total_of gaps (single (year_tests (number f.extra) (count row) (rows_at own.rows f.columns)))'))
   + pp('else if kind = 5Z then skipping gaps (years_known l w i stop 1Z (years_in l c)) (years_lack l w i stop 1Z (years_in l c))', 'else if kind = 5Z then (let n = years_known l w i stop 1Z (years_in l c) in let y = skipping gaps n (years_lack l w i stop 1Z (years_in l c)) in if y = 0Z && 100Z * n < years_in l c then 4Z else y)')
   + ki('tells_def l w p (total_of gaps e)\nlet (there_tells', 'tells_def l w p (single_figure x.q (own_of x v) x.f)\nlet (there_tells'),
 'a pattern of the tehsil holds in two watersheds': en('one_if (0Z < n)', 'one_if (1Z < n)') + pp('Number (flag (held_somewhere l p 1Z))', 'Number (flag (2Z <= places_held l p 1Z))') + el('one_if_def (0Z < m); let b = held_somewhere l p 1Z in', 'one_if_def (1Z < m); let b = 2Z <= places_held l p 1Z in'),
 'a pattern of the tehsil is known in one watershed of a hundred': en('one_if (0Z < n)', 'one_if (0Z < n && unknown_in unknown p l <= 100Z * n)') + pp('Number (flag (held_somewhere l p 1Z))', 'Number (flag (held_somewhere l p 1Z && places_unclear l p 1Z <= 100Z * places_held l p 1Z))')
   + el('one_if_def (0Z < m); let b = held_somewhere l p 1Z in', 'one_if_def (0Z < m && unknown_in k.unknown z e <= 100Z * m); let b = held_somewhere l p 1Z && places_unclear l p 1Z <= 100Z * places_held l p 1Z in'),
 'at most 2,000 watersheds are counted': en('let[@def] rec holds_in', CAPPED + 'let[@def] rec holds_in') + en('in Some n :: Some (unknown_in', 'in Some (capped n) :: Some (unknown_in') + pp('Number (places_held l p 1Z) ::', 'Number (Engine_spec.capped (places_held l p 1Z)) ::') + el('number_put m (Some (places_unclear', 'number_put (capped m) (Some (places_unclear'),
 'at most 2,000 unknown ones are counted': en('let[@def] rec holds_in', CAPPED + 'let[@def] rec holds_in') + en('Some (unknown_in unknown p l) ::', 'Some (capped (unknown_in unknown p l)) ::') + pp('Number (places_unclear l p 1Z) ::', 'Number (Engine_spec.capped (places_unclear l p 1Z)) ::')
   + el('number_put (places_unclear l p 1Z) (Some (flag b) :: r) (Number (flag b) :: items); number_put m (Some (places_unclear l p 1Z) :: Some (flag b) :: r) (Number (places_unclear l p 1Z) ::', 'number_put (capped (places_unclear l p 1Z)) (Some (flag b) :: r) (Number (flag b) :: items); number_put m (Some (capped (places_unclear l p 1Z)) :: Some (flag b) :: r) (Number (capped (places_unclear l p 1Z)) ::'),
 'the tehsil has only patterns that count': en('let n = holds_in unknown p l in', 'let n = if number p.Pattern_spec.counted = 1Z then holds_in unknown p l else 0Z in') + pp('Number (places_held l p 1Z) ::', 'Number (if number_at l p = 1Z then places_held l p 1Z else 0Z) ::') + pp('Number (flag (held_somewhere l p 1Z))', 'Number (flag (number_at l p = 1Z && held_somewhere l p 1Z))')
   + el('let m = holds_in k.unknown z e in one_if_def (0Z < m); let b = held_somewhere l p 1Z in', 'let m = if number z.Pattern_spec.counted = 1Z then holds_in k.unknown z e else 0Z in one_if_def (0Z < m); let b = number_at l p = 1Z && held_somewhere l p 1Z in'),
 'the intensity is at most 50': pa('let[@def] rec pattern_answers', FIFTY + 'let[@def] rec pattern_answers') + pa('[] -> Some hold ::', '[] -> Some (fifty hold) ::') + pp('Number (intensity l w p n) ::', 'Number (Pattern_spec.fifty (intensity l w p n)) ::') + el('Number (hold + intensity l h.w p n)', 'Number (Pattern_spec.fifty (hold + intensity l h.w p n))') + el('Number (hold + intensity l w p n)', 'Number (Pattern_spec.fifty (hold + intensity l w p n))') + el('number_put hold (Some open_', 'number_put (Pattern_spec.fifty hold) (Some open_'),
 'at most 50 unknown ones': pa('let[@def] rec pattern_answers', FIFTY + 'let[@def] rec pattern_answers') + pa('Some open_ :: rest', 'Some (fifty open_) :: rest') + pp('Number (unclear l w p n) ::', 'Number (Pattern_spec.fifty (unclear l w p n)) ::') + el('Number (open_ + unclear l h.w p n)', 'Number (Pattern_spec.fifty (open_ + unclear l h.w p n))') + el('Number (open_ + unclear l w p n)', 'Number (Pattern_spec.fifty (open_ + unclear l w p n))')
   + el('number_put open_ r items; number_put hold (Some open_ :: r) (Number open_ :: items)', 'number_put (Pattern_spec.fifty open_) r items; number_put hold (Some (Pattern_spec.fifty open_) :: r) (Number (Pattern_spec.fifty open_) :: items)'),
 'a pattern that fails has no conditions that hold': pa('put x (Some (how_many_hold s) ::', 'put x (Some (if x.why = 0Z && num x = 0Z then 0Z else how_many_hold s) ::') + pp('Number (fulfilled l w (p + 2Z) (pattern_end l p)) ::', 'Number (if unclear_in l w p = 0Z && not (holds_at l w p) then 0Z else fulfilled l w (p + 2Z) (pattern_end l p)) ::')
   + el('number_put (Pattern_spec.how_many_hold s) g later; whole_put reason (flag b) a (Some (Pattern_spec.how_many_hold s) :: g) (Number (fulfilled l w (p + 2Z) (pattern_end l p)) :: later)', 'let m = if a.why = 0Z && num a = 0Z then 0Z else Pattern_spec.how_many_hold s in number_put m g later; whole_put reason (flag b) a (Some m :: g) (Number (if reason = 0Z && not b then 0Z else fulfilled l w (p + 2Z) (pattern_end l p)) :: later)'),
 'columns of 999 years': en('x.years <= 1_000Z', 'x.years <= 999Z') + li('outside 1Z (number_at l p) 1_000Z', 'outside 1Z (number_at l p) 999Z') + rf('outside_def 1Z (number_at l p) 1_000Z', 'outside_def 1Z (number_at l p) 999Z') + ki('outside_def 1Z (number_at l p) 1_000Z', 'outside_def 1Z (number_at l p) 999Z'),
 'a total of at most 19 columns': en('n <= 20Z', 'n <= 19Z') + li('outside 1Z n 20Z', 'outside 1Z n 19Z') + rf('outside_def 1Z n 20Z', 'outside_def 1Z n 19Z') + ki('outside_def 1Z (words k) 20Z', 'outside_def 1Z (words k) 19Z'),
 'lists of 9,999': en('words e <= 10_000Z', 'words e <= 9_999Z') + li('10_001Z <= number_at l (p + 1Z)', '10_000Z <= number_at l (p + 1Z)'), 'a key 0': en('Word (Some k) -> 1Z <= k | Word None', 'Word (Some k) -> 0Z <= k | Word None') + li('number_at l p <= 0Z', 'number_at l p < 0Z'),
 'a whole below 0': en('(if is_second i wanted then 0Z else -100_000_000_000_000Z)', '(-100_000_000_000_000Z)') + li('if divides l c (wanteds_at l) (number_at l 9Z) then 0Z else -100_000_000Z * 1_000_000Z', '-100_000_000Z * 1_000_000Z') + rf('let low = if is_second c f then 0Z else -100_000_000_000_000Z in', 'let low = -100_000_000_000_000Z in'),
 # The trend
 'crit is at least 10^8': LEAST('100_000_000Z', '< 100_000_000Z'), 'crit is at most 8 . 10^8': LEAST('800_000_000Z', '> 800_000_000Z'),
 'from 11 known years on the step back by one is left out': ro('let k = length l in let size = if s < 0Z then 0Z - s else s in', 'let k = length l in let size = (if s < 0Z then 0Z - s else s) + (if 11Z <= k then 1Z else 0Z) in')
   + rp('tied l r turn 1Z in\n  if down < up && is_clear (up - down) v crit then 1Z else if up < down && is_clear (down - up) v crit', 'tied l r turn 1Z in let more = (if 11Z <= used_from l r 1Z then 1Z else 0Z) in\n  if down < up && is_clear (up - down + more) v crit then 1Z else if up < down && is_clear (down - up + more) v crit')
   + rw('let size = if s < 0Z then 0Z - s else s in clear_is size', 'let size = (if s < 0Z then 0Z - s else s) + (if 11Z <= k then 1Z else 0Z) in clear_is size'),
 'ties of more than three do not count': ro('(many - 1Z) * (2Z * many + 5Z) + ties all rest', '(if 3Z < many then 0Z else (many - 1Z) * (2Z * many + 5Z)) + ties all rest') + rp('let[@def] tie (t_ : t) : t = (t_ - 1Z) * (2Z * t_ + 5Z)', 'let[@def] tie (t_ : t) : t = if 3Z < t_ then 0Z else (t_ - 1Z) * (2Z * t_ + 5Z)'),
 'a trend looks at the last 30 known years': ro(SIGN, 'let[@def] rec last30 (l : t list) : t list = match l with [] -> [] | _ :: rest -> if length l <= 30Z then l else last30 rest\n' + SIGN) + ro('(trend_sign crit v) 1Z\n(* [how]', '(trend_sign crit (last30 v)) 1Z\n(* [how]')
   + vl('(trend_sign crit v)', '(trend_sign crit (last30 v))', 'every') + fl('(trend_sign crit v)', '(trend_sign crit (last30 v))', 'every') + fl('trend_sign_def crit v', 'trend_sign_def crit (last30 v)', 'every'),
 'no trend when the first and the last known year are equal': ro(SIGN, 'let[@def] rec ends (l : t list) : t = match l with [] -> 0Z | v :: rest -> (match rest with [] -> v | _ :: _ -> ends rest)\nlet[@def] opens (l : t list) : t = match l with [] -> 0Z | v :: _ -> v\n' + SIGN) + ro('if s = 0Z || 18Z', 'if s = 0Z || opens l = ends l || 18Z'),
 'a year equal to the one before it is skipped in a trend': ro(SIGN, 'let[@def] rec apart (l : t list) : t list = match l with [] -> [] | v :: rest -> (match rest with w :: _ when v = w -> apart rest | _ -> v :: apart rest)\n' + SIGN) + ro('(trend_sign crit v) 1Z\n(* [how]', '(trend_sign crit (apart v)) 1Z\n(* [how]')
   + vl('(trend_sign crit v)', '(trend_sign crit (apart v))', 'every') + fl('(trend_sign crit v)', '(trend_sign crit (apart v))', 'every') + fl('trend_sign_def crit v', 'trend_sign_def crit (apart v)', 'every'),
 # The reader
 'an amount of 0 is read as a blank': en('type value_lines_read', SOFT + 'type value_lines_read') + en('Value_lines ({ village; amount } :: more, b)', 'Value_lines ({ village; amount = soft amount } :: more, b)')
   + pp('let[@def] rec other_value (l', 'let[@def] no_amount (l : word list) (p : t) : bool = is_mark l p || (is_number l p && number_at l p = 0Z)\nlet[@def] say_same (l : word list) (p : t) (q : t) : bool = if no_amount l p then no_amount l q else not (no_amount l q) && alike l p q\nlet[@def] rec other_value (l')
   + pp('not (alike l (q + 1Z) (p + 1Z))) || other_value', 'not (say_same l (q + 1Z) (p + 1Z))) || other_value') + pp('(number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z', '(number_at l (p + 1Z)) then 3Z else if no_amount l (q + 1Z) then 4Z')
   + sl('c.amount === word_at l (p + 1Z) && value_lines_here', 'c.amount === soft (word_at l (p + 1Z)) && value_lines_here') + sl('Value_lines (more, _) -> let c = { village; amount } :: more in', 'Value_lines (more, _) -> let c = { village; amount = soft amount } :: more in')
   + rf('is_right_key_def h.village; argument_is', 'is_right_key_def h.village; soft_def (word_at l (p + 1Z)); is_from_to_def (-100_000_000_000_000Z) h.amount 100_000_000_000_000Z; is_from_to_def (-100_000_000_000_000Z) (word_at l (p + 1Z)) 100_000_000_000_000Z; argument_is')
   + la('open Reduce_spec\n', 'open Reduce_spec\nopen Engine_spec\n') + la('0Z <= h && v === word_at l (h + 1Z))}', '0Z <= h && v === soft (word_at l (h + 1Z)))}')
   + la('let rec (other_values_are @ total)', 'let (say_same_is @ total) (l : word list) (p : t) (q : t) : {u : unit | same_word (soft (word_at l p)) (soft (word_at l q)) === say_same l p q} = same_word_def (soft (word_at l p)) (soft (word_at l q)); soft_def (word_at l p); soft_def (word_at l q); say_same_def l p q; no_amount_def l p; no_amount_def l q; alike_def l p q; word_is l p; word_is l q\nlet rec (other_values_are @ total)')
   + la('{u : unit | all_same_words (word_at l (q + 1Z)) (amounts_at k x)', '{u : unit | all_same_words (soft (word_at l (q + 1Z))) (amounts_at k x)') + la('all_same_words_def (word_at l (q + 1Z)) y;', 'all_same_words_def (soft (word_at l (q + 1Z))) y;') + la('word_is l p; alike_is l (q + 1Z) (p + 1Z); other_values_are', 'word_is l p; say_same_is l (q + 1Z) (p + 1Z); other_values_are')
   + la('alike_self l (q + 1Z); alike_is l (q + 1Z) (q + 1Z); word_is l (q + 1Z);', 'say_same_is l (q + 1Z) (q + 1Z); alike_self l (q + 1Z); number_def (soft (word_at l (q + 1Z))); say_same_def l (q + 1Z) (q + 1Z); no_amount_def l (q + 1Z); soft_def (word_at l (q + 1Z)); word_is l (q + 1Z);'),
 'the years behind the hundredth are not read for the first of two watersheds': en('Rows (cells_of a :: more, b)', 'Rows ((if 100Z < years && 2Z <= n then first_cells 100Z (cells_of a) else cells_of a) :: more, b)'),
 'only the first 10,000 lines of the lists are read': en('type list_lines_read', FIRST + 'type list_lines_read') + en('Some { columns_; names_; lists_; values_', 'Some { columns_; names_; lists_ = (match lists_ with No_lists -> No_lists | Lists x -> Lists (firsts 10_000Z x)); values_'),
 # Refusals more than the rule has
 'at most 200 columns': en('k.some_f <= 1_000Z &&', 'k.some_f <= 1_000Z && k.some_c <= 200Z &&') + li('1_001Z <= number_at l 9Z ||', '1_001Z <= number_at l 9Z || 201Z <= number_at l 6Z ||'),
 'at most 250 layers of amounts': en('k.some_f <= 1_000Z &&', 'k.some_f <= 1_000Z && k.some_v <= 250Z &&') + li('1_001Z <= number_at l 9Z ||', '1_001Z <= number_at l 9Z || 251Z <= number_at l 8Z ||'),
 'at most 1,000 lines of lists': en('let[@def] right_sizes (k', 'let[@def] rec size_lines (l : list_line list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + size_lines rest\nlet[@def] right_sizes (k') + en('&& lists_short q.lists_', '&& lists_short q.lists_ && (match q.lists_ with No_lists -> true | Lists l -> size_lines l <= 1_000Z)')
   + li('1_001Z <= number_at l 9Z ||', '1_001Z <= number_at l 9Z || 1_001Z <= how_many_lists l ||') + rf('let (names_right @ total)', 'let rec (size_told @ total) (x : list_line list) : {u : unit | size_lines x = how_many_list_lines x} = size_lines_def x; how_many_list_lines_def x; match x with [] -> () | _ :: more -> size_told more\nlet (names_right @ total)')
   + rf('Lists x -> lines_right l (lists_at l + 2Z) x\nlet (ranges_are', 'Lists x -> size_told x; lines_right l (lists_at l + 2Z) x\nlet (ranges_are'),
 'at most 50,000 watersheds': en('let[@def] right_sizes (k : counts) (q : engine) : bool = ', 'let[@def] rec size_rows (l : cell list list) : t = match l with [] -> 0Z | _ :: rest -> 1Z + size_rows rest\nlet[@def] rec few_rows (l : column list) : bool = match l with [] -> true | x :: rest -> size_rows x.rows_ <= 50_000Z && few_rows rest\nlet[@def] right_sizes (k : counts) (q : engine) : bool = few_rows q.columns_ && '),
 # The reasons
 'lists that differ are said to be blank': ly('then Unlisted 3Z else', 'then Unlisted 4Z else') + pp('(how_many_lists l) then 3Z else', '(how_many_lists l) then 4Z else'), 'amounts that differ are said to be blank': ly('then missing 3Z else', 'then missing 4Z else') + pp('(number_at l (p + 1Z)) then 3Z else', '(number_at l (p + 1Z)) then 4Z else'),
 'a trend of too few years is said to be blank': re_('trend_of 1Z gaps q.crit (single row)', '(let e = trend_of 1Z gaps q.crit (single row) in if e.lack = 5Z then { e with lack = 4Z } else e)') + pp('then trend_why l r 1Z gaps', 'then (let y = trend_why l r 1Z gaps in if y = 5Z then 4Z else y)') + ki('tells_def l w p (trend_of 1Z gaps x.q.crit e)', 'tells_def l w p (single_figure x.q (own_of x v) x.f)')
   + fl('turn_told gaps q.crit row\n', 'begin turn_told gaps q.crit row; let y = trend_of 1Z gaps q.crit (single row) in as_value_def y; as_value_def e; let b = is_given gaps (known_cells row) (many row) && 5Z <= known_cells row in is_turn_def (One (as_value y)) b; is_turn_def (One (as_value e)) b end\n')
   + tl('as_value_def (trend_of 1Z gaps q.crit e)', 'as_value_def (single_figure q own f)'),
 'a part says why a first number is missing before any second one': ro('let[@def] rec first_gap_of (l', 'let[@def] rec first_x (l : pair list) : t = match l with [] -> 0Z | e :: rest -> if e.x.why <> 0Z then e.x.why else first_x rest\nlet[@def] rec first_gap_of (l') + ro('let why = first_gap_of l in if why', 'let why = (if first_x l <> 0Z then first_x l else first_gap_of l) in if why')
   + vl('let (gaps_told @ total)', 'let rec (first_told @ total) (e : pair list) : {u : unit | first_x e = 0Z || first_gap_of e <> 0Z} = first_x_def e; first_gap_of_def e; match e with [] -> () | x :: more -> first_told more; gap_of_def x\nlet (gaps_told @ total)')
   + vl('sums_told l; cells_up l; why_pairs_def gaps e;', 'sums_told l; cells_up l; first_told e; why_pairs_def gaps e;') + vl('let a = one_year l in sums_told a;', 'let a = one_year l in sums_told a; first_told (single a);') + fl('beside_told a b; why_pairs_def gaps e;', 'beside_told a b; first_told e; why_pairs_def gaps e;'),
 # What no line says, the names and what is read
 'without the layer of lists every list is empty': ly('| No_lists -> Unlisted 1Z', '| No_lists -> Listed []') + ix('No_tree -> Unlisted 1Z', 'No_tree -> Listed []') + pp('if number_at l (lists_at l) = 0Z then 1Z else if q < 0Z then 2Z', 'if number_at l (lists_at l) = 0Z then 0Z else if q < 0Z then 2Z') + pp('list_why l w = 0Z && one_fulfils', 'number_at l (lists_at l) <> 0Z && list_why l w = 0Z && one_fulfils') + pp('or_else (list_why l w) (first_silent l (layer_at l (number_at l (p + 4Z))) (q + 2Z) (list_end l q))', 'or_else (list_why l w) (if number_at l (lists_at l) = 0Z then 0Z else first_silent l (layer_at l (number_at l (p + 4Z))) (q + 2Z) (list_end l q))') + la('| Listed a -> list_why l k = 0Z && 0Z <= words a && list_end', '| Listed a -> list_why l k = 0Z && (if number_at l (lists_at l) = 0Z then a === [] else true) && (number_at l (lists_at l) = 0Z || 0Z <= words a && list_end') + la('Latest_laws.words_stand l (q + 2Z) a} =\n  lists_here_def', 'Latest_laws.words_stand l (q + 2Z) a)} =\n  lists_here_def') + el('  | Unlisted r -> or_else_def', '  | Listed _ when number_at l (lists_at l) = 0Z -> let none : word list = [] in different_def [] none; let e = amounts_of values (different [] none) in amounts_of_def values []; Pattern_spec.of_any_def op limit e; Pattern_spec.some_holds_def op limit e; Pattern_spec.first_unknown_def e; or_else_def 0Z 0Z; one_if_def false; over_def 0Z 0Z; known_def 0Z; state_told l w c k.unknown 0Z false\n  | Unlisted r -> if number_at l (lists_at l) = 0Z then or_else_def (list_why l w) 0Z else (); or_else_def'),
 'an absent layer of amounts is 0': ly('| No_layer -> missing 1Z', '| No_layer -> known 0Z') + ix('No_values_tree -> missing 1Z', 'No_values_tree -> known 0Z') + pp('if number_at l p = 0Z then 1Z else if q < 0Z then 2Z else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z', 'if number_at l p = 0Z then 0Z else if q < 0Z then 2Z else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z') + ZERO('number_at l p = 0Z') + HINT,
 'a blank amount is a known 0': ly('match v with Word None -> missing 4Z', 'match v with Word None -> missing 0Z') + pp('if number_at l p = 0Z then 1Z else if q < 0Z then 2Z else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z', 'if number_at l p = 0Z then 1Z else if q < 0Z then 2Z else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 0Z else 0Z') + la('num_def c; missing_def 1Z;', 'num_def c; missing_def 0Z; missing_def 1Z;') + HINT,
 'a village without a line has 0': ly('match amounts_at k l with [] -> missing 2Z', 'match amounts_at k l with [] -> missing 0Z') + pp('if number_at l p = 0Z then 1Z else if q < 0Z then 2Z else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z', 'if number_at l p = 0Z then 1Z else if q < 0Z then 0Z else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z') + ZERO('number_at l p <> 0Z && q < 0Z') + HINT,
 'two amounts that differ are 0': ly('if not (all_same_words v rest) then missing 3Z', 'if not (all_same_words v rest) then missing 0Z') + pp('if number_at l p = 0Z then 1Z else if q < 0Z then 2Z else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 3Z else if is_mark l (q + 1Z) then 4Z else 0Z', 'if number_at l p = 0Z then 1Z else if q < 0Z then 2Z else if other_value l k q (p + 2Z) (number_at l (p + 1Z)) then 0Z else if is_mark l (q + 1Z) then 4Z else 0Z') + ZERO('number_at l p <> 0Z && 0Z <= q && other_value l k q (p + 2Z) n') + HINT,
 'the second layer is the first': re_('(l : values list) (i : t) : values = match l with [] -> No_layer | x :: rest -> if i <= 1Z then x', '(l : values list) (i : t) : values = match l with [] -> No_layer | x :: rest -> if i <= 2Z then x') + ix('| x :: rest -> if i <= 1Z then x else kept_at', '| x :: rest -> if i <= 2Z then x else kept_at') + li('layers_end l (layers_at l) (v - 1Z)', 'layers_end l (layers_at l) (if v <= 2Z then 0Z else v - 2Z)') + la('let q = layers_end l p (v - 1Z) in 0Z <= q && is_values', 'let q = layers_end l p (if v <= 2Z then 0Z else v - 2Z) in 0Z <= q && is_values') + la('layers_end_def l p (v - 1Z);', 'layers_end_def l p (if v <= 2Z then 0Z else v - 2Z);') + la('| c :: more -> if v = 1Z then ()', '| c :: more -> if v <= 2Z then ()'),
 'semi critical has the code 2': ns('99Z; 97Z; 108Z ]; code = 1Z };', '99Z; 97Z; 108Z ]; code = 2Z };') + np('105Z; 99Z; 97Z; 108Z ] then 1Z\n  else if is_spelled l q stop [ 99Z;', '105Z; 99Z; 97Z; 108Z ] then 2Z\n  else if is_spelled l q stop [ 99Z;') + nl('code = 1Z } :: t2 in looked_up_def text t1;\n  let t0 = { letters = n0; code = 0Z } :: t1 in looked_up_def text t0;\n  ()\nlet (nothing_is', 'code = 2Z } :: t2 in looked_up_def text t1;\n  let t0 = { letters = n0; code = 0Z } :: t1 in looked_up_def text t0;\n  ()\nlet (nothing_is') + vl('99Z; 97Z; 108Z ]; code = 1Z }', '99Z; 97Z; 108Z ]; code = 2Z }', 'every'),
 'a text in no table is blank': ns('if code < 0Z then missing 5Z', 'if code < 0Z then missing 4Z') + np('else no_answer_if (code_at l table p < 0Z)', 'else if code_at l table p < 0Z then 4Z else 0Z'),
 'safe has the code 3': ns('{ letters = [ 115Z; 97Z; 102Z; 101Z ]; code = 0Z };', '{ letters = [ 115Z; 97Z; 102Z; 101Z ]; code = 3Z };') + np('if is_spelled l q stop [ 115Z; 97Z; 102Z; 101Z ] then 0Z', 'if is_spelled l q stop [ 115Z; 97Z; 102Z; 101Z ] then 3Z') + nl('code = 0Z } :: t1 in looked_up_def text t0;\n  ()\nlet (nothing_is', 'code = 3Z } :: t1 in looked_up_def text t0;\n  ()\nlet (nothing_is') + vl('{ Names_spec.letters = [ 115Z; 97Z; 102Z; 101Z ]; code = 0Z }', '{ Names_spec.letters = [ 115Z; 97Z; 102Z; 101Z ]; code = 3Z }'),
 'a name of more than 100 letters has no answer': ns('if same_letters text [] || same', 'if 100Z < words l then missing 5Z else if same_letters text [] || same') + np('else if says_nothing l', 'else if 100Z < number_at l (p + 1Z) then 5Z else if says_nothing l') + vl('  Names_spec.code_of_def 1Z (Names_spec.Text (as_words (not_accessed ())));', '  as_words_def [ 78Z; 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; words_def (as_words [ 78Z; 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); as_words_def [ 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; words_def (as_words [ 111Z; 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); as_words_def [ 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; words_def (as_words [ 116Z; 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); as_words_def [ 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; words_def (as_words [ 32Z; 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); as_words_def [ 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; words_def (as_words [ 65Z; 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); as_words_def [ 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; words_def (as_words [ 99Z; 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); as_words_def [ 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]; words_def (as_words [ 99Z; 101Z; 115Z; 115Z; 101Z; 100Z ]); as_words_def [ 101Z; 115Z; 115Z; 101Z; 100Z ]; words_def (as_words [ 101Z; 115Z; 115Z; 101Z; 100Z ]); as_words_def [ 115Z; 115Z; 101Z; 100Z ]; words_def (as_words [ 115Z; 115Z; 101Z; 100Z ]); as_words_def [ 115Z; 101Z; 100Z ]; words_def (as_words [ 115Z; 101Z; 100Z ]); as_words_def [ 101Z; 100Z ]; words_def (as_words [ 101Z; 100Z ]); as_words_def [ 100Z ]; words_def (as_words [ 100Z ]); as_words_def []; words_def (as_words []); words_def []; Names_spec.code_of_def 1Z (Names_spec.Text (as_words (not_accessed ())));'),
 'words behind the last pattern are Argument': en('Pattern_spec.Table (table, []) -> Some { columns_; names_; lists_; values_; wanted_; table } | _ -> None', 'Pattern_spec.Table (table, []) -> Some { columns_; names_; lists_; values_; wanted_; table } | Pattern_spec.Table (p :: more, _ :: _) -> Some { columns_; names_; lists_; values_; wanted_; table = { Pattern_spec.counted = Odd; conditions = p.Pattern_spec.conditions } :: more } | _ -> None') + ak('(not (columns_told q.columns_) || l === write_question q)}', '(not (columns_told q.columns_) || l === write_question q || not (is_table (ten_to 300Z) k.some_f q.table))}') + ak('write_question_def { columns_; names_; lists_; values_; wanted_; table } | _ -> ()', 'write_question_def { columns_; names_; lists_; values_; wanted_; table } | Table (p :: more, _ :: _) -> let odd = { counted = Odd; conditions = p.conditions } in is_from_to_def 0Z Odd 1Z; is_table_def (ten_to 300Z) k.some_f (odd :: more); long_def (p :: more); long_def (odd :: more) | _ -> ()') + ak('engine_whole w k rest; (if 0Z <= w', 'right_arguments_def k q; engine_whole w k rest; (if 0Z <= w'),
}
# In these the files between the definition and the words for a reader are compiled on trust, as if each of them held with the change, and words.ml is not asked. The laws for a reader are proved.
TRUST = ('a trend looks at the last 30 known years', 'no trend when the first and the last known year are equal', 'a year equal to the one before it is skipped in a trend', 'the years behind the hundredth are not read for the first of two watersheds',
         'only the first 10,000 lines of the lists are read', 'at most 50,000 watersheds', 'a part says why a first number is missing before any second one', 'words behind the last pattern are Argument')
MODEL = {
 'an absent list is empty': ("found.append([NO(why)] if why else", "found.append([] if why else"), 'a village below 1': ('if v is not None and v >= 1]', 'if v is not None]'), 'five known years are too few': ('n < 5', 'n < 6'), 'the total for the mean': ('len(known(l))), 0)', '1), 0)'), 'parts with a whole of 0': ('p[1] > 0]', 'p[1] > 1]'), 'above the limit': ('s >= limit', 's > limit'), 'no line is not known': ('in (1, 5) else', 'in (1, 2, 5) else'),
 'not assessed is stressed': ("(code == 4 and unrated)", "(code == 3 and unrated)"), 'amounts that differ': ('NO(3) if any(', 'NO(4) if any('), 'unknown before fails': ("(0, 0) if (0, 0) in s else next((c for c in s if c[1]), (1, 0))", "next((c for c in s if c[1]), (0, 0) if (0, 0) in s else (1, 0))"), 'every pattern counts': ('holds += counted and', 'holds += 1 and'), 'the tehsil in two watersheds': ('int(a > 0)', 'int(a > 1)'),
 'unknown and fails change places': ('(0, 0) if unknown or not why', '(0, 0) if not unknown or not why'), 'ten thousand villages are too many': ('len(l) > 10_000', 'len(l) >= 10_000'), 'crit up to 10^9 - 1': ('10 ** 9) and all(figure', '10 ** 9 - 1) and all(figure'), 'a sign of 1,114,111': ('1_114_111', '1_114_110'),
}
GIVEN = {x: (built / f'{x}.ml').read_text() for x in ('contract', 'words', 'letters', 'premises') if (built / f'{x}.ml').exists()}
if len(GIVEN) < 4: sys.exit('run build.sh first')
CALLS = re.search(r'^told=.*?/said\.txt [^\n]*$', (here / 'build.sh').read_text(), re.M | re.S)[0]
def behind(file, text): return [(file, None, text)]
OTHER = 'the compiler reads something else'; NO_OTHER = 'let (no_other_values @ total)'; NO_OTHER_LAW = re.search(r'^let \(no_other_values @ total\).*\n', GIVEN['contract'], re.M)[0]; A_RIGHT = '(a : {a : Bigint.t option list | Rule_plain.right l a})'
IS_SHORT = '\nlet[@def] is_short (l : Bigint.t option list) : bool = match l with [] -> true | _ :: r -> (match r with [] -> true | _ -> false)\n'
SHORT_A = ('contract', A_RIGHT, A_RIGHT[:-2] + ' && Rule_laws.is_short a})')
def equation(text, proof): return [('words', None, f'let (rule_laws_is_short @ total) (l : Bigint.t option list) : {{ok : unit | Rule_laws.is_short l === ({text})}} = {proof}\n')]
# run.ml asks Program.next for one line after the other. Here its type says less, or that of `first`, and the code may give less too. The laws ask a second function that says all, so their proofs hold.
def says_less(file, name, change, gives=None):
    text = (built / f'{file}.ml').read_text(); whole = re.search(rf'^let \({name} @ total\).*?(?=\n\n|\Z)', text, re.M | re.S)[0].rstrip('\n'); said = whole[:whole.index(' @ unique =') + len(' @ unique =')]; less = change(said); M = file.capitalize()
    if less == said: sys.exit(f'{name} says the same')
    loops = [f.stem for f in sorted(built.glob('*.ml')) if f.stem != 'run' and f'{M}.{name} s' in f.read_text()]
    return [(file, whole, f'{less} {gives}' if gives else less + whole[len(said):]), (file, None, '\n' + whole.replace(f'({name} @ total)', f'(all_{name} @ total)') + '\n')] + [(f, f'{M}.{name} s', f'{M}.all_{name} s') for f in loops]
READ = {'lists have at most two things, by a name with a prime in contract.ml': ('marks.py', 'gives another meaning to the type list', [('contract', NO_OTHER_LAW, '')] + behind('contract', "\ntype 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ :: _ -> false | _ -> true)}\n" + NO_OTHER_LAW)),
 'a type with a condition whose name has a prime': ('marks.py', 'has a type with a condition: few', behind('rule_laws', "\ntype few = {n' : Bigint.t | n' = 1Z}\n")), 'a name for a type of the library in premises.ml': ('marks.py', 'gives another meaning to the type option', behind('premises', "\ntype 'a option = Some of 'a | None\n")),
 'a second name of a file in contract.ml': ('marks.py', 'gives a module', behind('contract', '\nmodule R = Rule_laws\n')),
 'a sign with a meaning of its own': ('marks.py', 'gives a meaning to the sign &&', behind('rule_laws', '\nlet (( && ) @ total) (a : bool) (b : bool) : {r : bool | r === (if a then b else false)} = if a then b else false\n'), 'KEEP'),
 'a sign with a meaning of its own inside a law': ('marks.py', 'gives a meaning to the sign &&', behind('rule_laws', '\nlet (inside @ total) (a : bool) : bool = let ( && ) (x : bool) (y : bool) : bool = if x then y else false in a && a\n'), 'KEEP'),
 'the equation of a word of a file of proofs says that it is itself': ('marks.py', 'the equation for Rule_laws.is_short says that it is itself', behind('rule_laws', IS_SHORT) + [SHORT_A] + equation('Rule_laws.is_short l', '()'), 'KEEP'),
 'the equation of a word of a file of proofs is true and does not say all': ('marks.py', 'an equation for Rule_laws.is_short, whose definition is not compared', behind('rule_laws', IS_SHORT) + [SHORT_A] + equation('match l with [] -> true | _ -> Rule_laws.is_short l', 'Rule_laws.is_short_def l'), 'KEEP'),
 'a word of a file of proofs in contract.ml': ('said.py', OTHER, behind('rule_laws', IS_SHORT) + [SHORT_A]),
 'an equation is gone': ('marks.py', 'no equation for compared of figure_plain', [('LINE', 'reader_compared_is', '')]), 'the equation of a word of the definition is gone': ('marks.py', 'Rows_spec.trend_of is explained by Rows_spec.trend_sign, which has no equation', [('LINE', 'trend_sign_is', '')]),
 'nothing names a word of the definition but the statements, and its equation is gone': ('said.py', OTHER, [('LINE', 'columns_fit_is', ''), ('LINE', 'right_ranges_is', '')]), 'the words of figure_plain.ml need no equation, and one is gone': ('marks.py', 'an equation for Figure_plain.all_are_known, whose definition is not compared', [('CALLS', ' figure_plain.ml', ''), ('LINE', 'reader_compared_is', '')], 'KEEP'),
 'the words of figure_plain.ml are in a file of another folder': ('marks.py', 'has words of the second statement and is not looked at', [('SHARED', 'figure_plain', '')]),
 'a premise that is always true, in contract.ml': ('said.py', OTHER, [('contract', 'let (contract @ total) (s : string)', 'let (contract @ total) (s : {s : string | s === s})')]),
 'one answer only, for answers of one value': ('said.py', OTHER, [('contract', A_RIGHT, A_RIGHT[:-2] + ' && (match a with [ _ ] -> true | _ -> false)})')]),
 'a trend can be 2 in a law for a reader, and the equation says so too': ('said.py', OTHER, [('figure_plain', '-1Z <= f.up && f.up <= 1Z', '-1Z <= f.up && f.up <= 2Z'), ('words', '-1Z <= f.up && f.up <= 1Z', '-1Z <= f.up && f.up <= 2Z')]),
 'the next place need not be further on': ('said.py', OTHER, says_less('program', 'next', lambda t: t.replace(' && p.from < later.from', ''))),
 'a line of the program can be any text': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(Line \(t, later\) -> ).*?(?=is_place)', r'\1', t))),
 'the program can end with lines left': ('said.py', OTHER, says_less('program', 'next', lambda t: re.sub(r'(\| Done -> ).*', r'\1true', t), 'Done')),
 'the program can begin behind the first line': ('said.py', OTHER, says_less('program', 'first', lambda t: t.replace(' && p.from = 0', ''), '{ from = View.length s }'))}
D = 'native/pattern_engine/'; W = 'native/watershed_texts/'; EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in ('examples.py', 'effects.py', 'runner_test.py', 'model.py', 'breaks.py')}
BUILD = {**EMPTY, 'the shared marks.py is empty': (W + 'marks.py', None, 'marks.py is another one'), 'one example is removed': (D + 'examples.py', ("ask(g, '5.11', published([], []), answer([], [(0, 0)] * 8))", 'pass'), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'run.ml is not that of'),
 'another against_reference.py': (D + 'against_reference.py', '\n', 'against_reference.py is another one'), 'a step on trust': (D + 'reduce_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 1Z} = assume_ (1Z = 1Z)\n', 'reduce_laws'), 'a law that is not total': (D + 'rule_laws.ml', '\nlet nonsense (u : unit) : unit = u\n', 'let nonsense'), 'a false law': (D + 'rule_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'),
 'the law of one answer says less': (D + 'rule_laws.ml', ('let (one_answer @ total)', 'let (one_answer_ @ total)'), 'rror'), 'a word is hidden': (D + 'rule_plain.ml', '\nlet (is_nearest @ total) (b : bool) : bool = b\n', 'is_nearest of Rule_plain hides that of'), 'a word without an equation': (D + 'patterns_plain.ml', '\nlet[@def] extra (b : bool) : bool = b\n', 'no equation for extra'), 'an equation is another one': (D + 'build.sh', ('Lines_plain.engine_size l === (', 'Lines_plain.engine_size l === (false || '), 'engine_size'),
 'an equation for a word of the definition does not say all': (D + 'build.sh', ('Reduce_spec.first_of l === (match l with [] -> 0Z | i :: _ -> Cell_spec.number i)', 'Reduce_spec.first_of l === (match l with [] -> 0Z | _ -> Reduce_spec.first_of l)'), 'no equation for first_of of reduce_spec: what is written says something else than its definition'),
 'a module in a file': (D + 'layer_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a class of OCaml': (D + 'layer_laws.ml', '\nclass x = object end\n', 'holds a module'), 'a file of the steps is changed': (W + 'rows_spec.ml', '\n', 'a file of another folder has changed'), 'a law of the steps is changed': (W + 'names_laws.ml', '\n', 'a file of another folder has changed'), 'the words of the steps are taken out': (W + 'build.sh', ("\ncat > build/watershed_texts/words.ml <<'END'", "\ncat > build/watershed_texts/other.ml <<'END'"), 'quation'),
 'order.txt is shorter': (D + 'order.txt', ('rule_laws\n', ''), 'order.txt has other files'), 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'), 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'),
 'a figure for a reader has a cap': (D + 'figure_plain.ml', ('(all_known_sum rows) 1Z', '(if 1_000_000Z < all_known_sum rows then 1_000_000Z else all_known_sum rows) 1Z'), 'could not be proved'), 'a function without its kind': (D + 'glue.txt', ('reduce_spec year_tests', 'reduce_spec'), 'not listed: reduce_spec year_tests'),
 'a law for a reader ranges over fewer lines': (D + 'close_laws.ml', '\ntype narrow = {n : t | n = 1Z}\n', 'condition'),
 'said.py is empty': ('native/said.py', None, 'said.py is another one'), 'the text of the statements is another one': (D + 'said.txt', '\n', OTHER),
 'a law of contract.ml asks for more': (D + 'build.sh', ('let (contract @ total) (s : string) :', 'let (contract @ total) (s : {s : string | s === s}) :'), OTHER), 'a name of a type of the library': (D + 'rule_laws.ml', "\ntype 'a list = {l' : 'a Stdlib.List.t | (match l' with _ :: _ :: _ -> false | _ -> true)}\n", 'gives another meaning to the type list'),
 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'z3'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

def altered(name, changes):
    texts = {}
    for file, a, b, *every in changes:  # with one word more, each of the places is changed
        t = texts.get(file, TEXT[file])
        if t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        texts[file] = t.replace(a, b)
    return texts
def folder(kind, name): d = built / 'breaks' / re.sub(r'\W+', '_', f'{kind} {name}'); shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); return d
def copied(dir, texts):
    """The compiled files in front of the first changed one, and the texts of the others, which are compiled again."""
    first = min((ALL.index(x) for x in texts if x in ALL), default=len(ALL)); again = ALL[first:]
    for x in ALL:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            p = built / f'{x}.{end}'
            if p.exists() and (x not in again or end in ('ml', 'mli')): shutil.copy2(p, dir)
    for x, t in texts.items(): (dir / f'{x}.ml').write_text(t)
    return again
class Late:  # what a tool gives that took too long
    returncode = -99; stdout = ''; stderr = 'Error: canceled, the limit of time was reached'
def call(args, **more):
    try: return subprocess.run(args, capture_output=True, text=True, timeout=LIMIT, **more)
    except subprocess.TimeoutExpired: return Late
def compiled(dir, files, *more):
    for x in files:
        r = call([voxc, '-O3', '-w', '+228-222', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=dir)
        if r.returncode:  # the first error with a counterexample, and else the first
            ends = [m.start() for m in re.finditer(r'^Error', r.stderr, re.M)] or [0]; line = lambda at: r.stderr[at:].split('\n')[0]; at = next((a for a in ends if 'counterexample' in line(a)), ends[0])
            return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), line(at)
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(r): return bool(r) and 'counterexample' not in r[2] and any(p in r[2] for p in ('returned unknown', 'canceled', 'resource limit'))
def written(dir):
    """The program without the laws, and the first of the answers written out in examples.py that it does not give."""
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = call([sys.executable, '-I', '-B', here / 'examples.py', dir / 'pattern_engine', 'written'], env=os.environ | {'TMPDIR': str(dir)}) if not l.returncode else l
    return t.returncode == 1 and t.stdout.startswith('WRONG'), (t.stdout or t.stderr).strip().split('\n')[0][:120] if t.returncode else 'NOT FOUND by examples.py'
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again)
    try:
        if gave_up(r): return None, f'Vox, {r[0]} line {r[1]}: {r[2][:80]}'
        if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
        if r is None: return False, 'NOT REJECTED'
        x, line, why = r; good = any(p in why for p in PROOF) and x in LAWS; said = f'Vox, {x} line {line}: {why[:60]}'
        if kind == 'LOOSE' or not good: return good, said
        found, what = written(dir); return found, f'{said}; {what}'
    finally: shutil.rmtree(dir)
def link(dir): return call([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'pattern_engine'], cwd=dir)
# {1 The contract, asked of single lines}
# The statements of contract.ml are taken from the built file as they stand and made into tests: for a law of (x : {x : t | C}) with the statement P the test is P for given values, with
# the words of figure_plain.ml, asked_plain.ml and reason_plain.ml as programs. A test that is false with a change shows that this statement is false, whatever steps lead to it.
# Those of SHAPE say nothing of the definition: they are about the program, about the second statement, or compare words for a reader with each other.
SHAPE = {'contract', 'no_other', 'no_other_lines', 'no_other_words', 'right_values', 'no_other_values', 'is_the_same', 'asks_one', 'condition_more', 'conditions_in_any_order', 'counted_together', 'watershed_more', 'others_stay', 'watersheds_in_any_order',
         'village_more', 'village_twice', 'year_more', 'year_of_share_more', 'year_of_years_more', 'text_of', 'parts_of_text', 'characters_of', 'word_of', 'parts_of_word', 'place_of', 'sort_is', 'given'}
DRIVER = r'''
let number_of (s : string) : t = let n = String.length s in let rec go i (v : t) = if Stdlib.( >= ) i n then v else go (Stdlib.( + ) i 1) (v * 10Z + Bigint.of_int (Stdlib.( - ) (Char.code s.[i]) 48)) in if Char.equal s.[0] '-' then 0Z - go 1 0Z else go 0 0Z
let is_whole s = let n = String.length s in let from = if Stdlib.( > ) n 1 && Char.equal s.[0] '-' then 1 else 0 in let rec go i = Stdlib.( >= ) i n || (Stdlib.( >= ) (Char.code s.[i]) 48 && Stdlib.( <= ) (Char.code s.[i]) 57 && go (Stdlib.( + ) i 1)) in go from
let words (s : string) : Word_spec.word list = List.filter_map (fun w -> if String.equal w "" then None else Some (if String.equal w "M" then Word_spec.Word None else if is_whole w then Word_spec.Word (Some (number_of w)) else Word_spec.Odd)) (String.split_on_char ' ' s)
let line = ref 0
let asks name (b : bool) = if not b then begin Printf.printf "FALSE %s line %d\n" name !line; exit 1 end
(* All of a short list, and of a long one the first and the last two. *)
let some l = let n = List.length l in if Stdlib.( <= ) n 5 then l else [List.nth l 0; List.nth l 1; List.nth l (Stdlib.( - ) n 2); List.nth l (Stdlib.( - ) n 1)]
let upto (low : t) (high : t) : t list = if high < low then [] else if high - low < 5Z then (let rec go i = if high < i then [] else i :: go (i + 1Z) in go low) else [low; low + 1Z; high - 1Z; high]
let numbers l = List.filter_map (fun w -> match w with Word_spec.Word v -> v | Word_spec.Odd -> None) l
let question (w : t) (crit : t) (unrated : t) (q : Engine_spec.engine) =
  let layers = Layers_spec.No_layer :: some q.Engine_spec.values_ in let lists = q.Engine_spec.lists_ in
  let lines = match lists with Layers_spec.No_lists -> [] | Layers_spec.Lists l -> some l in
  let bag b = match b with Layers_spec.Blank -> [] | Layers_spec.Full e -> e in
  let named = List.concat_map (fun x -> some (bag x.Layers_spec.bag)) lines in
  List.iter (fun v -> let own = match v with Layers_spec.No_layer -> [] | Layers_spec.Layer l -> some l in
    let readable = match v with Layers_spec.No_layer -> true | Layers_spec.Layer l -> Figure_plain.no_odd l in
    if readable then List.iter (fun k -> asks "no_amount_without_lines" (no_amount_without_lines v k);
      match v with Layers_spec.No_layer -> () | Layers_spec.Layer l -> List.iter (fun n -> asks "amount_of_lines" (amount_of_lines l k n)) (0Z :: numbers (List.map (fun x -> x.Layers_spec.amount) own)))
      (some (numbers named) @ numbers (List.map (fun x -> x.Layers_spec.village) own) @ [1Z; 11Z])) layers;
  List.iter (fun k -> asks "no_list_without_lines" (no_list_without_lines lists k);
    match lists with Layers_spec.No_lists -> () | Layers_spec.Lists l -> List.iter (fun e -> asks "list_of_lines" (list_of_lines l k e)) ([] :: List.map (fun x -> bag x.Layers_spec.bag) lines))
    (upto 1Z w @ numbers (List.map (fun x -> x.Layers_spec.watershed) lines));
  List.iter (fun g -> asks "layer_of_its_number" (layer_of_its_number q.Engine_spec.values_ g.Reduce_spec.columns)) (some q.Engine_spec.wanted_);
  List.iter (fun l -> List.iter (fun n -> match n with Names_spec.Unnamed r -> asks "code_of_none" (code_of_none 0Z r); asks "code_of_none" (code_of_none 1Z r) | Names_spec.Text s -> asks "code_of_name" (code_of_name 0Z s); asks "code_of_name" (code_of_name 1Z s)) (some l)) (some q.Engine_spec.names_);
  if 0Z <= w then asks "each_watershed_once" (each_watershed_once w unrated crit q);
  if Asked_plain.is_shaped w q then asks "written_as_read" (written_as_read w q (Asked_plain.long q.Engine_spec.names_))
let answered_line l a (x : Figure_plain.asked) =
  let q = x.Figure_plain.q in asks "whole_answer" (whole_answer l a x); asks "read_as_written" (read_as_written l a x);
  let conditions = some (List.concat_map (fun p -> some p.Pattern_spec.conditions) (some q.Engine_spec.table)) in
  List.iter (fun i -> List.iter (fun f -> asks "each_figure" (each_figure l a x i f); asks "each_trend" (each_trend l a x i f); asks "each_reason" (each_reason l a x i f); asks "each_village_reason" (each_village_reason l a x i f);
    List.iter (fun c -> asks "each_village_figure" (each_village_figure l a x i f c)) conditions) (upto 1Z (Asked_plain.long q.Engine_spec.wanted_))) (upto 0Z (x.Figure_plain.w - 1Z));
  if x.Figure_plain.unrated_ = 1Z then (match some (upto 0Z (x.Figure_plain.w - 1Z)) with [] -> () | all -> List.iter (fun g -> if Cell_spec.number g.Reduce_spec.kind = 7Z && Cell_spec.number g.Reduce_spec.extra = 1Z then
    List.iter (fun i -> List.iter (fun j -> asks "unrated_is_blank" (unrated_is_blank (Figure_plain.given_of x) g (Figure_plain.own_of_it x i) (Figure_plain.own_of_it x j))) all) all) (some q.Engine_spec.wanted_))
let one s =
  incr line; let l = words s in let a = Question_spec.reply l in asks "each_beginning" (each_beginning l a);
  match l with
  | Word_spec.Word (Some five) :: Word_spec.Word (Some entry) :: Word_spec.Word (Some w) :: unknown :: unrated :: crit :: Word_spec.Word (Some c) :: Word_spec.Word (Some n) :: Word_spec.Word (Some v) :: Word_spec.Word (Some f) :: Word_spec.Word (Some p) :: rest when five = 5Z && entry = 315Z && 0Z <= w && w <= 100_000Z && 0Z <= c && 0Z <= n && 0Z <= v && 0Z <= f && 0Z <= p ->
    let k = { Engine_spec.some_c = c; some_n = n; some_v = v; some_f = f; some_p = p } in asks "read_is_line" (read_is_line w k rest);
    (match Engine_spec.engine_of w k rest with
     | None -> ()
     | Some q -> let num = Cell_spec.number in question w (num crit) (num unrated) q;
       if Plain.gives a 0Z 0Z then answered_line l a { Figure_plain.w; unknown = num unknown; unrated_ = num unrated; crit_ = num crit; q })
  | _ -> ()
let () = asks "not_accessed_is" (not_accessed_is ()); List.iter one (In_channel.with_open_bin Sys.argv.(1) In_channel.input_lines); Printf.printf "all hold for %d lines\n" !line
'''
def closing(s, i):
    """The place behind the bracket that closes the one at [i]."""
    depth = 0
    for j in range(i, len(s)):
        depth += (s[j] in '({[') - (s[j] in ')}]')
        if not depth: return j + 1
def bare(s): return re.sub(r'\(\*.*?\*\)', '', s, flags=re.S).replace('===', '=~=')
def as_programs(t): return 'let ( =~= ) a b = Stdlib.compare a b = 0\n' + re.sub(r'\[@def[^\]]*\]', '', bare(t)).replace(': bool @ ghost = ghost_ (', ': bool = (')
def tests():
    """The statements of contract.ml as functions to bool."""
    s = bare((built / 'contract.ml').read_text()); out = []; asked = set()
    for m in re.finditer(r'^let(?: rec)? \((\w+) @ total\) ', s, re.M):
        if m[1] in SHAPE: continue
        i = m.end(); args = []
        while s[i] == '(':
            j = closing(s, i); name, kind = s[i + 1:j - 1].split(' : ', 1); r = re.match(r'\{\w+ : (.*?) \|', kind, re.S); args.append(f'({name} : {r[1] if r else kind})'); i = j + len(s[j:]) - len(s[j:].lstrip())
        i = s.index('{', i); j = closing(s, i); assert s[i:].startswith('{u : unit |'), m[1]; out.append(f'let {m[1]} {" ".join(args)} : bool = {s[i + 11:j - 1]}\n'); asked.add(m[1])
    lost = [n for n in asked if f'asks "{n}"' not in DRIVER]
    if lost or len(asked) < 18: sys.exit(f'statements of contract.ml that are not asked: {lost}')
    told = '\n'.join(l for l in as_programs(TEXT['asked_laws']).split('\n') if re.match(r'let rec (all|rows|columns)_told ', l))
    return ('open Bigint\nlet ( =~= ) a b = Stdlib.( = ) (Stdlib.compare a b) 0\nmodule Value_laws = struct let as_words l = List.map (fun v -> Word_spec.Word (Some v)) l end\n'
            f'module Asked_laws = struct open Word_spec open Cell_spec open Engine_spec\n{told}\nend\n' + ''.join(out) + DRIVER)
def lines_of(dir):
    """The questions whose answers are written out, short ones first."""
    q = sorted({' '.join(l.split()) for l in QUESTIONS}, key=lambda l: (len(l), l)); (dir / 'lines').write_text('\n'.join(q)); return q
def false_statement(dir, texts):
    """The first statement of contract.ml that is false for a question of examples.py, with the definition that is compiled in [dir]."""
    d = dir / 'held'; d.mkdir(); q = lines_of(d); front = ALL[:ALL.index('text_laws')]
    for x in WORDS: (d / f'{x}.ml').write_text(as_programs(texts.get(x, TEXT[x])))
    (d / 'held.ml').write_text(tests())
    for x in [*WORDS, 'held']:
        r = call([voxc, '-O3', '-w', '-a', '-smt-assume-verified', '-I', '..', '-c', f'{x}.ml'], cwd=d)
        if r.returncode: return False, f'{x}.ml as a program: {r.stderr[:700]}'
    r = call([voxc, '-O3', '-w', '-a', '-I', '..', *[f'../{x}.cmx' for x in front + ['plain']], *[f'{x}.cmx' for x in WORDS], 'held.cmx', '-o', 'held'], cwd=d)
    if r.returncode: return False, f'link: {r.stderr[:700]}'
    r = call([d / 'held', 'lines'], cwd=d); m = re.match(r'FALSE (\w+) line (\d+)', r.stdout)
    return bool(m), f'{m[1]} of contract.ml is false for {q[int(m[2]) - 1][:90] if int(m[2]) else "its one value"}' if m else f'NO STATEMENT OF contract.ml IS FALSE: {r.stdout.strip()[:100]} {r.stderr[:200]}'
def alike(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); trust = name in TRUST; r = compiled(dir, [x for x in again if x not in READERS], *(['-smt-assume-verified'] if trust else []))
    try:
        if r: return None if gave_up(r) else False, f'Vox rejects it, {r[0]} line {r[1]}: {r[2][:160]}'
        r = compiled(dir, [x for x in WORDS if x in again])
        if r: return False, f'words for a reader: {r}'
        if not trust:
            # Only the words of the second statement and of the laws for a reader are asked: the equation of a changed word of the definition fails in any case, and the files of laws are compiled further down.
            (dir / 'words.ml').write_text(''.join(l for l in (built / 'words.ml').read_text().splitlines(True) if not re.match(r'let \(.*?: unit \| (\w+_spec|(Asked|Close|Value)_laws)\.(?<!Text_spec\.)', l))); r = compiled(dir, ['words'])
            if gave_up(r) or not r: return None if r else False, f'words.ml: {r}'
        found, what = written(dir); false, which = false_statement(dir, altered(name, changes)); shutil.copy2(built / 'contract.ml', dir); more = compiled(dir, [x for x in READERS if x in again and x not in WORDS] + ['contract'])
        if gave_up(more): return None, f'{more[0]}: {more[2][:80]}'
        reader = bool(more) and 'counterexample' in more[2]
        return found and false and (trust or any(p in r[2] for p in PROOF)) and reader, f'{which}; ' + ('the files between on trust; ' if trust else f'the laws hold, words.ml line {r[1]}: {r[2][:40]}; ') + (f'{more[0]} line {more[1]} too: {more[2][:60]}; ' if more else 'NO LAW FOR A READER; ') + what
    finally: shutil.rmtree(dir)
def modelled(kind, name, change):
    dir = folder(kind, name); shutil.copy2(here / 'examples.py', dir); text = (here / 'model.py').read_text()
    (dir / 'model.py').write_text(text.replace(*change)); r = call([sys.executable, '-I', '-B', dir / 'examples.py', built / 'pattern_engine'], env=os.environ | {'TMPDIR': str(dir)}); shutil.rmtree(dir)
    return r.returncode == 1 and r.stdout.startswith('WRONG'), (r.stdout or r.stderr).strip().split('\n')[0][:120]
def read_texts(name, x):
    """The changed texts, the call of the two programs, the files that count as those of another folder, and whether the kept text is made anew."""
    texts = {}; call = CALLS; shared = {pathlib.Path(f).name for f in FILES if f.startswith('zones/')}
    for file, a, b, *every in x[2]:
        if file == 'SHARED': shared.add(a); continue
        t = call if file == 'CALLS' else texts.get('words', GIVEN['words']) if file == 'LINE' else texts.get(file) or GIVEN.get(file) or TEXT[file]
        if file == 'LINE': file = 'words'; a = re.search(rf'^let \({a} @ total\).*\n', t, re.M)[0]
        if a is None: t += b
        elif t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        else: t = t.replace(a, b)
        if file == 'CALLS': call = t
        else: texts[file] = t
    return texts, call, shared, 'KEEP' in x
def read(kind, name, x):
    """All proofs of the changed files and of those that name one hold, and the first of the two programs that ends with an error is the one that is named, with these words."""
    tool, want, *_ = x; texts, call, shared, keep = read_texts(name, x); dir = folder(kind, name); again = set(texts); ours = [pathlib.Path(f).name for f in FILES if not f.startswith('vox/')]
    for f in built.iterdir():
        if f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o'): shutil.copy2(f, dir)
    for f, t in texts.items(): (dir / f'{f}.ml').write_text(t)
    for f in [*ours, *GIVEN]:
        if any(re.search(rf'\b{g.capitalize()}\b', (dir / f'{f}.ml').read_text()) for g in again): again.add(f)
    r = compiled(dir, [f for f in [*ours, *GIVEN] if f in again])
    if r: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    lists = f"native='{native}'; python='{sys.executable}'; own=({' '.join(f + '.ml' for f in ours if f not in shared)}); shared=({' '.join(f + '.ml' for f in ours if f in shared)}); written='{' '.join(f + '.ml' for f in GIVEN)}'"
    if keep: subprocess.run(['/bin/bash', '-c', f'{lists}\n{call}'], cwd=dir, capture_output=True, text=True); call = call.replace(f'$native/{here.name}/said.txt', 'kept.txt'); shutil.copy2(dir / 'said.txt', dir / 'kept.txt')
    r = subprocess.run(['/bin/bash', '-c', f'set -e; {lists}\n{call}'], cwd=dir, capture_output=True, text=True); shutil.rmtree(dir); lines = r.stdout.splitlines()
    ended = 'marks.py' if not any(l.endswith('each with its equation') for l in lines) else 'said.py'; said = next((l for l in lines if want in l), None)
    return r.returncode == 1 and not r.stderr and ended == tool and said is not None, f'{ended}: {said[:130]}' if said else f'NOT REFUSED WITH THE WORDS {lines[-3:]} {r.stderr[-300:]}'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('native/pattern_engine', 'native/watershed_texts', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
    [shutil.copy2(native / x, dir / 'native') for x in ('trusted.py', 'said.py')]
    if file == 'fake':
        p = dir / 'fake'; p.mkdir(); real = pathlib.Path(os.environ['VOX']); where = call([real, '-where']).stdout.strip()
        if text == 'params':  # a compiler whose library has the file; all else is that of the known one
            lib = p / 'lib'; lib.mkdir(); [os.symlink(x, lib / x.name) for x in pathlib.Path(where).iterdir()]; (lib / 'ocaml_compiler_internal_params').write_text('')
            x = p / 'ocamlopt'; x.write_text(f'#!/bin/sh\nOCAMLLIB={lib} exec {real} "$@"\n'); env |= {'VOX': str(x), 'OTHER_VOX': '1'}
        else:
            env |= {'OTHER_VOX': ''}; x = p / {'VOX': 'ocamlopt', 'PYTHON': 'python3', 'z3': 'z3'}[text]; x.write_text('#!/bin/sh\nexit 0\n')
            if text == 'z3':  # build.sh sets its own PATH, so the copy of build.sh looks here first, as if the solver were changed at its place
                b = dir / D / 'build.sh'; t = b.read_text(); a = 'path=/opt/homebrew/bin:/usr/bin:/bin;'
                if t.count(a) != 1: sys.exit(f'{name}: the PATH is not once in build.sh')
                b.write_text(t.replace(a, f'path={p}:/opt/homebrew/bin:/usr/bin:/bin;')); want = 'not the known compiler'
            else: env[text] = str(x)
        x.chmod(0o755)
    else:
        p = dir / file; old = p.read_text() if p.exists() else ''
        p.write_text('' if text is None else old.replace(*text) if isinstance(text, tuple) else old + text)
    r = call([dir / D / 'build.sh'], env=os.environ | env); shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None)
    return r.returncode != 0 and said is not None, f'build.sh: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
if __name__ == '__main__':
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('HAND', HAND, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('READ', READ, read), ('MODEL', MODEL, modelled), ('BUILD', BUILD, build))
    work = [(f_, k, n, x) for k, d, f_ in kinds for n, x in d.items() if part in n or part == k]
    names = [re.sub(r'\W+', '_', f'{k} {n}').lower() for k, d, _ in kinds for n in d]
    if len(set(names)) < len(names): sys.exit(f'two mistakes with one folder: {[x for x in names if names.count(x) > 1]}')
    lost = []
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        try:
            if f_ in (proof, alike): altered(n, x)
            elif f_ is read: read_texts(n, x)
            elif f_ is modelled: (here / 'model.py').read_text().count(x[0]) == 1 or sys.exit(f'{n}: not once in model.py')
            elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
        except SystemExit as e: lost.append(str(e))
    if lost: sys.exit('\n'.join(lost))
    if sys.argv[2:] == ['texts']: print(len(work), 'texts are there'); sys.exit()
    for x in SOURCE:
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != TEXT[x]: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    for more in ([], ['written']):  # a test that fails without a mistake would find each
        if call([sys.executable, '-I', '-B', here / 'examples.py', built / 'pattern_engine', *more]).returncode: sys.exit('examples.py fails without a mistake')
    if any(k == 'ALIKE' for _, k, _, _ in work):  # and a test of the contract that is false without a mistake would refuse each
        d = folder('ALIKE', 'none')
        for x in ALL: [shutil.copy2(p, d) for end in ('cmi', 'cmx', 'o') if (p := built / f'{x}.{end}').exists()]
        false, why = false_statement(d, {}); shutil.rmtree(d)
        if false or 'all hold for' not in why: sys.exit(f'without a mistake: {why}')
        print(why.replace('NO STATEMENT OF contract.ml IS FALSE', 'without a mistake no statement of contract.ml is false'), flush=True)
    count = {}; wrong = none = 0
    with ThreadPoolExecutor(int(os.environ.get('POOL', '2'))) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"GAVE UP" if good is None else "ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; none += good is None; count[k] = count.get(k, 0) + bool(good)
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be, {none} of them since the solver gave up'); sys.exit(wrong > 0)

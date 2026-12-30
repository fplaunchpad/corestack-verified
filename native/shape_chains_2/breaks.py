"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement alike, or in what both share: the format and handed.ml. The laws of one answer hold, but step_laws.ml, which
compares with the finished native/villages, or sum_laws.ml, which says that no work is lost, may refuse it. words.ml and older.ml of build.sh, which have the text of the
second statement, have to fail in a proof, and an example that was worked out by hand has to find it.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once,
or the run stops before it begins, and so do two names that make one folder. That a proof fails does not show that the law is false. Where the solver ended without
an answer, no law has refused the change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/shape_chains_2'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
ORDER = (here / 'order.txt').read_text().split(); GROUPS = sorted({l.split(':')[0] for l in ORDER if ':' in l})
def named(l):
    """The name under which a line of order.txt is compiled."""
    m = l.split('/')[-1]; return f'i{l.split(":")[0][1:]}__{m[0].upper()}{m[1:]}' if ':' in l else m
ALL = [named(l) for l in ORDER]; GROUP = {named(l): l.split(':')[0] for l in ORDER if ':' in l}; PLACE = {named(l): l.split(':')[-1] for l in ORDER}
SOURCE = {x: native / f'{f}.ml' if '/' in f else here / f'{f}.ml' for x, f in PLACE.items() if not f.startswith('vox/')} | {'run': here / 'run.ml'}
TEXT = {k: f.read_text() for k, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
def every(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
d, w, f, r, p, pr, l, c, i, h, vl, ql, ws, pt = map(of, ('works_spec', 'works_plain', 'asked_form', 'reading', 'villages_plain', 'rule_plain', 'works_laws', 'works_code', 'index', 'handed', 'villages_laws', 'question_spec', 'in_texts__Words_spec', 'in_texts__Plain_texts'))
CASE = 'if kind = 0Z && unknown = 2Z then 2Z else if placed then 4Z else 3Z'; YEAR = 'match year with None -> 0Z | Some y -> if y < from || upto < y then 1Z else '; ENDS = 'Some (with_fate 0Z l); Some (with_fate 1Z l)'
IS = """  if f = 0Z then not (is_dated w) else if f = 1Z then is_dated w && not (in_time q w) else if f = 2Z then in_time q w && is_dropped q w
  else in_time q w && not (is_dropped q w) && (if f = 3Z then is_nowhere l w else not (is_nowhere l w))"""
BOTH = {
 'the first year is left out': d('if y < from', 'if y <= from'), 'the last year is left out': d('upto < y then 1Z', 'upto <= y then 1Z'), 'the kind before the year': d(YEAR + CASE, 'if kind = 0Z && unknown = 2Z then 2Z else ' + YEAR + 'if placed then 4Z else 3Z'), 'the place before the kind': d(CASE, 'if not placed then 3Z else if kind = 0Z && unknown = 2Z then 2Z else 4Z'),
 'unknown 1 leaves out': d('unknown = 2Z then 2Z', 'unknown <> 0Z then 2Z'), 'no kind stands in 0': d('unknown = 1Z then 7Z', 'unknown = 1Z then 0Z'), 'one region at all times': d('if shared = 0Z then', 'if shared <= 1Z then'), 'all regions at all times': d('if shared = 0Z then', 'if shared < 0Z then'),
 'once for all regions': d('then times n s.homes else 0Z) + count', 'then 1Z else 0Z) + count'), 'works that are not counted are counted': d('if s.fate_ = 4Z && is_year', 'if s.fate_ >= 3Z && is_year'), 'the year is not looked at': d('is_year s.year year && ', ''), 'the kind is not looked at': d(' && s.column_ = k', ''), 'the works with a position': d('None -> 1Z | Some _ -> 0Z) + unplaced', 'None -> 0Z | Some _ -> 1Z) + unplaced'),
 'six kinds': d('if 7Z < k then rest', 'if 6Z < k then rest'), 'the total without the kind 0': d('kinds_sum n year 0Z l', 'kinds_sum n year 1Z l'), 'few when it is enough': d('total < enough', 'total <= enough'), 'the number behind the counts': d('Some (of_int n) :: years_out n q.from q.upto l (Some total ::', 'years_out n q.from q.upto l (Some (of_int n) :: Some total ::'), 'the regions of the works only': d('Some (many r) ::', 'Some (many l) ::'),
 'undated and other years change places': d(ENDS, 'Some (with_fate 1Z l); Some (with_fate 0Z l)'), 'a window of 101 years': d('<= 99Z', '<= 100Z'), 'texts of 1,001 signs': d('many l <= 1_000Z', 'many l <= 1_001Z'), 'the kind may be long': d(' && is_short w.sort', ''), 'the positions are not looked at': d(' && works_in q.works', ''), '1,000,001 works': d('q.works <= 1_000_000Z', 'q.works <= 1_000_001Z'),
}
SAME = {'the sum the other way round': d('then times n s.homes else 0Z) + count n year k r', 'then times n s.homes else 0Z) + (count n year k r + 0Z)'), 'not placed first': d('if placed then 4Z else 3Z', 'if not placed then 3Z else 4Z'), 'the total is not below': d('if total < enough then 1Z else 0Z', 'if enough <= total then 0Z else 1Z')}
LOOSE = {'any count': w('if n = works_of q l v year c q.works then', 'if true then'), 'any total': w('is_value total sum && ', ''), 'any flag': w('is_value few (if q.enough <= sum then 0Z else 1Z) && ', ''), 'any number of undated ones': w('is_value u (how_many q l 0Z q.works) && ', ''), 'any number of counted ones': w('is_value c (how_many q l 4Z q.works) && ', ''),
 'any number without a position': w('is_value c (how_many q l 4Z q.works) && is_value p (without_place q.works)', 'is_value c (how_many q l 4Z q.works)'), 'any region': w('is_value n (of_int v)\n      && ', ''), 'any number of regions': w('None -> k = 0Z && ends_told', 'None -> ends_told'), 'more behind the numbers': w('| u :: o :: d :: n :: c :: p :: [] ->', '| u :: o :: d :: n :: c :: p :: _ ->'),
 'any refusal': pr('if 0Z < why then alone a why', 'if 0Z < why then alone a 11Z || alone a 12Z || alone a 13Z')}
def both(name, *files): return sum((every(x, name) for x in files), [])
ALIKE = {
 'the kind before the year': d(YEAR + CASE, 'if kind = 0Z && unknown = 2Z then 2Z else ' + YEAR + 'if placed then 4Z else 3Z') + w(IS, 'if f = 2Z then is_dropped q w else not (is_dropped q w) && (if f = 0Z then not (is_dated w) else if f = 1Z then is_dated w && not (in_time q w) else in_time q w && (if f = 3Z then is_nowhere l w else not (is_nowhere l w)))'),
 'the place before the kind': d(CASE, 'if not placed then 3Z else if kind = 0Z && unknown = 2Z then 2Z else 4Z') + w('f = 2Z then in_time q w && is_dropped q w\n  else in_time q w && not (is_dropped q w) && (if f = 3Z then is_nowhere l w else not (is_nowhere l w))', 'f = 3Z then in_time q w && is_nowhere l w else in_time q w && not (is_nowhere l w) && (if f = 2Z then is_dropped q w else not (is_dropped q w))'),
 'the place before the year': d(YEAR + CASE, 'if not placed then 3Z else ' + YEAR + CASE.replace('if placed then 4Z else 3Z', '4Z')) + w(IS, 'if f = 3Z then is_nowhere l w else not (is_nowhere l w) && (if f = 0Z then not (is_dated w) else if f = 1Z then is_dated w && not (in_time q w) else in_time q w && (if f = 2Z then is_dropped q w else not (is_dropped q w)))'),
 'the last year is left out': d('upto < y then 1Z', 'upto <= y then 1Z') + w('year_said w <= q.upto', 'year_said w < q.upto') + w('if is_dated w && year_said w = year', 'if is_dated w && year_said w < q.upto && year_said w = year') + every('works_laws', ('(if is_dated w && Bigint.equal (year_said w) year', '(if is_dated w && Bigint.( < ) (year_said w) q.upto && Bigint.equal (year_said w) year')),
 'shared 0 and 1 change places': d('if shared = 0Z then', 'if shared = 1Z then') + w('(shared = 1Z ||', '(shared = 0Z ||') + c('q.shared 0Z', 'q.shared 1Z'),
 'unknown 1 stands in 0': d('unknown = 1Z then 7Z', 'unknown = 1Z then 0Z') + w('unknown = 1Z && c = 7Z', 'unknown = 1Z && c = 0Z'), 'unknown 0 and 2 change places': d('unknown = 2Z then 2Z', 'unknown = 0Z then 2Z') + w('q.unknown = 2Z', 'q.unknown = 0Z') + w('unknown = 0Z && c = 0Z', 'unknown = 2Z && c = 0Z'),
 'few when it is enough': d('total < enough', 'total <= enough') + w('if q.enough <= sum then', 'if q.enough < sum then') + every('works_laws', ('Bigint.( <= ) q.enough', 'Bigint.( < ) q.enough')), 'the works with a position': d('None -> 1Z | Some _ -> 0Z) + unplaced', 'None -> 0Z | Some _ -> 1Z) + unplaced') + w('None -> 1Z | Some _ -> 0Z)', 'None -> 0Z | Some _ -> 1Z)'),
 'undated and other years change places': d(ENDS, 'Some (with_fate 1Z l); Some (with_fate 0Z l)') + c(ENDS, 'Some (with_fate 1Z l); Some (with_fate 0Z l)') + w('is_value u (how_many q l 0Z', 'is_value u (how_many q l 1Z') + w('is_value o (how_many q l 1Z', 'is_value o (how_many q l 0Z') + every('works_laws', ('Some (with_fate 0Z s); Some (with_fate 1Z s)', 'Some (with_fate 1Z s); Some (with_fate 0Z s)'), ('is_value_def u (how_many q l 0Z', 'is_value_def u (how_many q l 1Z'), ('is_value_def o (how_many q l 1Z', 'is_value_def o (how_many q l 0Z')),
 'a window of 101 years': d('<= 99Z', '<= 100Z') + w('100Z < q.upto', '101Z < q.upto'), 'the year 2201': d('q.upto 2_200Z', 'q.upto 2_201Z') + w('q.upto 2_200Z', 'q.upto 2_201Z') + every('works_laws', ('q.upto 2_200Z', 'q.upto 2_201Z')) + d('q.from 2_200Z', 'q.from 2_201Z') + every('works_laws', ('q.from 2_200Z', 'q.from 2_201Z')),
 'texts of 1,001 signs': d('many l <= 1_000Z', 'many l <= 1_001Z') + w('1_000Z < signs_in', '1_001Z < signs_in'), 'a least of one more': d('q.enough 1_000_000Z', 'q.enough 1_000_001Z') + w('q.enough 1_000_000Z', 'q.enough 1_000_001Z') + every('works_laws', ('q.enough 1_000_000Z', 'q.enough 1_000_001Z')),
 'the kind may be long': d(' && is_short w.sort', '') + w(' || is_long w.sort', ''), 'Range before Size': pr('else if size then 12Z else if range then 13Z', 'else if range then 13Z else if size then 12Z') + d('  else if not (many q.areas', '  else if not (Villages_spec.sheds_in q.areas && works_in q.works) then 13Z\n  else if not (many q.areas') + every('works_laws', ('else if too_much q then 12Z else if out_of_range q then 13Z', 'else if out_of_range q then 13Z else if too_much q then 12Z')),
 'Size before Argument': pr('if argument then 11Z else if size then 12Z', 'if size then 12Z else if argument then 11Z') + d('  if not (in_ 1_900Z', '  if not (many q.areas <= 10_000_000Z && many q.works <= 1_000_000Z && Villages_spec.sheds_size q.areas <= 100_000_000Z && all_short q.works) then 12Z\n  else if not (in_ 1_900Z') + every('works_laws', ('(if bad_words q then 11Z else if too_much q then 12Z', '(if too_much q then 12Z else if bad_words q then 11Z')),
 'section 4 is written as 5': f('Word (Some 4Z)', 'Word (Some 5Z)') + r('if s = 4Z', 'if s = 5Z'), 'the years change places in the line': f('Word (Some s.from) :: Word (Some s.upto)', 'Word (Some s.upto) :: Word (Some s.from)') + r('Word (Some from) :: Word (Some upto)', 'Word (Some upto) :: Word (Some from)'),
 'unknown and shared change places in the line': f('Word (Some s.unknown) :: Word (Some s.shared)', 'Word (Some s.shared) :: Word (Some s.unknown)') + r('Word (Some unknown) :: Word (Some shared)', 'Word (Some shared) :: Word (Some unknown)'),
 'x and y change places on the way to native/places': h('{ Form_spec.x = small c.Area_spec.x; y = small c.Area_spec.y }', '{ Form_spec.x = small c.Area_spec.y; y = small c.Area_spec.x }') + every('villages_laws', ('d.Form_spec.x === c.Area_spec.x && Bigint.of_int d.Form_spec.y === c.Area_spec.y', 'd.Form_spec.x === c.Area_spec.y && Bigint.of_int d.Form_spec.y === c.Area_spec.x')),
 'a region without its holes': h('let[@def] rec part_of (p : part) : Form_spec.corner list list = match p with [] -> [] | r :: s -> ring_of r :: part_of s', 'let[@def] rec part_of (p : part) : Form_spec.corner list list = match p with [] -> [] | r :: _ -> [ ring_of r ]'),
 'a line under a text is a letter': ws('c = 45Z || c = 95Z ||', 'c = 45Z ||') + pt('c = 45Z || c = 95Z ||', 'c = 45Z ||'), 'two digits are 1900 to 1999': ws('2000Z + y', '1900Z + y') + pt('2_000Z else', '1_900Z else') + every('in_texts__Stamp_laws', *[(x, x.replace('2', '1').replace('_000', '_900').replace('1000', '1900')) for x in ('2000Z', '2_000Z') if x in TEXT['in_texts__Stamp_laws']]),
}
run = of('run')
RUN = {'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is not made shorter': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'),
 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->'), 'a full disk is not seen': run('close_out ch;', 'close_out_noerr ch;'), 'the last line is left out': run('Buffer.add_char b (Char.chr v)) t; go later in', 'Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 100_000 then go later in')}
D = 'native/shape_chains_2/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'model.py', 'marks.py', 'breaks.py', 'glue.py'); TRUST = '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n'
BUILD = {**{f'{x} is empty': (D + x, None, f'{x} is another one') for x in TESTS}, 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'one example is removed': (D + 'examples.py', ("case('nothing', ask([], []), *ans([], (0, 0, 0, 0, 0)))", 'pass'), 'examples.py is another one'), 'run.ml is another one': (D + 'run.ml', ('exit 1)', 'exit 0)'), 'a file has changed'),
 'a step on trust': (D + 'works_laws.ml', TRUST, 'works_laws'), 'a step on trust in a file with a prefix': ('native/village_texts/stamp_laws.ml', TRUST, 'stamp_laws'), 'a law that is not total': (D + 'sum_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'sum_laws'), 'a false law': (D + 'works_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1 = 2} = ()\n', 'could not be proved'),
 'the laws of one answer say less': (D + 'rule_laws.ml', '\nlet question_right = ()\n', 'rror'), 'a law of the format says less': (D + 'reading.ml', '\nlet question_back = ()\n', 'rror'), 'a law on the finished step says less': (D + 'step_laws.ml', '\nlet same_fate = ()\n', 'rror'), 'the second statement is empty': (D + 'rule_plain.ml', ('| Question q -> right_for q a', '| Question q -> right_for q a || true'), 'could not be proved'),
 'a word is hidden': (D + 'sum_laws.ml', '\nlet (low @ total) (u : unit) : unit = ()\n', 'hides that of'), 'a word without an equation': (D + 'works_plain.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (D + 'works_laws.ml', '\ntype odd = {n : Bigint.t | n = 1Z}\n', 'a type with a condition'), 'a constant that runs': (D + 'sum_laws.ml', '\nlet first = 1Z + 1Z\n', 'does something at the start'),
 'a module in a file': (D + 'works_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'another file is opened by a let': (D + 'works_laws.ml', '\nlet (f @ total) (u : unit) : unit = let open Plain in ()\n', 'opens something else'), 'a file of places is changed': ('native/places/site_spec.ml', '\n', 'a file has changed'), 'a file of village_texts is changed': ('native/village_texts/words_spec.ml', '\n', 'a file has changed'),
 'a file of shape_chains is changed': ('native/shape_chains/handed.ml', '\n', 'a file has changed'), 'a file of villages is changed': ('native/villages/figures.ml', '\n', 'a file has changed'), 'order.txt is shorter': (D + 'order.txt', ('sum_laws\n', ''), 'order.txt has other files'), 'a prefix is left out': (D + 'order.txt', ('In_places:places/site_spec\n', 'places/site_spec\n'), 'order.txt has other files'),
 'a file more': (D + 'list.ml', '', 'does not know: list.ml'), 'a file for a group': (D + 'in_places.ml', '', 'does not know: in_places.ml'), 'another second program': (D + 'against_reference.py', None, 'against_reference.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'not the known compiler'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

def altered(name, changes):
    """The changed texts."""
    texts = {}
    for file, a, c, *every in changes:
        t = texts.get(file, TEXT[file])
        if t.count(a) != 1 and not (every and a in t): sys.exit(f'{name}: {t.count(a)} times in {file}: {a[:80]}')
        texts[file] = t.replace(a, c)
    return texts
def folder(kind, name): f = built / 'breaks' / re.sub(r'\W+', '_', f'{kind} {name}'); shutil.rmtree(f, ignore_errors=True); f.mkdir(parents=True); return f
def copied(dir, texts):
    """The compiled files in front of the first changed one, and the texts of the others, which are compiled again."""
    first = min((ALL.index(x) for x in texts if x in ALL), default=len(ALL)); again = ALL[first:]
    for x in [*ALL, *(f'i{g[1:]}' for g in GROUPS)]:
        for end in ('ml', 'mli', 'cmi', 'cmx', 'o'):
            f = built / f'{x}.{end}'
            if f.exists() and (x not in again or end in ('ml', 'mli')): shutil.copy2(f, dir)
    for x, t in texts.items(): (dir / f'{x}.ml').write_text(t)
    return again
def compiled(dir, files):
    for x in files:
        more = ['-w', '-49', '-no-alias-deps', '-open', GROUP[x], '-o', f'{x}.cmx'] if x in GROUP else []
        r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); again = copied(dir, altered(name, changes)); r = compiled(dir, again); shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    if gave_up(why): return False, f'GAVE UP, {x} line {line}: {why[:80]}'
    return any(k in why for k in PROOF) and (x.endswith('_laws') or x in ('works_code', 'index')), f'Vox, {x} line {line}: {why[:80]}'
def link(dir):
    return subprocess.run([voxc, '-O3', '-w', '-a', *[f'i{g[1:]}.cmx' for g in GROUPS], *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'shape_chains_2'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more): return subprocess.run([sys.executable, '-I', '-B', here / f'{name}.py', dir, *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again)
    refused = []
    while r and r[0] in ('step_laws', 'sum_laws') and not gave_up(r[2]): refused.append(r[0]); r = compiled(dir, again[again.index(r[0]) + 1:])
    if r: shutil.rmtree(dir); return False, f'GAVE UP: {r}' if gave_up(r[2]) else f'Vox rejects it: {r}'
    said = []
    for x in ('words', 'older'):
        shutil.copy2(built / f'{x}.ml', dir); s = compiled(dir, [x])
        if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
        if s and any(k in s[2] for k in PROOF): said.append(f'{x}.ml line {s[1]} fails')
    shutil.copy2(built / 'run.ml', dir); l = link(dir); t = test(dir, 'examples', '0') if not l.returncode else l; shutil.rmtree(dir)
    found = (t.stdout or t.stderr).strip().split(chr(10))[0]
    return bool(said) and t.returncode == 1 and 'Traceback' not in t.stderr, f'{" and ".join(x + ".ml fails" for x in refused) or "the laws hold"}, {"; ".join(said) or "NO WORD FAILS"}, by hand: {found[:90]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for x in ['native/shape_chains_2', LIBRARY, 'native/areas', *sorted({'native/' + f.split('/')[0] for f in PLACE.values() if '/' in f and not f.startswith('vox/')})]: shutil.copytree(native.parent / x, dir / x, ignore=shutil.ignore_patterns('__pycache__', 'build', '.tools'))
    shutil.copy2(native / 'trusted.py', dir / 'native')
    if file == 'fake':
        p = dir / 'fake'; p.mkdir(); real = pathlib.Path(os.environ['VOX']); where = subprocess.run([real, '-where'], capture_output=True, text=True).stdout.strip()
        if text == 'params':  # a compiler whose library has the file; all else is that of the known one
            lib = p / 'lib'; lib.mkdir(); [os.symlink(x, lib / x.name) for x in pathlib.Path(where).iterdir()]; (lib / 'ocaml_compiler_internal_params').write_text('')
            x = p / 'ocamlopt'; x.write_text(f'#!/bin/sh\nOCAMLLIB={lib} exec {real} "$@"\n'); env |= {'VOX': str(x), 'OTHER_VOX': '1'}
        else:
            x = p / {'VOX': 'ocamlopt', 'PYTHON': 'python3', 'z3': 'z3'}[text]; x.write_text('#!/bin/sh\nexit 0\n')
            if text == 'z3':  # build.sh sets its own PATH, so the copy of build.sh looks here first, as if the solver were changed at its place
                y = dir / D / 'build.sh'; t = y.read_text(); a = 'path=/opt/homebrew/bin:/usr/bin:/bin;'
                if t.count(a) != 1: sys.exit(f'{name}: the PATH is not once in build.sh')
                y.write_text(t.replace(a, f'path={p}:/opt/homebrew/bin:/usr/bin:/bin;'))
            else: env[text] = str(x)
        x.chmod(0o755)
    else:
        p = dir / file; old = p.read_text() if p.exists() else ''
        if isinstance(text, tuple) and old.count(text[0]) != 1: sys.exit(f'{name}: {old.count(text[0])} times in {file}: {text[0][:80]}')
        p.write_text('' if text is None else old.replace(*text) if isinstance(text, tuple) else old + text)
    r = subprocess.run([dir / D / 'build.sh'], capture_output=True, text=True, env=os.environ | env); shutil.rmtree(dir); said = next((l for l in (r.stdout + r.stderr).split('\n') if want in l), None)
    if gave_up(r.stdout + r.stderr): return False, 'GAVE UP: ' + (r.stdout + r.stderr)[-250:]
    return r.returncode != 0 and said is not None, f'build.sh: {said.replace(str(dir), "")[:110]}' if said and r.returncode else 'NOT REFUSED ' + (r.stdout + r.stderr)[-250:]
if __name__ == '__main__':
    for x, t in TEXT.items():
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != t: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('RUN', RUN, tested), ('BUILD', BUILD, build))
    names = [re.sub(r'\W+', '_', f'{k} {n}') for k, l, _ in kinds for n in l]; twice = {n for n in names if names.count(n) > 1}
    if twice: sys.exit(f'two mistakes with one folder: {twice}')
    work = [(f_, k, n, x) for k, l, f_ in kinds for n, x in l.items() if part == k or part not in [k for k, *_ in kinds] and part in n]
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ in (proof, alike, tested): altered(n, x)
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)

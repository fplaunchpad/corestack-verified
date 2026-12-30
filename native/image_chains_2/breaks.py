"""Plants one mistake at a time in a copy, and says which tool rejects it: breaks.py [PART OF A NAME OR KIND]
BOTH: in the definition, which is also the code. A proof in a file behind it has to fail.
SAME: another way to write the same. All proofs hold.
LOOSE: in the second statement, which then says less. A proof in the laws has to fail, mostly that only one answer is right.
ALIKE: in the definition and in the second statement, or in the format, which both share. All laws of one answer hold, or a law of the files HEART fails.
words.ml of build.sh, which has the text of the second statement, has to fail in a proof, and examples.py has to find it. A change that is made in
words.ml and model.py too passes words.ml, and examples.py alone has to find it.
RUN: in run.ml, which is not proved. runner_test.py has to find it.
BUILD: a step on trust, a law that says less, an emptied test, a file more, another compiler or solver, in a copy of the folders. build.sh has to end with
an error that names it.
Needs build.sh first, whose files are used again where a change cannot reach them. Two run at once. Each text to change has to be in its file exactly once,
or the run stops before it begins. That a proof fails does not show that the law is false. Where the solver ended without an answer, no law has refused the
change: the line says GAVE UP, and this is not as it should be."""
import os, pathlib, re, shutil, subprocess, sys, threading
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; native = here.parent; built = native / 'build/image_chains_2/month'; voxc = native / 'areas/voxc'; LIBRARY = '.tools/vox/verification/library'
os.environ.setdefault('VOX', str(native.parent / '.tools/vox/_install/bin/ocamlopt')); os.environ['PYTHONDONTWRITEBYTECODE'] = '1'
for name in ('VOX_VERIFY_CACHE', 'OCAMLPARAM'): os.environ.pop(name, None)
FILES = (here / 'month/order.txt').read_text().split(); ALL = [pathlib.Path(f).name for f in FILES]; OWN = [f for f in FILES if '/' not in f]; CHECKED = [f for f in FILES if not f.startswith(('vox/', 'zones/'))]
SOURCE = {pathlib.Path(f).name: (native / f'{f}.ml' if '/' in f else here / 'month' / f'{f}.ml') for f in CHECKED} | {'run': here / 'month/run.ml', 'model': here / 'model.py'}; WRITTEN = ('contract', 'words', 'letters', 'premises')  # these four are in build.sh
SOURCE |= {m: built / f'{m}.ml' for m in WRITTEN}; TEXT = {m: f.read_text() for m, f in SOURCE.items()}
def of(file): return lambda a, b: [(file, a, b)]
HEART = ('chain_laws',)
s, m, c, q, ps, pm, ru, run = map(of, ('scene_spec', 'means_spec', 'chain_spec', 'question_spec', 'plain_scene', 'plain_month', 'rule_plain', 'run'))
# A law that has a number or a choice of the definition in its text is changed along with it: every place where the text stands.
def law(file, *pairs): return [(file, a, b, 'every') for a, b in pairs]
BOTH = {
 # A corner and a scene.
 'all numbers of a corner have one mean': s('with_cell y.l4 1Z h.h4', 'with_cell y.l4 h.h4.count h.h4'), 'the first number of a corner alone': s('0Z (c.side * c.side) (starts', '0Z 1Z (starts'), 'the last number of a corner is left out': s('0Z (c.side * c.side) (starts', '0Z (c.side * c.side - 1Z) (starts'), 'the same number each time': s('over_layers time l (j + 1Z)', 'over_layers time l j'),
 'every second number': s('over_layers time l (j + 1Z)', 'over_layers time l (j + 2Z)'), 'the sum of a corner in place of its mean': s('count = y.sum.low * y.weight }', 'count = y.sum.low }'), 'a corner without a number is 0': s('then { total = 0Z; count = 0Z } else', 'then { total = 0Z; count = 1Z } else'), 'two corners change places': s('l2 = with_cell y.l2 1Z h.h2; l3 = with_cell y.l3 1Z h.h3', 'l2 = with_cell y.l2 1Z h.h3; l3 = with_cell y.l3 1Z h.h2'),
 'a missing corner is always left out': s('quantities_at c.leave', 'quantities_at true'), 'a missing corner is never left out': s('quantities_at c.leave', 'quantities_at false'), 'right and upward change places': s('(square ()) c.to_right c.upward', '(square ()) c.upward c.to_right'), 'the square is 1 wide': s('right = 1_000_000_000Z; below', 'right = 1Z; below'),
 'the weather of the first image': s('(corners c s.at)', '(corners c (match c.weathers with w :: _ -> w.given_at | [] -> s.at))'), 'the sum of the trees begins with 1': s('over_trees (nine v l) trees 0Z', 'over_trees (nine v l) trees 1Z'), 'T is that of B7': s('heat = s.n8', 'heat = s.n7'), 'a scene without weather has the value 0': s('c.weathers)) then None', 'c.weathers)) then Some 0Z'),
 # A month.
 'the scenes without a value count': m('(f.with_value * n * c.scale.b)', '(f.number * n * c.scale.b)'), 'a scene without a value has the value 0': m('None -> { f with number = f.number + 1Z }', 'None -> { f with number = f.number + 1Z; with_value = f.with_value + 1Z }'), 'the sum in place of the mean': m('(f.with_value * n * c.scale.b)', '(n * c.scale.b)'), 'the sum of the trees': m('(f.with_value * n * c.scale.b)', '(f.with_value * c.scale.b)'),
 'the numbers of the scale change places': m('(f.adds * c.scale.a) (f.with_value * n * c.scale.b)', '(f.adds * c.scale.b) (f.with_value * n * c.scale.a)'), 'the first scene is left out': m('| s :: r ->\n    let f = found_in w r in', '| [ _ ] -> { number = 0Z; with_value = 0Z; adds = 0Z }\n  | s :: r ->\n    let f = found_in w r in'), 'the last value alone': m('adds = f.adds + v', 'adds = v'),
 'the day of India': m('Window_spec.is_in 0Z', 'Window_spec.is_in 330Z'), 'the last day is left out': m('{ Window_spec.from; behind } l in', '{ Window_spec.from; behind = behind - 1Z } l in'), 'the reasons change places': m('then 1Z else if f.with_value = 0Z then 2Z', 'then 2Z else if f.with_value = 0Z then 1Z'), 'the two numbers change places': m('Some f.number :: Some f.with_value ::', 'Some f.with_value :: Some f.number ::'),
 'no figure is 0': m('c.scale.b)) else None) ::', 'c.scale.b)) else Some 0Z) ::'), 'the first window alone': m(':: figures c n l r\n', ':: []\n'),
 # Refusals.
 '101 scenes': m('many c.scenes <= 100Z', 'many c.scenes <= 101Z'), '1,001 weather images': m('many c.weathers <= 1_000Z', 'many c.weathers <= 1_001Z'), 'side 5': m('in_ 1Z c.side 4Z', 'in_ 1Z c.side 5Z'), 'side 0': m('in_ 1Z c.side 4Z', 'in_ 0Z c.side 4Z'), 'a time below 0': m('0Z <= v && v', '(-1Z) <= v && v'), 'the time of a scene is not looked at': m('scenes_timed c.scenes && ', ''),
 'two images of one time': m('last < w.given_at', 'last <= w.given_at'), 'the last layer is not looked at': m('| v :: r -> Range_spec.fours_in v && layers_in r', '| [ _ ] -> true | v :: r -> Range_spec.fours_in v && layers_in r'), 'the last image is not looked at': m('| w :: r -> layers_in w.layers', '| [ _ ] -> true | w :: r -> layers_in w.layers'), 'upward is not looked at': m(' && Range_spec.in_ 0Z c.upward 1_000_000_000Z', ''),
 'Scale before Tree': m("if not (Range_spec.forests_in (forest_of trees)) then 18Z\n  else if not (Range_spec.scale_in c.scale) then 19Z else 0Z", "if not (Range_spec.scale_in c.scale) then 19Z\n  else if not (Range_spec.forests_in (forest_of trees)) then 18Z else 0Z"), 'Weather before Time': m('if not (scenes_timed c.scenes && weathers_timed (-1Z) c.weathers) then 15Z else if not (weathers_in c.weathers) then 16Z', 'if not (weathers_in c.weathers) then 16Z else if not (scenes_timed c.scenes && weathers_timed (-1Z) c.weathers) then 15Z'),
 'a refusal and figures': q('then Cell_spec.refuse why else', 'then Some why :: Means_spec.figures c 1Z [] days else'), 'the trees only when there is a scene': q('if why <> 0Z then', 'if why <> 0Z && (why <> 18Z || Asked_spec.many c.scenes <> 0Z) then'), 'no question is question 11': q('Cell_spec.refuse 2Z', 'Cell_spec.refuse 11Z'),
 # The format.
 'the time stands behind the image': c('Word (Some w.given_at) :: put_layers w.layers (put_weathers r l)', 'put_layers w.layers (Word (Some w.given_at) :: put_weathers r l)'), 'words behind the trees are left': c('[] -> Some g.Sheet_spec.trees_ | _ :: _ -> None', '_ -> Some g.Sheet_spec.trees_'), 'side layers in place of side x side': c('take_weathers (c.side * c.side) n r', 'take_weathers c.side n r'),
}
SAME = {'the other product': m('(f.with_value * n * c.scale.b)', '(c.scale.b * n * f.with_value)'), 'the other sum': m('adds = f.adds + v', 'adds = v + f.adds'), 'the upper end first': m('0Z <= v && v <= 10_000_000_000_000Z', 'v <= 10_000_000_000_000Z && 0Z <= v'), 'the weights the other way round': s('count = y.sum.low * y.weight', 'count = y.weight * y.sum.low'),
 'one statement for a scene without weather': ps('not (no_weather s.at c.weathers) && not (some_missing c s.at 17Z)', 'not (some_missing c s.at 17Z) && not (no_weather s.at c.weathers)')}
LOOSE = {'any figure': pm('is_nearest (c.scale.a * sum_there c trees from behind c.scenes) (c.scale.b * (Plain_range.amount_of trees * m)) r', 'true'), 'no figure is always right': pm('None -> m = 0Z |', 'None -> true |'), 'a figure where no scene has a value': pm('Some r -> 1Z <= m && is_nearest', 'Some r -> is_nearest'), 'the reason is not said': pm(' && is why (if n = 0Z then 1Z else if m = 0Z then 2Z else 0Z)', ''),
 'the number of scenes is not said': pm('is number n && ', ''), 'the number of those with a value is not said': pm('is with_value m && ', ''), 'the first window alone': pm(' && each_right c trees more later', ''), 'more behind the last window': pm('[] -> true | _ :: _ -> false)\n', '[] -> true | _ :: _ -> true)\n'), 'nothing in place of a number': pm('None -> false | Some v -> v = w', 'None -> true | Some v -> v = w'),
 'a scene may have no value': ps('&& not (some_missing c s.at 17Z)', '&& not (some_missing c s.at 16Z)'), 'a leaf on the wrong side': ps('fits_split c s l (n - 1Z) i && ', ''), 'the last quantity is that before it': ps('four_corners c s.at (n - 9Z)', 'four_corners c s.at (if n = 25Z then 15Z else n - 9Z)'), 'a check is lost': pm("{ code = 16Z; holds_ = odd_numbers c.weathers };", "{ code = 16Z; holds_ = false };"),
 'any answer to a question': ru('Some c -> right_for c a', 'Some c -> true'), 'the first word is not said': ru('(match a with _ :: r -> Plain_month', '(match a with _ -> true | _ :: r -> Plain_month')}
TURNED = law('format_laws', ('Word (Some to_right) :: Word (Some upward)', 'Word (Some upward) :: Word (Some to_right)')) + law('seat_laws', ('c.to_right', 'c.x'), ('c.upward', 'c.to_right'), ('c.x', 'c.upward'))
ALIKE = {
 'to the right and upward change places': c('Word (Some c.to_right) :: Word (Some c.upward)', 'Word (Some c.upward) :: Word (Some c.to_right)') + c('Word (Some to_right) :: Word (Some upward)', 'Word (Some upward) :: Word (Some to_right)') + TURNED,
 'a and b change places': c('Word (Some c.scale.a) :: Word (Some c.scale.b)', 'Word (Some c.scale.b) :: Word (Some c.scale.a)') + c('Word (Some a) :: Word (Some b)', 'Word (Some b) :: Word (Some a)') + law('format_laws', ('Word (Some a) :: Word (Some b)', 'Word (Some b) :: Word (Some a)')) + law('seat_laws', ('c.scale.a', 'c.scale.x'), ('c.scale.b', 'c.scale.a'), ('c.scale.x', 'c.scale.b')),
 'B4 and B5 change places': s('b4 = s.n4; b5 = s.n5', 'b4 = s.n5; b5 = s.n4') + ps('b4 = s.n4; b5 = s.n5', 'b4 = s.n5; b5 = s.n4'), 'the reason 2 is 3': m('f.with_value = 0Z then 2Z', 'f.with_value = 0Z then 3Z') + pm('m = 0Z then 2Z', 'm = 0Z then 3Z'),
 'the figure is not divided by the trees': m('(f.with_value * n * c.scale.b)', '(f.with_value * c.scale.b)') + pm('(Plain_range.amount_of trees * m)', 'm') + law('means_laws', ('(f.with_value * many trees * c.scale.b)', '(f.with_value * c.scale.b)'), ('f.with_value * many trees * c.scale.b in', 'f.with_value * c.scale.b in'), ('denominator f.with_value (many trees) c.scale.b', 'Weather_laws.up_product c.scale.b f.with_value')),
 '100 scenes are too many': m('many c.scenes <= 100Z', 'many c.scenes <= 99Z') + pm('101Z <= Plain_range.amount_of c.scenes', '100Z <= Plain_range.amount_of c.scenes'), 'side 4 is too long': m('in_ 1Z c.side 4Z', 'in_ 1Z c.side 3Z') + pm('outside 1Z c.side 4Z', 'outside 1Z c.side 3Z') + law('means_laws', ('1Z c.side 4Z', '1Z c.side 3Z')), 'the time 10^13 is outside': m('v <= 10_000_000_000_000Z', 'v <= 9_999_999_999_999Z') + pm('10_000_000_000_000Z', '9_999_999_999_999Z') + law('means_laws', ('10_000_000_000_000Z', '9_999_999_999_999Z')),
 'side 5 is allowed without a scene': m('Range_spec.in_ 1Z c.side 4Z)', '(Range_spec.in_ 1Z c.side 4Z || (c.side = 5Z && many c.scenes = 0Z)))') + pm('|| outside 1Z c.side 4Z }', '|| (outside 1Z c.side 4Z && not (c.side = 5Z && Plain_range.amount_of c.scenes = 0Z)) }'),
 # The same in words.ml and model.py: examples.py alone can find these.
 'the reason 2 is 3, everywhere': m('f.with_value = 0Z then 2Z', 'f.with_value = 0Z then 3Z') + pm('m = 0Z then 2Z', 'm = 0Z then 3Z') + law('words', ('m = 0Z then 2Z', 'm = 0Z then 3Z')) + of('model')('2 if here', '3 if here'),
 'a missing corner is always left out, everywhere': s('quantities_at c.leave', 'quantities_at true') + ps('is_missing c.leave', 'is_missing true') + law('scene_laws', ('c.leave', 'true')) + law('words', ('Plain_forest.is_missing c.Chain_spec.leave', 'Plain_forest.is_missing true')) + of('model')("elif not q['leave']: return None", 'else: pass'),
 'the time 10^13 is outside, everywhere': m('v <= 10_000_000_000_000Z', 'v <= 9_999_999_999_999Z') + pm('10_000_000_000_000Z', '9_999_999_999_999Z') + law('means_laws', ('10_000_000_000_000Z', '9_999_999_999_999Z')) + law('words', ('0Z v 10_000_000_000_000Z', '0Z v 9_999_999_999_999Z')) + law('premises', ('10_000_000_000_000Z', '9_999_999_999_999Z')) + of('model')('T13 = 10 ** 13', 'T13 = 10 ** 13 - 1'),
 'side 4 is too long, everywhere': m('in_ 1Z c.side 4Z', 'in_ 1Z c.side 3Z') + pm('outside 1Z c.side 4Z', 'outside 1Z c.side 3Z') + law('means_laws', ('1Z c.side 4Z', '1Z c.side 3Z')) + law('words', ('outside 1Z c.Chain_spec.side 4Z', 'outside 1Z c.Chain_spec.side 3Z')) + law('premises', ('s <= 4Z', 's <= 3Z'), ('1Z side 4Z', '1Z side 3Z')) + of('model')("off(1, q['side'], 4)", "off(1, q['side'], 3)"),
 'B4 and B5 change places, everywhere': s('b4 = s.n4; b5 = s.n5', 'b4 = s.n5; b5 = s.n4') + ps('b4 = s.n4; b5 = s.n5', 'b4 = s.n5; b5 = s.n4') + law('words', ('b4 = s.Chain_spec.n4; b5 = s.Chain_spec.n5', 'b4 = s.Chain_spec.n5; b5 = s.Chain_spec.n4')) + of('model')('day = [l for t', 'bands = [*bands[:3], bands[4], bands[3], *bands[5:]]; day = [l for t'),
 'the scenes in the time of India, everywhere': m('Window_spec.is_in 0Z', 'Window_spec.is_in 330Z') + law('plain_month', ('falls_in from behind 0Z', 'falls_in from behind 330Z')) + law('means_laws', ('Common_laws.in_is 0Z', 'Common_laws.in_is 330Z')) + law('words', ('falls_in from behind 0Z', 'falls_in from behind 330Z')) + of('model')('f * DAY <= s < t * DAY', 'f * DAY <= s + 19_800_000 < t * DAY'),
 'to the right and upward change places, everywhere': c('Word (Some c.to_right) :: Word (Some c.upward)', 'Word (Some c.upward) :: Word (Some c.to_right)') + c('Word (Some to_right) :: Word (Some upward)', 'Word (Some upward) :: Word (Some to_right)') + TURNED + law('words', ('(Some c.Chain_spec.to_right) :: Word_spec.Word (Some c.Chain_spec.upward)', '(Some c.Chain_spec.upward) :: Word_spec.Word (Some c.Chain_spec.to_right)'), ('(Some to_right) :: Word_spec.Word (Some upward)', '(Some upward) :: Word_spec.Word (Some to_right)')) + of('model')('right=w.number(), up=w.number()', 'up=w.number(), right=w.number()'),
}
RUN = {'the last line is left out': run('List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; go later in', 'List.iter (fun v -> Buffer.add_char b (Char.chr v)) t; if Buffer.length b < 9_000_000 then go later in'), 'a failure ends with 0': run('close_out_noerr stdout; exit 3', 'close_out_noerr stdout; exit 0'), 'other words end with 3': run('exit 1)', 'exit 3)'), 'OUT is opened first': run("      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in\n      let ch = open_out_bin out in", "      let ch = open_out_bin out in\n      let s = In_channel.with_open_bin file In_channel.input_all in\n      let b = lines s in"), 'OUT is not made shorter': run('open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat ] 0o666 out'), 'a full stack is not seen': run('Sys.with_async_exns (fun () ->', '(fun f -> f ()) (fun () ->')}
D = 'native/image_chains_2/'; P = D + 'month/'; TESTS = ('examples.py', 'effects.py', 'runner_test.py', 'long_lines.py', 'against_reference.py', 'model.py', 'marks.py', 'breaks.py'); EMPTY = {f'{x} is empty': (f'{D}{x}', None, f'{x} is another one') for x in TESTS}
BUILD = {**EMPTY, 'run.ml is another one': (P + 'run.ml', ('exit 1)', 'exit 0)'), 'a file has changed'), 'the model of the windows is another one': ('native/image_chains/model.py', '\n', 'model.py is another one'), 'the model of the trees is another one': ('native/stored_forest/model.py', '\n', 'model.py is another one'),
 'a step on trust': (P + 'corner_laws.ml', '\nlet (more @ total) (u : unit) : {u : unit | 1Z = 2Z} = assume_ (1Z = 2Z)\n', 'corner_laws'), 'a law that is not total': (P + 'chain_laws.ml', '\nlet nonsense (u : unit) : {u : unit | 1Z = 2Z} = raise Not_found\n', 'chain_laws'),
 'a false law': (P + 'chain_laws.ml', '\nlet (nonsense @ total) (u : unit) : {u : unit | 1Z = 2Z} = ()\n', 'could not be proved'), 'a law of the format says less': (P + 'format_laws.ml', '\nlet chain_is_read = ()\n', 'rror'), 'the places say less': (P + 'seat_laws.ml', '\nlet weather_told = ()\n', 'rror'), 'a scene alone says less': (P + 'chain_laws.ml', '\nlet scene_alone = ()\n', 'rror'),
 'no line has room': (P + 'chain_spec.ml', ('let[@def] has_room (c : chain) : bool = ', 'let[@def] has_room (c : chain) : bool = false && '), 'could not be proved'), 'the second statement is empty': (P + 'rule_plain.ml', ('Some c -> right_for c a', 'Some c -> right_for c a || true'), 'could not be proved'),
 'a word is hidden': (P + 'plain_month.ml', '\nlet[@def] outside (low : t) (v : t) (high : t) : bool = v < low\n', 'already bound'), 'a word without an equation': (P + 'plain_month.ml', '\nlet[@def] extra (b : t) : bool = b = 0Z\n', 'no equation for extra'), 'a type with a condition': (P + 'plain_month.ml', '\ntype small = {v : t | v < 3Z}\n', 'a type with a condition'),
 'a module in a file': (P + 'corner_laws.ml', '\nmodule X = struct end\n', 'holds a module'), 'a file of images is changed': ('native/images/window_spec.ml', '\n', 'a file has changed'), 'a file of stored_forest is changed': ('native/stored_forest/forest_spec.ml', '\n', 'a file has changed'), 'a file of watershed_texts is changed': ('native/watershed_texts/plain.ml', '\n', 'a file has changed'),
 'order.txt is shorter': (P + 'order.txt', ('chain_laws\n', ''), 'order.txt has other files'), 'a file more': (P + 'list.ml', '', 'does not know: month list.ml'), 'the second program is another one': ('reference/image_chains_2/made_up.py', '\n', 'made_up.py is another one'), 'the array library is changed': (LIBRARY + '/vox_iarray.ml', '\n', 'the array library of Vox has changed'),
 'trusted.py is empty': ('native/trusted.py', None, 'trusted.py is another one'), 'another compiler': ('fake', 'VOX', 'not the known compiler'), 'another solver': ('fake', 'z3', 'z3'), 'another interpreter': ('fake', 'PYTHON', 'not the known compiler'), 'settings of the compiler': ('fake', 'params', 'a file with settings of the compiler')}

def altered(name, changes):
    texts = {}
    for file, a, b, *every in changes:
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
    for x, t in texts.items():
        if x != 'model': (dir / f'{x}.ml').write_text(t)
    return again
def compiled(dir, files, *more):
    for x in files:
        r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', *more, '-c', f'{x}.ml'], cwd=dir, capture_output=True, text=True)
        if r.returncode: at = r.stderr.find('Error'); return x, ''.join(re.findall(r'line[s]? (\d+)', r.stderr[:at])[-1:]), r.stderr[at:].split('\n')[0]
PROOF = ('could not be proved', 'decrease', 'ermination')
def gave_up(said): return 'Refinement solver' in said  # it returned unknown, was stopped or failed: that says nothing about the law
def proof(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); again = copied(dir, texts); r = compiled(dir, again); shutil.rmtree(dir)
    if kind == 'SAME': return r is None, 'accepted' if r is None else f'REJECTED {r}'
    if r is None: return False, 'NOT REJECTED'
    x, line, why = r
    if gave_up(why): return False, f'GAVE UP, {x} line {line}: {why[:80]}'
    return any(p in why for p in PROOF) and x.endswith('_laws'), f'Vox, {x} line {line}: {why[:80]}'
def link(dir): return subprocess.run([voxc, '-O3', '-w', '-a', *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')] if (dir / f'{x}.cmx').exists()], 'run.ml', '-o', 'image_chains_2_month'], cwd=dir, capture_output=True, text=True)
def test(dir, name, *more, at=here): return subprocess.run([sys.executable, '-I', '-B', at / f'{name}.py', dir, *more], capture_output=True, text=True, env=os.environ | {'FIRST': '1'})
def alike(kind, name, changes):
    dir = folder(kind, name); texts = altered(name, changes); everywhere = 'model' in texts; again = copied(dir, texts); r = compiled(dir, again)
    if r and gave_up(r[2]): shutil.rmtree(dir); return False, f'GAVE UP: {r}'
    if r and r[0] not in HEART: shutil.rmtree(dir); return False, f'Vox rejects it: {r}'
    items = re.split(r'\n(?=let )', texts.get('words', TEXT['words'])); gone = [f'{x.capitalize()}.' for x in ALL[ALL.index(r[0]):]] if r else []; (dir / 'words.ml').write_text('\n'.join(x for x in items if not any(y in x for y in gone)) + '\n')  # without the words of files that are not compiled
    s = compiled(dir, ['words'])
    if everywhere and not r and not s:
        for x in WRITTEN: (dir / f'{x}.ml').write_text(texts.get(x, TEXT[x]))
        s = compiled(dir, WRITTEN)
    if s and gave_up(s[2]): shutil.rmtree(dir); return False, f'GAVE UP: {s}'
    shutil.copy2(built / 'run.ml', dir); l = link(dir); shutil.copy2(here / 'examples.py', dir); (dir / 'model.py').write_text(texts.get('model', TEXT['model']).replace('pathlib.Path(__file__).resolve().parents[1]', f'pathlib.Path({str(native)!r})')); t = test(dir, 'examples', '0', at=dir) if not l.returncode else l; shutil.rmtree(dir)
    good = (s is None if everywhere else s is not None and any(p in s[2] for p in PROOF)) and t.returncode == 1 and 'Traceback' not in t.stderr
    return good, f'{"the laws hold" if not r else r[0] + ".ml fails"}, {'no equation' if s is None else f'{s[0]}.ml line {s[1]}'} fails, examples.py: {(t.stdout or t.stderr).strip().split(chr(10))[0][:90]}'
ONE = threading.Lock()  # runner_test.py takes memory, so it runs once at a time
def tested(kind, name, changes):
    dir = folder(kind, name); copied(dir, {}); (dir / 'run.ml').write_text(altered(name, changes)['run']); l = link(dir)
    if l.returncode: shutil.rmtree(dir); return False, 'NOT BUILT ' + l.stderr[-300:]
    with ONE: r = test(dir, 'runner_test')
    shutil.rmtree(dir); said = r.stdout.strip().split('\n'); return r.returncode == 1 and 'Traceback' not in r.stderr, f'runner_test.py: {said[0][:110]}' if r.returncode else 'NOT FOUND'
def build(kind, name, change):
    file, text, want = change; dir = folder(kind, name); env = {'ONLY': 'proof'}
    for d in ('reference/image_chains_2', 'native/image_chains_2', 'native/image_chains', 'native/stored_forest', 'native/images', 'native/watershed_texts', 'native/zones', 'native/areas', LIBRARY): shutil.copytree(native.parent / d, dir / d, ignore=shutil.ignore_patterns('__pycache__', 'build'))
    shutil.copy2(native / 'trusted.py', dir / 'native')
    if file == 'fake':
        p = dir / 'fake'; p.mkdir(); real = pathlib.Path(os.environ['VOX']); where = subprocess.run([real, '-where'], capture_output=True, text=True).stdout.strip()
        if text == 'params':  # a compiler whose library has the file; all else is that of the known one
            lib = p / 'lib'; lib.mkdir(); [os.symlink(x, lib / x.name) for x in pathlib.Path(where).iterdir()]; (lib / 'ocaml_compiler_internal_params').write_text('')
            x = p / 'ocamlopt'; x.write_text(f'#!/bin/sh\nOCAMLLIB={lib} exec {real} "$@"\n'); env |= {'VOX': str(x), 'OTHER_VOX': '1'}
        else:
            x = p / {'VOX': 'ocamlopt', 'PYTHON': 'python3', 'z3': 'z3'}[text]; x.write_text('#!/bin/sh\nexit 0\n')
            if text == 'z3':  # build.sh sets its own PATH, so the copy of build.sh looks here first, as if the solver were changed at its place
                b = dir / D / 'build.sh'; t = b.read_text(); a = 'path=/opt/homebrew/bin:/usr/bin:/bin;'
                if t.count(a) != 1: sys.exit(f'{name}: the PATH is not once in build.sh')
                b.write_text(t.replace(a, f'path={p}:/opt/homebrew/bin:/usr/bin:/bin;')); want = 'not the known compiler'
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
    for x in SOURCE:
        if x == 'model': continue
        if x in WRITTEN:
            if TEXT[x] not in (here / 'build.sh').read_text(): sys.exit(f'{x}.ml is not the one in build.sh: run build.sh first')
            continue
        if not (built / f'{x}.ml').exists() or (built / f'{x}.ml').read_text() != TEXT[x]: sys.exit(f'{x}.ml is not the one that was built: run build.sh first')
    part = sys.argv[1] if len(sys.argv) > 1 else ''; kinds = (('BOTH', BOTH, proof), ('SAME', SAME, proof), ('LOOSE', LOOSE, proof), ('ALIKE', ALIKE, alike), ('RUN', RUN, tested), ('BUILD', BUILD, build))
    work = [(f_, k, n, x) for k, d, f_ in kinds for n, x in d.items() if part in n or part == k]
    made = [re.sub(r'\W+', '_', f'{k} {n}') for k, d, _ in kinds for n in d]
    if twice := {x for x in made if made.count(x) > 1}: sys.exit(f'two mistakes would share a folder: {twice}')
    for f_, k, n, x in work:  # every text to change is there: seen before the first run
        if f_ is not build: altered(n, x)
        elif isinstance(x[1], tuple) and (native.parent / x[0]).read_text().count(x[1][0]) != 1: sys.exit(f'{n}: not once in {x[0]}: {x[1][0][:80]}')
    count = {}; wrong = 0
    with ThreadPoolExecutor(2) as pool:
        for (_, k, n, _), (good, why) in zip(work, pool.map(lambda x: x[0](*x[1:]), work)): print(f'{"ok " if good else "BAD"} {k} {n}: {why}', flush=True); wrong += not good; count[k] = count.get(k, 0) + good
    shutil.rmtree(built / 'breaks', ignore_errors=True); print(f'{count}, {wrong} not as they should be'); sys.exit(wrong > 0)

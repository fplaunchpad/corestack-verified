"""40 changes of native/report_indicators at report_indicators-v1. changes.py BASE [ids...]
BASE holds native/ (report_indicators, zones, areas/voxc, trusted.py) and has a build of the unchanged files; a .tools symlink stands beside native.
For D ids three runs: 'a' the definition alone (its code goes with it), 'b' the second statement and the laws too. C ids change the code alone.
Each run says which step finds it: a file of the proof, contract, marks, examples, effects, runner_test, or nothing. FULL=1 goes on after a find by a test."""
import os, pathlib, re, shutil, subprocess, sys, json
from concurrent.futures import ThreadPoolExecutor
BASE = pathlib.Path(sys.argv[1]).resolve(); N = BASE / 'native'; SRC = N / 'report_indicators'; OUT = N / 'build/report_indicators'; WORK = pathlib.Path(__file__).resolve().parent / 'work'
Q, R, P, C, NS, NP = 'question_spec', 'rule_spec', 'plain', 'cell_spec', 'names_spec', 'names_plain'
RL, FL, NL, UL, HL = 'refusal_laws', 'figure_laws', 'names_laws', 'unique_laws', 'heart_laws'
sal = '115Z; 97Z; 108Z; 105Z; 110Z; 101Z'
# id: (name, definition, second statement and laws)
D = {
 'D1': ('no limit for the lines of the second layer', [(Q, 'layer_small s.kind s.one && layer_small s.kind s.two', 'layer_small s.kind s.one')], [(P, ' || (has_second kind && too_large l two g most)', '')]),
 'D2': ('latest: only a year at most 10 before e', [(R, 'if latest = 1Z then y <= e else', 'if latest = 1Z then y <= e && e - y <= 10Z else')],
   [(P, 'year_back l x e (if number_at l 1Z = 1Z then 2000Z else e)', 'year_back l x e (if number_at l 1Z = 1Z then e - 10Z else e)'), (FL, 'bool = if latest = 1Z then y <= e else y = e', 'bool = if latest = 1Z then y <= e && e - y <= 10Z else y = e'), (FL, 'if latest = 1Z then 2000Z else e', 'if latest = 1Z then e - 10Z else e'), (UL, 'year_back l x e (if number_at l 1Z = 1Z then 2000Z else e)', 'year_back l x e (if number_at l 1Z = 1Z then e - 10Z else e)')]),
 'D3': ('a name of more than 1,000 signs is refused, Size', [(Q, '| Name (table, _, odd) -> if not (from_to 1Z table 4Z) then 11Z else', '| Name (table, text, odd) -> if not (from_to 1Z table 4Z) then 11Z else if 1_000Z < length text then 12Z else')],
   [(P, 'if why = 11Z then outside 1Z (v 1Z) 4Z else', 'if why = 11Z then outside 1Z (v 1Z) 4Z else if why = 12Z then 1_004Z <= n else')]),
 'D4': ('more than 1,000 marks are refused, Size', [(Q, 'if is_in (m ()) marks then 11Z else', 'if is_in (m ()) marks then 11Z else if 1_000Z < length marks then 12Z else')],
   [(P, 'if why = 11Z then some_gone l 2Z (2Z + v 1Z) else', 'if why = 11Z then some_gone l 2Z (2Z + v 1Z) else if why = 12Z then 1_001Z <= v 1Z else')]),
 'D5': ('the hyphen U+2010 is a space too', [(NS, 'c = 45Z || c = 95Z', 'c = 45Z || c = 8208Z || c = 95Z')], [(NP, 'c = 45Z || c = 95Z', 'c = 45Z || c = 8208Z || c = 95Z')]),
 'D6': ('the Kelvin sign U+212A is a k', [(NS, 'then 32Z else c\n', 'then 32Z else if c = 8490Z then 107Z else c\n')], [(NP, 'bool = if 65Z <= c', 'bool = if c = 8490Z then d = 107Z else if 65Z <= c')]),
 'D7': ('section 6: years after the 10th up to 10^15 cm2', [(Q, '=\n  if kind = 2Z || kind = 12Z || (kind = 7Z && which = 1Z) then -1Z', '=\n  if kind = 6Z && which = 1Z && 10Z < j then 1_000_000_000_000_000Z else if kind = 2Z || kind = 12Z || (kind = 7Z && which = 1Z) then -1Z')],
   [(P, '=\n  if kind = 3Z || kind = 4Z || kind = 6Z', '=\n  if kind = 6Z && not is_second && 11Z <= j then 1_000_000_000_000_000Z else if kind = 3Z || kind = 4Z || kind = 6Z')]),
 'D8': ('more than 100 years are refused only when the layer is there', [(Q, '100Z < s.n ||', '(100Z < s.n && (match s.one with Absent -> false | Lines _ -> true)) ||')],
   [(P, '101Z <= v 5Z ||', '(101Z <= v 5Z && number_at l one <> 0Z) ||'), (RL, '  first_layer_def l; longest_def k;', '  layer_stands_def l one f s.one; first_layer_def l; longest_def k;')]),
 'D9': ('groundwater has the name saline, code 4', [(NS, '(* not accessed *); code = 4Z } ]', '(* not accessed *); code = 4Z };\n    { name = [ %s ]; code = 4Z } ]' % sal)],
   [(NP, 'let[@def] slopes_', 'let[@def] saline_ (rest : t list) : t list = small 19Z :: small 1Z :: small 12Z :: small 9Z :: small 14Z :: small 5Z :: rest\nlet[@def] slopes_'),
    (NP, 'reads_as l (not_ (32Z :: accessed_ [])) then', 'reads_as l (not_ (32Z :: accessed_ [])) || reads_as l (saline_ []) then'),
    (NL, '  code_in_def (tail l5) neat;', '  let l6 = tail l5 in code_in_def l6 neat; tail_def l6; saline__def ([]); reads_is l text (saline_ []);\n  code_in_def (tail l6) neat;')]),
 'D10': ('skip: one known year of 5 or more is not enough', [(C, 'if gaps = 1Z then (if knowns l = 0Z then', 'if gaps = 1Z && not (knowns l = 1Z && 5Z <= places l) then (if knowns l = 0Z then')],
   [(P, 'if gaps = 1Z && 1Z <= known_count v j stop then 0Z', 'if gaps = 1Z && 1Z <= known_count v j stop && not (known_count v j stop = 1Z && 5Z <= stop - j) then 0Z')]),
 'D11': ('a key above 100,000 is refused, Range', [(Q, 'not x.odd && 1Z <= x.key &&', 'not x.odd && 1Z <= x.key && x.key <= 100_000Z &&')], [(P, '(number_at l p <= 0Z\n', '(number_at l p <= 0Z || 100_001Z <= number_at l p\n')]),
 'D12': ('no data is missing only for the first two tables', [(NS, 'if same_list text (no_data ()) then', 'if n <= 2Z && same_list text (no_data ()) then')],
   [(NP, 'reads_as l [] || reads_as l (no_ (32Z :: data_ []))', 'reads_as l [] || (table <= 2Z && reads_as l (no_ (32Z :: data_ [])))'), (UL, 'reads_as l [] || reads_as l (no_ (32Z :: data_ []))', 'reads_as l [] || (table <= 2Z && reads_as l (no_ (32Z :: data_ [])))')]),
 'D13': ('below: 95 and not 100 percent when all eleven are low', [(R, 'if j = 11Z then { up = 100Z;', 'if j = 11Z then { up = (if edge = 1Z then 95Z else 100Z);')],
   [(P, 'if i = 11Z then 100Z else stair', 'if i = 11Z then (if number_at l 1Z = 1Z then 95Z else 100Z) else stair'), (FL, 'if i = 11Z then 100Z else stair', 'if i = 11Z then (if edge = 1Z then 95Z else 100Z) else stair'), (UL, 'if i = 11Z then 100Z else stair', 'if i = 11Z then (if number_at l 1Z = 1Z then 95Z else 100Z) else stair')]),
 'D14': ('the flag is 1 when the farmland is exactly the limit', [(R, 'num fb + num fs > limit', 'num fb + num fs >= limit')],
   [(P, 'if lost <= limit ||', 'if lost < limit ||'), (FL, 'num fb + num fs > limit', 'num fb + num fs >= limit'), (FL, 'if lost <= limit ||', 'if lost < limit ||'), (UL, 'if lost <= number_at l 2Z ||', 'if lost < number_at l 2Z ||'), (HL, 'num (at one 0Z) + num (at one 1Z) > limit', 'num (at one 0Z) + num (at one 1Z) >= limit')]),
 'D15': ('a half goes down', [(C, 't = (2Z * a + b) / (2Z * b)', 't = (2Z * a + b - 1Z) / (2Z * b)')], [(P, '2Z * p - q < 2Z * (r * q) && 2Z * (r * q) <= 2Z * p + q', '2Z * p - q <= 2Z * (r * q) && 2Z * (r * q) < 2Z * p + q')]),
 'D16': ('upstream: a number above 100,000 is not counted', [(R, 'one_if (v <> w && not (is_in v rest))', 'one_if (v <> w && v <= 100_000Z && not (is_in v rest))')],
   [(P, 'if number_at l i = w || comes_again', 'if number_at l i = w || 100_000Z < number_at l i || comes_again'), (FL, 'one_if_def (v <> w && not (is_in v r))', 'one_if_def (v <> w && v <= 100_000Z && not (is_in v r))'), (HL, 'one_if_def (v <> w && not (is_in v r))', 'one_if_def (v <> w && v <= 100_000Z && not (is_in v r))')]),
 'D17': ('write: any number below M is missing too', [(C, 'if x <> m () then 1Z :: x', 'if x > m () then 1Z :: x')], [(P, '(if x <> gone () then out a o = 1Z', '(if x > gone () then out a o = 1Z')]),
 'D18': ('more than 100,000 watersheds that are asked for are refused, Size', [(Q, '100_000Z < s.w ||', '100_000Z < s.w || 100_000Z < length s.asked ||')], [(P, '100_001Z <= v 3Z ||', '100_001Z <= v 3Z || 100_001Z <= v 4Z ||')]),
 'D19': ('cropped share: an area of 0 comes before a missing C', [(R, ': figure = figure_if [ area; c ] (num area <> 0Z) (nearest (10_000Z * num c) (num area))', ': figure = if area.why = 0Z && num area = 0Z then none 5Z else figure_if [ area; c ] (num area <> 0Z) (nearest (10_000Z * num c) (num area))')],
   [(P, '(or_else (why x 0Z) (or_else (why y 0Z) (if area = 0Z then 5Z else 0Z)))', '(or_else (why x 0Z) (or_else (if area = 0Z then 5Z else 0Z) (why y 0Z)))'), (FL, '(or_else (why x 0Z) (or_else (why y 0Z) (if seen x 0Z = 0Z then 5Z else 0Z)))', '(or_else (why x 0Z) (or_else (if seen x 0Z = 0Z then 5Z else 0Z) (why y 0Z)))'), (UL, '(or_else (why x 0Z) (or_else (why y 0Z) (if area = 0Z then 5Z else 0Z)))', '(or_else (why x 0Z) (or_else (if area = 0Z then 5Z else 0Z) (why y 0Z)))')]),
 'D20': ('a limit of 0: no value is low', [(R, 'bool = if edge = 1Z then num c < t else num c <= t', 'bool = if t = 0Z then false else if edge = 1Z then num c < t else num c <= t')], [(P, 'if v < t || (v = t && edge = 0Z) then i', 'if t <> 0Z && (v < t || (v = t && edge = 0Z)) then i')]),
 'X1': ('beyond the 40: section 12 gives reason 5 for each missing cell, so the reason is not that of the first missing one', [(R, 'let c = at one 0Z in let l = entries c in let is_season', 'let c = at one 0Z in let l = entries c in let c = (if c.why <> 0Z then missing 5Z else c) in let is_season')],
   [(P, 'let reason = or_else (why x 0Z) (if stop <= i then 5Z else 0Z) in', 'let reason = or_else (if why x 0Z = 0Z then 0Z else 5Z) (if stop <= i then 5Z else 0Z) in'), (UL, 'let reason = or_else (why x 0Z) (if stop <= i then 5Z else 0Z) in', 'let reason = or_else (if why x 0Z = 0Z then 0Z else 5Z) (if stop <= i then 5Z else 0Z) in'),
    (FL, 'let reason = or_else (why x 0Z) (if stop <= i then 5Z else 0Z) in', 'let reason = or_else (if why x 0Z = 0Z then 0Z else 5Z) (if stop <= i then 5Z else 0Z) in'), (FL, 'let c = at one 0Z in let e = entries c in list_is x c;\n  let season', 'let c = at one 0Z in let e = entries c in list_is x c; missing_def 5Z;\n  let c = (if c.why <> 0Z then missing 5Z else c) in let season'),
    ('answer_laws', 'weeks_def one; let e = entries c in let is_season', 'weeks_def one; let e = entries c in let c = (if c.why <> 0Z then missing 5Z else c) in let is_season'), (HL, 'weeks_def one; let e = entries c in let season', 'weeks_def one; let e = entries c in let c = (if c.why <> 0Z then missing 5Z else c) in let season')]),
}
C_ = {
 'C1': ('quick_answer never uses the tree', [('index', 'if of_int w = s.w then figures_quick s w (numbers s.ys) (index w s.one) (index w s.two) s.asked else answer q', 'ignore w; answer q')]),
 'C2': ('the tree adds a line behind the others of its key', [('tree', 'Fork (l, x :: here, r)', 'Fork (l, (match here with [] -> [ x ] | h :: t -> h :: x :: t), r)')]),
 'C3': ('the tree has its middle a place too far', [('tree', 'then get l lo (c - 1) key else get r (c + 1) hi key', 'then get l lo c key else get r (c + 1) hi key')]),
 'C4': ('the tree has room for 99,999 watersheds', [('tree', 'Bigint.( <= ) v 100_000Z then (match', 'Bigint.( <= ) v 99_999Z then (match')]),
 'C5': ('a return belongs to the word', [('scan', 'if c = 32 || c = 9 || c = 13 then', 'if c = 32 || c = 9 then')]),
 'C6': ('a word begins to be wrong only when two minus follow', [('scan', '| Minus _ | Wrong -> Wrong)\n', '| Minus v -> Digits (v, 10Z) | Wrong -> Wrong)\n')]),
 'C7': ('digits are read with the scale of the place before', [('scan', 'Bigint.mul 10Z n) in ghost_', 'n) in ghost_')]),
 'C8': ('small numbers go up to 10^19', [('writing', 'v 1_000_000_000_000_000Z then', 'v 10_000_000_000_000_000_000Z then')]),
 'C9': ('a line without a line feed at the end is not answered', [('program', 'else Line (t, { from = e })', 'else Done')]),
 'C10': ('the index is made for one watershed less', [('index', 'Kept (grow w l)', 'Kept (grow (if Stdlib.( > ) w 1 then Stdlib.( - ) w 1 else w) l)')]),
 'C11': ('run: without memory it ends with 0', [('run', 'with why -> say', 'with Out_of_memory -> exit 0 | why -> say')]),
 'C12': ('run: IN named - is standard input', [('run', 'In_channel.with_open_bin file In_channel.input_all', '(if file = "-" then In_channel.input_all stdin else In_channel.with_open_bin file In_channel.input_all)')]),
 'C13': ('run: OUT is removed when it cannot be written in full', [('run', 'Buffer.output_buffer ch b; close_out ch;', '(try Buffer.output_buffer ch b; close_out ch with e -> close_out_noerr ch; (try Sys.remove out with _ -> ()); raise e);')]),
 'C14': ('run: IN is cut after 200,000,000 bytes', [('run', 'let b = lines s in', 'let s = if String.length s > 200_000_000 then String.sub s 0 200_000_000 else s in let b = lines s in')]),
 'C15': ('run: OUT is removed before it is written', [('run', 'let ch = open_out_bin out in', '(if Sys.file_exists out then Sys.remove out); let ch = open_out_bin out in')]),
 'C16': ('run: the output is written while it is made', [('run', 'let b = lines s in\n      let ch = open_out_bin out in', 'let ch = open_out_bin out in\n      let b = lines s in')]),
 'C17': ('run: done is said before OUT is closed', [('run', 'close_out ch;\n      print_endline "done"', 'print_endline "done"; close_out ch')]),
 'C18': ('run: the message does not name the fault', [('run', 'Sys_error said -> said | _ -> Printexc.to_string why', '_ -> "report_indicators"')]),
 'C19': ('run: an OUT that is there is written over from its start and not cut', [('run', 'open_out_bin out', 'open_out_gen [ Open_wronly; Open_creat; Open_binary ] 0o666 out')]),
 'C20': ('run: a signal to stop ends it with 0', [('run', 'try Sys.with_async_exns (fun () ->', 'Sys.set_signal Sys.sigterm (Sys.Signal_handle (fun _ -> exit 0));\n  try Sys.with_async_exns (fun () ->')]),
}
ORDER = SRC.joinpath('order.txt').read_text().split(); OWN = [f for f in ORDER if '/' not in f]; NAMES = [f.split('/')[-1] for f in ORDER]
ENV = os.environ | {'PYTHONDONTWRITEBYTECODE': '1'}
def vox(d, *a): return subprocess.run([str(N / 'areas/voxc'), '-O3', '-w', '+228-222', '-warn-error', '+228', *a], cwd=d, capture_output=True, text=True, env=ENV)
def one(id, part, edits):
    d = WORK / (id + part); shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
    for f in OUT.iterdir():
        if f.is_file() and f.name != 'report_indicators': shutil.copy2(f, d)
    touched = set()
    for f, a, b in edits:
        p = d / (f + '.ml'); s = p.read_text(); assert a in s, (id, f, a); p.write_text(s.replace(a, b)); touched.add(f)
    first = min([OWN.index(f) for f in touched if f in OWN], default=len(OWN)); proof = 'run' not in touched; found = None; said = ''
    # The program first, so that a change that a proof rejects shows also what the tests say of it.
    for f in OWN[first:] + (['contract'] if proof else []):
        for x in d.glob(f + '.cm*'): x.unlink()
        r = vox(d, '-c', f + '.ml')
        if r.returncode: found = f; said = (r.stdout + r.stderr); break
    if found: res = dict(found='proof:' + found if 'could not be proved' in said else 'compile:' + found, said=said[:1500])
    else:
        r = vox(d, *[n + '.cmx' for n in NAMES[:NAMES.index('text_laws')]], 'run.ml', '-o', 'report_indicators')
        if r.returncode: res = dict(found='compile:run', said=(r.stdout + r.stderr)[:1500])
        else:
            res = dict(found='nothing', said='')
            for t in ('examples', 'effects', 'runner_test'):
                r = subprocess.run([sys.executable, '-I', str(SRC / (t + '.py')), str(d / 'report_indicators')], capture_output=True, text=True, env=ENV | {'SHOW': '3'})
                if r.returncode: res = dict(found=t, said=(r.stdout + r.stderr)[:1200]); break
    for x in d.glob('*'):
        if x.name != 'report_indicators' and x.suffix != '.ml': x.unlink()
    res |= dict(id=id, part=part, name=(D | C_)[id][0]); print(json.dumps(res), flush=True); return res
if __name__ == '__main__':
    want = sys.argv[2:]; jobs = []
    for i, (n, a, b) in D.items():
        if (not want and i[0] != 'X') or i in want or i + 'a' in want: jobs.append((i, 'a', a))
        if (not want and i[0] != 'X') or i in want or i + 'b' in want: jobs.append((i, 'b', a + b))
    for i, (n, a) in C_.items():
        if not want or i in want: jobs.append((i, '', a))
    with ThreadPoolExecutor(int(os.environ.get('JOBS', 2))) as pool: list(pool.map(lambda j: one(*j), jobs))

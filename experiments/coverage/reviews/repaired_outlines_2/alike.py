#!/usr/bin/env python3
"""alike.py FOLDER [NAME ...]   changes of native/repaired_outlines that are made everywhere alike: in the definition, in the second statement and in the words of the laws.
FOLDER is the one of a finished build. The files of the proofs are changed with them, so that every proof fits. contract.ml, readers.ml and premises.ml of build.sh are compiled as they stand, but for hints
of premises.ml that name a number. more_readers.ml, beside this file, has the laws that are proposed. A change that the first three take has no law for a reader against it. words.ml, which has the text of each word, is asked after them, and then the examples."""
import concurrent.futures, os, pathlib, re, shutil, subprocess, sys
built = pathlib.Path(sys.argv[1]).resolve(); native = pathlib.Path(__file__).resolve().parents[1]; here = native / 'repaired_outlines'; voxc = native / 'areas/voxc'
ORDER = (here / 'order.txt').read_text().split()
def named(l): m = l.split('/')[-1]; return f'i{l.split(":")[0][1:]}__{m[0].upper()}{m[1:]}' if ':' in l else m
ALL = [named(l) for l in ORDER]; GROUP = {named(l): l.split(':')[0] for l in ORDER if ':' in l}
qs, rp, ix, rl, al, ap, af, rd, ls, rf, kl, pr, es, ss = 'question_spec rule_plain index rule_laws answer_laws answer_plain asked_form reading land_spec refused_laws kept_laws premises edge_spec in_shapes__Shape_spec'.split()
PAIR = '''let (pair_is @ total) (a : values) (v : t) (w : t) : {u : unit | (size a = 2Z && gives a 0Z v && gives a 1Z w) === (a === [ Some v; Some w ])} =
  let r2 : values = [ Some w ] in let r1 : values = Some v :: r2 in let none : values = [] in size_def a; size_def r1; size_def r2; size_def none; gives_def a 0Z v; gives_def a 1Z w; out_def a 0Z; out_def a 1Z;
  match a with [] -> () | _ :: r -> size_up r; size_def r; out_def r 0Z; (match r with [] -> () | _ :: s -> size_up s; size_def s; (match s with [] -> () | _ :: m -> size_up m))
'''
PLACES = '(* {1 Places}'
def limit(a, b): return [(qs, a, b), (rp, a, b), (rf, a, b, 'all')]
def bound(a, b): return [(ls, f'in_ {a}', f'in_ {b}'), (rf, f'in__def {a}', f'in__def {b}'), (pr, f'in__def {a}', f'in__def {b}', 'all')]
N = '000_000_000_000_000Z'
TURN = '''let[@def] rec turned_on (l : outline option list) (m : outline option list) : outline option list = match l with [] -> m | o :: r -> turned_on r (o :: m)
let[@def] turned (l : outline option list) : outline option list = turned_on l []
let rec (turned_twice @ total) (l : outline option list) (m : outline option list) : {u : unit | turned_on (turned_on l m) [] === turned_on m l} =
  turned_on_def l m; turned_on_def m l; match l with [] -> () | o :: r -> let k = o :: m in turned_twice r k; turned_on_def k r
let (there_and_back @ total) (l : outline option list) : {u : unit | turned (turned l) === l} = turned_def l; turned_def (turned l); turned_twice l []; turned_on_def [] l
(* The words'''
il = 'in_shapes__In_laws'
CHANGES = {
 'nothing': [],
 'A01 a line that is no question gets 3': [(qs, 'Nothing -> Cell_spec.refuse 2Z', 'Nothing -> Cell_spec.refuse 3Z'), (ix, 'Nothing -> Cell_spec.refuse 2Z', 'Nothing -> Cell_spec.refuse 3Z'), (rp, 'alone a 2Z', 'alone a 3Z'), (rl, 'alone_is a 2Z', 'alone_is a 3Z'), (rl, 'refuse_def 2Z', 'refuse_def 3Z')],
 'A02 a line that is no question gets 2 and a 0': [(qs, 'Nothing -> Cell_spec.refuse 2Z', 'Nothing -> [ Some 2Z; Some 0Z ]'), (ix, 'Nothing -> Cell_spec.refuse 2Z', 'Nothing -> [ Some 2Z; Some 0Z ]'), (rp, 'alone a 2Z', 'size a = 2Z && gives a 0Z 2Z && gives a 1Z 0Z'),
   (rl, PLACES, PAIR + PLACES), (rl, 'alone_is a 2Z', 'pair_is a 2Z 0Z')],
 'A03 a refused question gets its number and a 0': [(qs, 'if why <> 0Z then Cell_spec.refuse why', 'if why <> 0Z then [ Some why; Some 0Z ]'), (ix, 'if why <> 0Z then Cell_spec.refuse why', 'if why <> 0Z then [ Some why; Some 0Z ]'),
   (rp, 'then alone a why', 'then size a = 2Z && gives a 0Z why && gives a 1Z 0Z'), (rl, PLACES, PAIR + PLACES), (rl, 'let why = why_refused q in alone_is a why;', 'let why = why_refused q in pair_is a why 0Z;')],
 'A04 a refused question gets its number and its figures': [(qs, 'if why <> 0Z then Cell_spec.refuse why else Some 0Z ::', 'Some why ::'), (ix, 'if why <> 0Z then Cell_spec.refuse why else Some 0Z ::', 'Some why ::'),
   (rp, 'if why <> 0Z then alone a why else gives a 0Z 0Z &&', 'gives a 0Z why &&'), (rl, 'if why <> 0Z then () else begin size_up a;', 'begin size_up a;'), (rl, 'value_told a 0Z 0Z (Q', 'value_told a 0Z why (Q'), (rl, 'if gives a 0Z 0Z then outlines_are', 'if gives a 0Z why then outlines_are')],
 'A05 an answer has one value more at its end': [(qs, 't option list = match l with [] -> [] | o :: r -> outline_out', 't option list = match l with [] -> [ Some 0Z ] | o :: r -> outline_out'), (ix, 'match l with [] -> [] | o :: r', 'match l with [] -> [ Some 0Z ] | o :: r'),
   (rp, '[] -> size a = i |', '[] -> gives a i 0Z && size a = i + 1Z |'), (rl, '  | [] -> place_told a i\n', '  | [] -> value_told a i 0Z []; if gives a i 0Z then place_told a (i + 1Z) else ()\n')],
 'A06 the number of the outlines stands in front of them': [(qs, 'else Some 0Z :: outlines_out', 'else Some 0Z :: Some (many q.lands) :: outlines_out'), (ix, 'else Some 0Z :: quick_outlines', 'else Some 0Z :: Some (many q.lands) :: quick_outlines'),
   (rp, 'gives a 0Z 0Z && outlines_told q.fill a 1Z', 'gives a 0Z 0Z && gives a 1Z (many q.lands) && outlines_told q.fill a 2Z'), (ap, 'q.Asked_form.fill 1Z', 'q.Asked_form.fill 2Z'), (al, 'told_in_list q.fill a 1Z', 'told_in_list q.fill a 2Z'),
   (rl, 'value_told a 0Z 0Z (Question_spec.outlines_out (Question_spec.fill_of q.fill) q.lands); if gives a 0Z 0Z then outlines_are q.fill a 1Z q.lands else ()',
        'let m = Question_spec.outlines_out (Question_spec.fill_of q.fill) q.lands in let n = many q.lands in value_told a 0Z 0Z (Some n :: m); if gives a 0Z 0Z then (value_told a 1Z n m; if gives a 1Z n then outlines_are q.fill a 2Z q.lands else ()) else ()')],
 'A07 each outline has one value more at its end': [(qs, 'None -> Some 1Z :: Some 0Z :: l', 'None -> Some 1Z :: Some 0Z :: Some 0Z :: l'), (qs, 'edges_out e l\nlet', 'edges_out e (Some 0Z :: l)\nlet'), (ix, 'None -> Some 1Z :: Some 0Z :: l', 'None -> Some 1Z :: Some 0Z :: Some 0Z :: l'), (ix, 'edges_out e l\n', 'edges_out e (Some 0Z :: l)\n'),
   (rp, '2Z + 8Z * length', '3Z + 8Z * length'), (rp, 'edges_from a (i + 2Z) l\n', 'edges_from a (i + 2Z) l && gives a (i + 2Z + 8Z * length l) 0Z\n'), (rl, 'Question_spec.edges_out_def l r; (match l', 'let s = Some 0Z :: r in Question_spec.edges_out_def l s; (match l'),
   (rl, 'let m = Question_spec.edges_out l r in\n', 'let m = Question_spec.edges_out l s in\n'), (al, 'then same_edges a (m + 2Z) b (n + 2Z) l (k - 2Z) else ()', 'then (gives_def a (m + 2Z + 8Z * length l) 0Z; gives_def b (n + 2Z + 8Z * length l) 0Z; if k = 2Z + 8Z * length l then () else same_edges a (m + 2Z) b (n + 2Z) l (k - 2Z)) else ()'), (rl, 'all_edges_told a (i + 2Z) l r else ()', '(all_edges_told a (i + 2Z) l s; if edges_from a (i + 2Z) l then value_told a (i + 2Z + 8Z * length l) 0Z r else ()) else ()')],
 'A08 the first word is 7': [(af, 'Word (Some 6Z)', 'Word (Some 7Z)'), (rd, 'if s = 6Z', 'if s = 7Z')],
 'A09 fill stands behind the number of the outlines': [(af, 'Word (Some q.fill) :: Word (Some (many q.lands))', 'Word (Some (many q.lands)) :: Word (Some q.fill)'), (rd, 'Word (Some s) :: Word (Some fill) :: Word (Some n) :: r', 'Word (Some s) :: Word (Some n) :: Word (Some fill) :: r')],
 'A10 the outlines of a line are read from the last to the first': [(af, '(* The words', TURN), (af, 'Word (Some (many q.lands)) :: put_lands q.lands []', 'Word (Some (many (turned q.lands))) :: put_lands (turned q.lands) []'), (rd, 'let q = { fill; lands = v } in ghost_ (asked_def q)', 'let q = { fill; lands = turned v } in ghost_ (there_and_back v; asked_def q)'),
   (rd, 'lands_read_back q.lands []', 'there_and_back q.lands; lands_read_back (turned q.lands) []')],
 'A11 a fill of -1 is taken, as side': [(qs, 'in_ 0Z q.fill 2Z', 'in_ (-1Z) q.fill 2Z'), (rp, 'if q.fill <> 0Z &&', 'if q.fill <> -1Z && q.fill <> 0Z &&'), (rl, 'in__def 0Z q.fill 2Z', 'in__def (-1Z) q.fill 2Z'), (rf, 'q.Asked_form.fill < 0Z', 'q.Asked_form.fill < -1Z')],
 'A12 up to 2,000,000 outlines': limit('1_000_000Z', '2_000_000Z'),
 'A13 up to 10,000,000 things': limit('100_000_000Z', '10_000_000Z'),
 'A13b any number of things': [(qs, ' && lands_size q.lands <= 100_000_000Z', ' && (lands_size q.lands <= 100_000_000Z || true)'), (rp, ' || 100_000_000Z < things_in q.lands', ' || (100_000_000Z < things_in q.lands && false)'), (rf, ' || 100_000_000Z < k.parts + k.rings + k.corners', ''), (rf, ' || 100_000_000Z < Rule_plain.things_in q.Asked_form.lands', '')],
 'A14 latitude from -61 degrees on': bound('(-60_' + N + ')', '(-61_' + N + ')') + [(rf, 'c.Area_spec.y < -60_' + N, 'c.Area_spec.y < -61_' + N)],
 'A15 longitude from -179 degrees on': bound('(-180_' + N + ')', '(-179_' + N + ')') + [(rf, 'c.Area_spec.x < -180_' + N, 'c.Area_spec.x < -179_' + N)],
 'A16 a question in which nothing but M stands is refused as Size': [(qs, 'else if not (many q.lands <= 1_000_000Z', 'else if lands_size q.lands < 1Z && 0Z < many q.lands then 12Z else if not (many q.lands <= 1_000_000Z'), (rp, 'else if 1_000_000Z < many', 'else if things_in q.lands < 1Z && 0Z < many q.lands then 12Z else if 1_000_000Z < many'),
   (rf, ': bool = let k = tally_of q in 1_000_000Z', ': bool = let k = tally_of q in (k.parts + k.rings + k.corners < 1Z && 0Z < k.outlines) || 1_000_000Z'), (rf, 'too_large q === (1_000_000Z', 'too_large q === ((Rule_plain.things_in q.Asked_form.lands < 1Z && 0Z < Land_spec.many q.Asked_form.lands) || 1_000_000Z')],
 'A23 with side a ring without area counts as one against the clock': [(ss, 'if 0Z < circling (ring_edges r)', 'if 0Z <= circling (ring_edges r)')],
 'A24 with side any sum but 0 is in': [(ss, 'Side -> 1Z <= side_sum o x y', 'Side -> side_sum o x y <> 0Z'), ('in_shapes__Cell_spec', 'Side -> 1Z <= s.sum', 'Side -> s.sum <> 0Z')],
 'A26 with round a hole that runs with the clock takes nothing away': [(ss, 'turns (ring_edges r) x y = 0Z && still rest', 'turns (ring_edges r) x y <= 0Z && still rest'), ('in_shapes__Cell_spec', 'w.r <> 0Z && turns_of all p w.r <> 0Z)', 'w.r <> 0Z && 0Z < turns_of all p w.r)'), (il, '(not (s <> 0Z && turns_of all p s <> 0Z) || hole_wound all l p)', '(not (s <> 0Z && 0Z < turns_of all p s) || hole_wound all l p)'), (il, '{s : t | s <> 0Z && turns_of all p s <> 0Z}', '{s : t | s <> 0Z && 0Z < turns_of all p s}'),
   (il, 'e.r <> 0Z && turns_of all p e.r <> 0Z then', 'e.r <> 0Z && 0Z < turns_of all p e.r then'), (il, 'turns_at (ring_edges h) w = 0Z && holes_still rest w', 'turns_at (ring_edges h) w <= 0Z && holes_still rest w'), (il, 'holes_still g w}) : {u : unit | turns_of_ring g r s w = 0Z}', 'holes_still g w}) : {u : unit | turns_of_ring g r s w <= 0Z}'),
   (il, '(ring_of_part o p 1Z k s w = 0Z) === (s <> 0Z)}', '(if s = 0Z then ring_of_part o p 1Z k s w <> 0Z else ring_of_part o p 1Z k s w <= 0Z)}'), (il, '{s : t | s <> 0Z && ring_of_part o p 1Z k s w <> 0Z}', '{s : t | s <> 0Z && 0Z < ring_of_part o p 1Z k s w}'),
   (il, '{s : t | r <= s && turns_of_ring g r s w <> 0Z}', '{s : t | r <= s && 0Z < turns_of_ring g r s w}'), (il, 'if turns_at (ring_edges h) w <> 0Z then begin ghost_ (turns_of_ring_def g r r w)', 'if 0Z < turns_at (ring_edges h) w then begin ghost_ (turns_of_ring_def g r r w)')],
 'A29 longitude and latitude are exchanged': [(qs, 'x = c.Area_spec.x; y = c.Area_spec.y }', 'x = c.Area_spec.y; y = c.Area_spec.x }'), (kl, '{ Area_spec.x = c.x; y = c.y }', '{ Area_spec.x = c.y; y = c.x }')],
 'A30 the first two rings of a part are exchanged': [(qs, 'let[@def] rec part_of (p : part) : In_shapes.Shape_spec.part = match p with [] -> [] | r :: s -> ring_of r :: part_of s',
     'let[@def] rec holes_of (p : part) : In_shapes.Shape_spec.part = match p with [] -> [] | r :: s -> ring_of r :: holes_of s\nlet[@def] part_of (p : part) : In_shapes.Shape_spec.part = match p with [] -> [] | r :: s -> (match s with [] -> [ ring_of r ] | h :: m -> ring_of h :: ring_of r :: holes_of m)'),
   (kl, 'let[@def] rec part_back (p : part) : Land_spec.part = match p with [] -> [] | r :: s -> ring_back r :: part_back s',
     'let[@def] rec holes_back (p : part) : Land_spec.part = match p with [] -> [] | r :: s -> ring_back r :: holes_back s\nlet[@def] part_back (p : part) : Land_spec.part = match p with [] -> [] | r :: s -> (match s with [] -> [ ring_back r ] | h :: m -> ring_back h :: ring_back r :: holes_back m)'),
   (kl, 'let rec (part_kept @ total) (p : Land_spec.part) : {u : unit | part_back (Question_spec.part_of p) === p} = Question_spec.part_of_def p; part_back_def (Question_spec.part_of p); match p with [] -> () | r :: s -> ring_kept r; part_kept s',
     'let rec (holes_kept @ total) (p : Land_spec.part) : {u : unit | holes_back (Question_spec.holes_of p) === p} = Question_spec.holes_of_def p; holes_back_def (Question_spec.holes_of p); match p with [] -> () | r :: s -> ring_kept r; holes_kept s\n'
     'let (part_kept @ total) (p : Land_spec.part) : {u : unit | part_back (Question_spec.part_of p) === p} = Question_spec.part_of_def p; part_back_def (Question_spec.part_of p); match p with [] -> () | r :: s -> ring_kept r; (match s with [] -> () | h :: m -> ring_kept h; holes_kept m)')],
 'A31 each longitude has the other sign': [(qs, 'x = c.Area_spec.x; y = c.Area_spec.y }', 'x = 0Z - c.Area_spec.x; y = c.Area_spec.y }'), (kl, '{ Area_spec.x = c.x; y = c.y }', '{ Area_spec.x = 0Z - c.x; y = c.y }')],
 'A42 the number of the edges is given twice too large': [(es, '_ :: rest -> 1Z + length rest', '_ :: rest -> 2Z + length rest'), (rp, '8Z * length', '4Z * length'), (rl, '8Z * length', '4Z * length', 'all'), (al, '8Z * length', '4Z * length', 'all')],
}
def module(x): return (x.split('__')[-1] if '__' in x else x).capitalize()
def needed(texts, changed):
    """The changed files and those that name one that is compiled again, in the order of the build."""
    again = []
    for x in ALL:
        t = texts.get(x) or text(x)
        if x in changed or any(re.search(rf'\b{module(y)}\b', t) for y in again): again.append(x)
    return again
def text(x): return (built / f'{x}.ml').read_text()
def compiled(d, files, *more):
    for x in files:
        m = ['-w', '-49', '-no-alias-deps', '-open', GROUP[x], '-o', f'{x}.cmx'] if x in GROUP else []
        r = subprocess.run([voxc, '-O3', '-w', '+228-222-226', '-warn-error', '+228', *more, *m, '-c', f'{x}.ml'], cwd=d, capture_output=True, text=True, timeout=1500)
        if r.returncode: at = max(r.stderr.find('Error'), 0); return x, ' '.join(re.findall(r'lines? (\d+)', r.stderr[:at])[-1:]), re.sub(r'\s+', ' ', r.stderr[at:])[:int(os.environ.get('LONG', 330))]
def one(name):
    changes = CHANGES[name]; d = built.parent / 'rev2' / re.sub(r'\W+', '_', name); shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True); texts = {}
    for f, a, b, *every in changes:
        t = texts.get(f, text(f)); n = t.count(a)
        if n != 1 and not (every and n): return f'{name}: {n} times in {f}: {a[:90]}'
        texts[f] = t.replace(a, b)
    for f in built.iterdir():
        if f.is_file() and f.suffix in ('.ml', '.mli', '.cmi', '.cmx', '.o') and f.stem not in ('contract', 'readers', 'premises', 'words', 'letters') or f.name in ('contract.ml', 'readers.ml', 'premises.ml', 'words.ml', 'letters.ml'): shutil.copy2(f, d)
    for f, t in texts.items(): (d / f'{f}.ml').write_text(t)
    again = needed(texts, [x for x in texts if x in ALL]); out = []
    for x in again:
        for end in ('cmi', 'cmx', 'o'): (d / f'{x}.{end}').unlink(missing_ok=True)
    r = compiled(d, again); out.append('the proofs fit' if r is None else f'INNER {r}')
    if r is None:
        for x in ('contract', 'readers', 'premises'):
            r = compiled(d, [x]); out.append(f'{x} takes it' if r is None else f'{x} REFUSES, line {r[1]}: {r[2]}')
        shutil.copy2(pathlib.Path(__file__).resolve().parent / 'more_readers.ml', d); r = compiled(d, ['more_readers']); out.append('more_readers takes it' if r is None else f'more_readers REFUSES, line {r[1]}: {r[2]}')
        for x in ('words', 'letters'):
            r = compiled(d, [x]); out.append(f'{x} takes it' if r is None else f'{x} refuses, line {r[1]}: {r[2][:90]}')
        shutil.copy2(built / 'run.ml', d); l = subprocess.run([voxc, '-O3', '-w', '-a', *[f'i{g[1:]}.cmx' for g in sorted(set(GROUP.values()))], *[f'{x}.cmx' for x in ALL[:ALL.index('text_laws')]], 'run.ml', '-o', 'repaired_outlines'], cwd=d, capture_output=True, text=True)
        if l.returncode: out.append('NOT LINKED ' + l.stderr[:300])
        else:
            if ASK.exists():
                subprocess.run([d / 'repaired_outlines', ASK, d / 'ask.out'], capture_output=True); g, w = (d / 'ask.out').read_text().splitlines(), ASK.with_suffix('.own').read_text().splitlines(); q = ASK.read_text().splitlines(); bad = [i for i in range(len(q)) if g[i:i + 1] != [w[i]]]
                k = min(bad, key=lambda i: (len(q[i]), i)) if bad else None; out.append(f'{len(bad)} of {len(q)} answers differ' + (f': "{q[k]}" gives "{g[k][:150]}", right is "{w[k][:150]}"' if bad else ''))
            t = subprocess.run([sys.executable, '-I', '-B', here / 'examples.py', d, '0'], capture_output=True, text=True); out.append('examples.py: ' + (t.stdout.splitlines() or [t.stderr[-200:]])[-1])
    if 'KEEP' not in os.environ: shutil.rmtree(d)
    return f'{name}\n    ' + '\n    '.join(out)
ASK = pathlib.Path(__file__).resolve().parent / 'ask.in'
if __name__ == '__main__':
    l = [n for n in CHANGES if not sys.argv[2:] or any(n.startswith(a) for a in sys.argv[2:])]
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get('JOBS', 5))) as p:
        for r in p.map(one, l): print(r, flush=True)

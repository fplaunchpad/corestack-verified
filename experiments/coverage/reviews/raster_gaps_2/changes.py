"""36 changes of native/raster_gaps. changes.py COPY WORK [NUMBER ...]: COPY is a copy of the repository where build.sh has passed, WORK a new folder.
D: the definition alone. S: the second statement alone. A: everywhere alike. For A the definition and model.py are changed and examples.py runs; `whole`
in alike.py goes on for those that it accepts. A file that the solver gave up is put on trust, and the next ones are looked at."""
import pathlib, re, shutil, subprocess, sys
G, Q, R = 'gaps_spec.ml', 'question_spec.ml', 'rule_plain.ml'; M = 'model.py'
QUARTERS = 'p1 = nearest_in q.tie far i ul; p2 = nearest_in q.tie far i ll; p3 = nearest_in q.tie far i r.ur; p4 = nearest_in q.tie far i r.lr'
def quarters(**k): return ' ; '.join(f'{p} = ' + k.get(p, f'nearest_in q.tie far i {s}') for p, s in (('p1', 'ul'), ('p2', 'll'), ('p3', 'r.ur'), ('p4', 'r.lr')))
C = {
 'D1': ('the search ends at an equal distance', [(G, 'if p.n < s then p else', 'if p.n <= s then p else')]),
 'D2': ('the search starts with the square of the reach', [(G, '{ n = far + 1Z; top = 0Z; many = 0Z } in', '{ n = far; top = 0Z; many = 0Z } in')]),
 'D3': ('the upper end of the search is not one more', [(G, 'size_of f.p4.top) + 1Z', 'size_of f.p4.top)')]),
 'D4': ('the own column counts as right too, as in GDAL, in every column', [(G, QUARTERS, quarters(p3='nearest_in q.tie far i (push i j u r.ur)', p4='nearest_in q.tie far i (push i j d r.lr)'))]),
 'D5': ('the own column counts as right too, only in the last column, as in GDAL', [(G, QUARTERS, quarters(p3='nearest_in q.tie far i (if i + 1Z = q.wide then push i j u r.ur else r.ur)', p4='nearest_in q.tie far i (if i + 1Z = q.wide then push i j d r.lr else r.lr)'))]),
 'D6': ('only the nearest column with a cell is kept', [(G, 'if deep <= e.deep then drop deep r else pile', 'drop deep r')]),
 'D7': ('the own row is not passed on the way down', [(G, 'over_row q far j 0Z g.row up r.below', 'over_row q far j 0Z g.row seen r.below')]),
 'D8': ('the mark forgets the lower right', [(G, '&& f.p3.many = 0Z && f.p4.many = 0Z', '&& f.p3.many = 0Z')]),
 'D9': ('size is the root of the diagonal', [(G, 'in r * r\n', 'in if (match q.reach with Some _ -> false | None -> true) then q.wide * q.wide + q.high * q.high else r * r\n')]),
 'D10': ('the search stops two before the end', [(G, 'if hi <= lo + 1Z then lo', 'if hi <= lo + 2Z then lo')]),
 'D11': ('Value is asked before Low', [(Q, 'else if is_wide q.low then 13Z\n  else if some_wide l then 14Z', 'else if some_wide l then 14Z\n  else if is_wide q.low then 13Z')]),
 'D12': ('the value of a tie by row is the first one when it is at the reach', [(G, 'else if tie = 1Z then p else { n = d; top = v; many = 1Z })', 'else if tie = 1Z || p.many = 2Z then p else { n = d; top = v; many = 1Z + (if d = 25Z then 1Z else 0Z) })')]),
 'S1': ('n is looked for below the square of the reach only', [(R, 'nearest_from l i j q 1Z (reach l * reach l)', 'nearest_from l i j q 1Z (reach l * reach l - 1Z)')]),
 'S2': ('column and row change places', [(R, 'else if number_at l 2Z = 1Z then', 'else if number_at l 2Z = 2Z then')]),
 'S3': ('a number that is reached is enough', [(R, 'Root_plain.is_largest (number_at', 'Root_plain.reaches (number_at')]),
 'S4': ('the first row is not looked at', [(R, '&& rows_right l a 0Z', '&& rows_right l a 1Z')]),
 'S5': ('the length is not asked for', [(R, 'size a = 1Z + 2Z * (wide l * high l) && ', '')]),
 'S6': ('the first cell may be out of range', [(R, 'bad_value l 7Z (amount l)', 'bad_value l 8Z (amount l)')]),
 'S7': ('Reach comes before Size', [(R, 'else if bad_size l then alone a 11Z\n  else if bad_reach l then alone a 12Z', 'else if bad_reach l then alone a 12Z\n  else if bad_size l then alone a 11Z')]),
 'S8': ('a gap may have any mark but 0 with a number', [(R, 'else is_just m 1Z && ', 'else not (is_just m 0Z) && ')]),
 'S9': ('a mark 2 may have a number', [(R, 'is_just m 2Z && (match v with Some _ -> false | None -> true)', 'is_just m 2Z')]),
 'S10': ('an empty quarter has the distance 0', [(R, 'in if n = 0Z then 1Z else n', 'in n')]),
 'S11': ('size is the number of columns', [(R, 'else if high l <= wide l then wide l else high l', 'else wide l')]),
 'S12': ('the count of a tie is always 1', [(R, 'if n = 0Z then 0Z else count l i j q n (chosen l i j q n)', 'if n = 0Z then 0Z else 1Z')]),
 'A1': ('the mean of a tie is rounded to a tenth', [(G, 'let p = search tie i pile { n = far + 1Z; top = 0Z; many = 0Z } in', 'let p = search tie i pile { n = far + 1Z; top = 0Z; many = 0Z } in let p = if p.many <= 1Z then p else { p with top = Cell_spec.nearest (10Z * p.top) p.many; many = 10Z } in'),
        (M, 'F(sum(q[3] for q in same), len(same))', 'F(math.floor(F(10 * sum(q[3] for q in same), len(same)) + F(1, 2)), 10)')]),
 'A2': ('lower left has no reach', [(G, QUARTERS, quarters(p2='nearest_in q.tie 100_000_000Z i ll')), (M, 'if n > reach ** 2: continue', 'if n > (10 ** 4 if left and not upper else reach) ** 2: continue')]),
 'A3': ('lower right has no reach', [(G, QUARTERS, quarters(p4='nearest_in q.tie 100_000_000Z i r.lr')), (M, 'if n > reach ** 2: continue', 'if n > (10 ** 4 if not left and not upper else reach) ** 2: continue')]),
 'A4': ('a mean takes at most the four nearest columns of a tie', [(G, 'if tie = 0Z then { n = d; top', 'if tie = 0Z && p.many = 4Z then p else if tie = 0Z then { n = d; top'), (M, 'same = [q for q in quarter if q[0] == n]', 'same = sorted((q for q in quarter if q[0] == n), key=lambda q: q[1])[:4]')]),
 'A5': ('in reach means that the root, rounded down, is', [(G, 'in r * r\n', 'in r * r + 2Z * r\n'), (M, 'if n > reach ** 2', 'if math.isqrt(n) > reach')]),
 'A6': ('upper right has no reach by rows, only by columns', [(G, QUARTERS, quarters(p3='nearest_in q.tie (far + q.high * q.high) i r.ur')), (M, 'if n > reach ** 2: continue', 'if n > reach ** 2 + (high ** 2 if upper and not left else 0): continue')]),
 'A7': ('size is the smaller of W and H plus 1, at most the larger', [(G, '| None -> if q.wide < q.high then q.high else q.wide in', '| None -> (let s = if q.wide < q.high then q.wide else q.high in let t = if q.wide < q.high then q.high else q.wide in if s = 1Z || t <= s + 1Z then t else s + 1Z) in'), (M, 'if reach is None: reach = max(wide, high)', 'if reach is None: reach = max(wide, high) if min(wide, high) == 1 else min(max(wide, high), min(wide, high) + 1)')]),
 'A8': ('a gap without a value is 0', [(G, 'if all_empty f then None else', 'if all_empty f then Some 0Z else'), (M, 'if parts else [None, 2]', 'if parts else [0, 2]')]),
 'A9': ('a valid cell must be above low', [(G, 'if low <= v then Some v', 'if low < v then Some v'), (M, 'v >= low]', 'v > low]')]),
 'A10': ('a value below 0 is 0 when low is not below 0 (no mistake: it never is)', [(G, 'else Some (filled q.a q.b f)', 'else Some (let k = filled q.a q.b f in if k < 0Z && 0Z <= q.low then 0Z else k)'), (M, '[nearest(parts, F(a, b)), 1]', '[max(nearest(parts, F(a, b)), 0) if low >= 0 else nearest(parts, F(a, b)), 1]')]),
 'A11': ('column takes the furthest column in the lower quarters', [(G, QUARTERS, quarters(p2='nearest_in (if q.tie = 1Z then 2Z else q.tie) far i ll', p4='nearest_in (if q.tie = 1Z then 2Z else q.tie) far i r.lr')), (M, "key=lambda q: q[tie])[3]", "key=lambda q: q[tie if upper else 2])[3]")]),
 'A12': ('own row counts as lower for the right side', [(G, 'let r = over_row q far j (i + 1Z) row up down ul ll later in', 'let r = over_row q far j (i + 1Z) row up down ul ll later in let same = match u with Some u -> u.y = j | None -> false in'), (G, 'ur = push i j u r.ur; lr = push i j d r.lr; told', 'ur = (if same then r.ur else push i j u r.ur); lr = (if same then push i j u r.lr else push i j d r.lr); told'), (M, "if (x <= i) == left and (y <= j) == upper]", "if (x <= i) == left and (y <= j if left else y < j) == upper]")]),
}
KEEP = ('spec', 'program', 'root_plain')
def write(copy, work, changes, extra=()):
    """The changed texts. Each old text has to be there once."""
    for f, a, b in changes:
        t = work/f
        if not t.exists() or f == M and not (work/'.m').exists(): shutil.copy(copy/'native/raster_gaps'/f, t)
        if f == M: (work/'.m').touch()
        s = t.read_text()
        if a != b: assert s.count(a) == 1, (f, a, s.count(a)); t.write_text(s.replace(a, b))
def compiled(copy, work, m, trust=False):
    own = '/' not in m or m.startswith('watershed_texts/'); w = ['-w', '+228-222', '-warn-error', '+228'] if own and not trust else ['-w', '-222-228']
    if trust: w += ['-smt-assume-verified']
    p = subprocess.run([copy/'native/areas/voxc', '-O3', *w, '-c', m.split('/')[-1]+'.ml'], cwd=work, capture_output=True, text=True); return p.returncode, p.stdout+p.stderr
def order(copy): return (copy/'native/raster_gaps/order.txt').read_text().split()
def sort(text): return 'gave up' if re.search(r'returned unknown|canceled|resource limit|timed out|timeout', text) and not re.search('counterexample|counter-example', text, re.I) else 'refused'
def through(copy, work, files, stop=None):
    """Compiles from the first changed file on. Returns what each file that failed said."""
    all_ = order(copy); first = min(all_.index(f[:-3]) for f in files if f.endswith('.ml')); said = []
    for m in all_[first:]:
        if m == stop: break
        code, text = compiled(copy, work, m)
        if code:
            kind = sort(text); said.append((m, kind, ' '.join(text.split())))
            if kind == 'refused': return said
            if compiled(copy, work, m, True)[0]: said.append((m, 'does not compile on trust', '')); return said
    if not stop:
        for m in ('contract', 'words', 'letters', 'premises'):
            code, text = compiled(copy, work, m)
            if code: said.append((m, sort(text), ' '.join(text.split()))); return said
    return said
def linked(copy, work):
    cmx = [];
    for m in order(copy):
        if m == 'watershed_texts/plain': break
        cmx.append(m.split('/')[-1]+'.cmx')
    subprocess.run([copy/'native/areas/voxc', '-O3', '-w', '-222-228', *cmx, 'run.ml', '-o', 'changed'], cwd=work, check=True, capture_output=True)
def new(copy, work):
    shutil.rmtree(work, ignore_errors=True); shutil.copytree(copy/'native/build/raster_gaps', work)
if __name__ == '__main__':
    copy, top = (pathlib.Path(a).resolve() for a in sys.argv[1:3])
    for k in sys.argv[3:] or C:
        what, changes = C[k]; work = top/k; new(copy, work); write(copy, work, changes); files = {f for f, *_ in changes}
        if k[0] != 'A': said = through(copy, work, files)
        if k[0] in 'DA':
            for m in order(copy)[order(copy).index('root_plain'):]:
                if m == 'watershed_texts/plain': break
                assert compiled(copy, work, m, True)[0] == 0, m
            linked(copy, work)
        if k[0] == 'A':
            shutil.copy(copy/'native/raster_gaps/examples.py', work); p = subprocess.run([sys.executable, '-B', 'examples.py', './changed'], cwd=work, capture_output=True, text=True); said = [('examples.py', 'refused' if p.returncode else 'ACCEPTED', ' '.join((p.stdout+p.stderr).split()))]
        print(k, '|', what, '|', *(f'{m}: {kind}: {("counterexample: " if "counterexample" in t else "NO COUNTEREXAMPLE: ")+t[:260] if k[0] != "A" else t[:200]+" ... "+t[-200:]}' for m, kind, t in said), '' if said else 'NOTHING REFUSES', flush=True)
        if k[0] in 'DA': shutil.copy(work/'changed', top/f'{k}.bin')
        shutil.rmtree(work)

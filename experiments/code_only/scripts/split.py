"""split.py TREE CONTRACTS PROOF: which functions of a proof are specification and which are program code, by rule.

 statement   what the types of the theorems written out by build.sh name, and what these names say in turn: a [@def] function by its whole text, a type by its text.
 running     what is reached from run.ml (and job.ml), with [ghost_ (...)], types and attributes left out.
 code        running and not statement."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent)); import ml
PACKS = {'Areas': 'areas/zone areas/laws areas/kernel', 'Plant': 'suitability/spec suitability/products suitability/near_laws suitability/near completions/distances completions/to_target completions/to_feature',
 'Forest': ' '.join(f'deforestation/{x}' for x in 'risk_spec spreading lines threshold classes tables stage risk laws meaning plain says'.split()) + ' completions/density',
 'Relief': ' '.join(f'landforms/{x}' for x in 'filled landforms_spec ring measure limits landforms'.split()) + ' completions/position_index'}
COMPLETIONS = [(None, f) for f in 'library/values library/rounding library/fill library/by_key library/levels library/shares completions/helpers'.split()] + [('Areas', f) for f in PACKS['Areas'].split()] \
 + [(None, f) for f in 'completions/two_codes completions/trees completions/single drought/drought_spec drought/drought_kernel completions/sown_percent runoff/arith runoff/day runoff/spec runoff/laws runoff/kernel runoff/table balance/balance_spec join/join_spec join/join_laws join/join_kernel completions/curve_number'.split()] \
 + [(p, f) for p in ('Plant', 'Forest', 'Relief') for f in PACKS[p].split()] + [(None, 'completions/told')]
def files(tree, proof):
    if proof == 'completions': return COMPLETIONS
    return [(None, f if '/' in f else f'{proof}/{f}') for f in (tree / 'native' / proof / 'order.txt').read_text().split() if not f.startswith('vox/')]
RUN = {'completions': ['completions/job', 'completions/run']}
cap = lambda s: s[0].upper() + s[1:]
class Unit:
    def __init__(self, pack, path, text): self.pack, self.path, self.text, self.name = pack, path, text, cap(path.split('/')[-1]); self.items = ml.items(text)
class Proof:
    def __init__(self, tree, contracts, proof):
        tree = pathlib.Path(tree); self.units = [Unit(p, f, (tree / 'native' / f'{f}.ml').read_text()) for p, f in files(tree, proof)]
        self.runs = [Unit(None, f, (tree / 'native' / f'{f}.ml').read_text()) for f in RUN.get(proof, [f'{proof}/run'])]
        self.says = [Unit(None, f.stem, f.read_text()) for f in sorted((pathlib.Path(contracts) / proof).glob('*.ml'))]
        self.where = {}
        for u in [*self.units, *self.runs]:
            for i in u.items:
                if i.kind in ('let', 'type', 'exception'): self.where.setdefault((u.pack, u.name), {}).setdefault(i.name, []).append((u, i))
        self.statement = self.reach([(u, i, True) for u in self.says for i in u.items if i.kind == 'let'] + [(u, i, True) for u in self.says for i in u.items if i.kind == 'type'], True)
        self.running = self.reach([(u, i, False) for u in self.runs for i in u.items if i.kind == 'let'], False)
    def module(self, unit, path):
        """A path of modules, as written in a file: the unit that it names, and what is left of the path."""
        for i in unit.items:
            if i.kind == 'alias' and i.name == path[0]: path = [*i.target.split('.'), *path[1:]]; break
        if path[0] in PACKS and any(u.pack == path[0] for u in self.units): return (path[0], path[1]) if len(path) > 1 else (path[0], None)
        for pack in (unit.pack, None):
            if (pack, path[0]) in self.where: return (pack, path[0])
        return None
    def names(self, unit, item, tokens):
        """The items that these words name."""
        out = []; w = tokens
        opened = [o.name.split('.') for o in unit.items if o.kind == 'open' and o.words[0].a < item.words[0].a and (o.inside == item.inside[:len(o.inside)])]
        k = 0
        while k < len(w):
            if w[k].k != 'id': k += 1; continue
            path = [w[k].s]; field = k and w[k - 1].s in ('.', '#') ; k += 1
            while path[-1][0].isupper() and k + 1 < len(w) and w[k].s == '.' and w[k + 1].k == 'id': path.append(w[k + 1].s); k += 2
            if field: continue
            name = path[-1]; hits = []
            ends = [name] + ([name[:-4]] if name.endswith('_def') else [])
            if len(path) > 1 and not name[0].isupper():
                m = self.module(unit, path[:-1])
                if m is None:   # an alias of a pack that is open
                    for o in opened:
                        if o[0] in PACKS and (o[0], path[0]) in self.where: m = (o[0], path[0])
                if m and m[1] is None: m = None
                if m and m in self.where: hits = [h for n in ends for h in self.where[m].get(n, [])]
                elif m is None and any(i.name == path[0] and i.kind == 'module' for i in unit.items): hits = [h for n in ends for h in self.where.get((unit.pack, unit.name), {}).get(n, []) if path[0] in h[1].inside]
            elif len(path) == 1:
                own = [h for n in ends for h in self.where.get((unit.pack, unit.name), {}).get(n, []) if h[1].words[0].a <= item.words[0].a and h[0] is unit]
                if own: hits = own[-1:]
                else:
                    for o in reversed(opened):
                        m = self.module(unit, o)
                        if m and m[1] is None: continue
                        if m is None:
                            for q in opened:
                                if q[0] in PACKS and (q[0], o[0]) in self.where: m = (q[0], o[0])
                        got = [h for n in ends for h in self.where.get(m, {}).get(n, [])] if m else []
                        if got: hits = got; break
            out += hits
        return out
    def reach(self, start, says):
        seen = {}; todo = []
        def add(u, i, tokens):
            for v, j in self.names(u, i, tokens):
                if id(j) not in seen: seen[id(j)] = (v, j); todo.append((v, j))
        if says:
            for u, i, _ in start: add(u, i, i.head if i.kind == 'let' and '[@def' not in i.attrs else i.words)
        else:
            for u, i, _ in start: add(u, i, running_words(i))
        while todo:
            u, i = todo.pop()
            if says: add(u, i, i.words if i.kind != 'let' or '[@def' in i.attrs else i.head)
            elif i.kind == 'let': add(u, i, running_words(i))
        return seen
    def code(self):
        out = []
        for u in self.units:
            for i in u.items:
                if i.kind == 'let' and id(i) in self.running and id(i) not in self.statement: out.append((u, i))
        return out
def running_words(i):
    """The words of a body that run: without ghosts, types and attributes."""
    try: t = ml.tree(i.body)
    except (SyntaxError, IndexError): return i.body
    keep = set()
    def go(n):
        if n.kind == 'ghost': return
        if n.kind in ('id', 'sign'): keep.update(range(n.a, n.b))
        if n.kind == 'field' : pass
        for k in n.kids: go(k)
    go(t); out = []; last = None
    for k in sorted(keep):
        if last is not None and k != last + 1: out.append(ml.T('op', ';', 0, 0))
        out.append(i.body[k]); last = k
    return out
if __name__ == '__main__':
    p = Proof(*sys.argv[1:4]); code = {id(i) for _, i in p.code()}
    for u in p.units:
        l = [i for i in u.items if i.kind == 'let']; c = [i.name for i in l if id(i) in code]; s = [i.name for i in l if id(i) in p.statement]; r = [i.name for i in l if id(i) in p.running]
        if r or c: print(f'{u.path}: {len(l)} functions, {len(s)} statement, {len(r)} running, {len(c)} code\n    code: {" ".join(c)}\n    running and statement: {" ".join(i.name for i in l if id(i) in p.running and id(i) in p.statement)}')

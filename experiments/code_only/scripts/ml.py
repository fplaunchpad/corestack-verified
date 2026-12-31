"""A small reader of the OCaml with Vox that the proofs are written in: words, items of a file, and the tree of an expression with its places in the text.
It leaves out what is no program code: [ghost_ (...)], refinement types {x : t | ...}, annotations, attributes and comments."""
import re, sys
sys.setrecursionlimit(20000)
WORD = re.compile(r"""(?P<sp>\s+)|(?P<str>"(?:[^"\\]|\\.)*"|\{\|.*?\|\})|(?P<chr>'(?:[^'\\]|\\[^x0-9]|\\x..|\\\d\d\d)')|(?P<num>\d[\d_]*(?:\.[\d_]*)?[A-Za-z]?)|(?P<id>[A-Za-z_][A-Za-z0-9_']*)|(?P<tv>'[a-z_][a-z0-9_]*)
|(?P<br>\#\{|\[@@@|\[@@|\[@|\[:|:\]|\[\||\|\]|[()\[\]{}])|(?P<op>;;|::|:=|:>|[!$%&*+\-./<=>@^|~?\#:]+|[,;])""", re.X | re.S)
KEY = set('let in if then else match with fun function begin end try when rec and of type open module struct sig exception do done while for to'.split())
class T:
    __slots__ = ('k', 's', 'a', 'b')
    def __init__(self, k, s, a, b): self.k, self.s, self.a, self.b = k, s, a, b
    def __repr__(self): return f'{self.s}@{self.a}'
def words(text):
    out, i = [], 0
    while i < len(text):
        if text.startswith('(*', i) and not text.startswith('(*)', i):
            d, j = 1, i + 2
            while d:
                if text.startswith('(*', j): d += 1; j += 2
                elif text.startswith('*)', j): d -= 1; j += 2
                else: j += 1
            i = j; continue
        m = WORD.match(text, i)
        if not m: raise SyntaxError(f'{text[i:i+30]!r}')
        k, s = m.lastgroup, m.group()
        if k == 'op':   # signs that stand together and are two words here
            for two in ('::', ':=', ':>'):
                if s.startswith(two) and s != two and not two == ':>' : s = two; break
            if s[0] == ':' and s not in ('::', ':=', ':>'): s = ':'
            if s[0] == '|' and s not in ('||', '|>') : s = '|'
            if len(s) > 1 and s[0] == '.' : s = '.'
        if k == 'id' and s in KEY: k = 'key'
        if k != 'sp': out.append(T(k, s, i, i + len(s)))
        i += len(s)
    return out
OPEN = {'(': ')', '[': ']', '{': '}', '#{': '}', '[@': ']', '[@@': ']', '[@@@': ']', '[:': ':]', '[|': '|]'}
def close(w, i):
    """The place of the bracket that closes the one at i."""
    d = 0
    for j in range(i, len(w)):
        if w[j].k == 'br':
            if w[j].s in OPEN: d += 1
            else:
                d -= 1
                if d == 0: return j
    raise SyntaxError(f'open bracket at {w[i].a}')
def to_end(w, i):
    "The place of the [end] of the [begin] or [struct] at i."
    d = 0
    for j in range(i, len(w)):
        if w[j].k == 'key' and w[j].s in ('begin', 'struct', 'sig'): d += 1
        elif w[j].k == 'key' and w[j].s == 'end':
            d -= 1
            if d == 0: return j
    raise SyntaxError('begin')

class Item:
    """kind: let, type, open, module. head: words from the start to the [=] of a let; body: words behind it."""
    def __init__(self, **k): self.__dict__.update(k)
def items(text, w=None, inside=()):
    w = words(text) if w is None else w; out = []; i = 0
    starts = []
    d = 0; j = 0
    col = lambda t: t.a - (text.rfind('\n', 0, t.a) + 1)
    base = None
    while j < len(w):
        t = w[j]
        if t.k == 'br' and t.s in OPEN: j = close(w, j) + 1; continue
        if t.k == 'key' and t.s in ('begin', 'struct', 'sig') and starts: j = to_end(w, j) + 1; continue
        if t.k == 'key' and t.s in ('let', 'type', 'open', 'module', 'exception', 'and') or t.k == 'id' and t.s == 'external':
            if base is None: base = col(t)
            if col(t) == base: starts.append(j)
        j += 1
    starts.append(len(w))
    for s, e in zip(starts, starts[1:]):
        v = w[s:e]; kind = v[0].s
        if kind == 'and': kind = out[-1].kind
        if kind == 'module' and any(t.s == 'struct' for t in v[:6]):
            p = next(n for n, t in enumerate(v) if t.s == 'struct'); q = to_end(v, p)
            out.append(Item(kind='module', name=v[1].s, words=v[:2], inside=inside, attrs=''))
            out += items(text, v[p + 1:q], (*inside, v[1].s)); continue
        if kind == 'module': out.append(Item(kind='alias', name=v[1].s, target=''.join(t.s for t in v[3:]), words=v, inside=inside, attrs='')); continue
        if kind == 'open': out.append(Item(kind='open', name=''.join(t.s for t in v[1:]), words=v, inside=inside, attrs='')); continue
        if kind != 'let': out.append(Item(kind=kind, name=next((t.s for t in v[1:] if t.k == 'id' and t.s not in ('nonrec',)), '?'), words=v, inside=inside, attrs='')); continue
        n = 1; attrs = ''; rec = False
        while v[n].s in ('[@', 'rec'):
            if v[n].s == 'rec': rec = True; n += 1
            else: q = close(v, n); attrs += ''.join(t.s for t in v[n:q + 1]); n = q + 1
        name = v[n + 1].s if v[n].s == '(' else v[n].s
        eq = n
        while v[eq].s != '=': eq = close(v, eq) + 1 if v[eq].k == 'br' and v[eq].s in OPEN else eq + 1
        end = len(v); q = eq
        while q < len(v):  # [@@decreases ...] behind the body
            if v[q].s == '[@@': end = q; break
            q = close(v, q) + 1 if v[q].k == 'br' and v[q].s in OPEN else q + 1
        out.append(Item(kind='let', name=name, rec=rec, attrs=attrs, head=v[:eq], body=v[eq + 1:end], words=v, params=params(v[n:eq]), inside=inside))
    return out
def params(h):
    "The names in front of the [=], each with whether it is a ghost. None when a parameter has no name of its own."
    i = close(h, 0) + 1 if h[0].s == '(' else 1; out = []
    while i < len(h) and h[i].s != ':':
        if h[i].k == 'id': out.append((h[i].s, False)); i += 1
        elif h[i].s == '(':
            q = close(h, i)
            out.append((h[i + 1].s if h[i + 1].k == 'id' else None, any(h[z].s == '@' and h[z + 1].s == 'ghost' for z in range(i, q))) if h[i + 1].s != ')' else ('()', False)); i = q + 1
        else: return None
    return out

# {1 Expressions}
class N:
    """kind and place: words a to b (b not included). kids are nodes."""
    __slots__ = ('kind', 'a', 'b', 'kids', 'x')
    def __init__(self, kind, a, b, kids=(), x=None): self.kind, self.a, self.b, self.kids, self.x = kind, a, b, list(kids), x
    def walk(self):
        yield self
        for k in self.kids: yield from k.walk()
LEVEL = [(';',), (':=', '<-'), ('||',), ('&&',), None, ('::',), None, None]
def level(s):
    if s == ';': return 0
    if s == ',': return 1
    if s in (':=', '<-'): return 2
    if s == '||': return 3
    if s == '&&': return 4
    if s[0] in '@^': return 6
    if s == '::': return 7
    if s[0] in '=<>|&$' or s in ('!=',): return 5
    if s[0] in '+-': return 8
    if s[0] in '*/%' : return 9
    return None
class P:
    def __init__(self, w): self.w, self.i = w, 0
    def s(self, d=0): return self.w[self.i + d].s if self.i + d < len(self.w) else None
    def key(self): return self.i < len(self.w) and self.w[self.i].k == 'key'
    def need(self, s):
        if self.s() != s: raise SyntaxError(f'{s} wanted at {self.w[self.i:self.i+8]}')
        self.i += 1
    def seq(self): return self.expr(0)
    def expr(self, low):
        left = self.unary()
        while self.i < len(self.w):
            t = self.w[self.i]
            if t.s == '[@': self.i = close(self.w, self.i) + 1; left.b = left.b; continue
            if t.k != 'op' or t.s in ('|', ':', '->', '.', ':>') : break
            if t.s == '->' : break
            l = level(t.s)
            if l is None or l < low: break
            at = self.i; self.i += 1
            if t.s == ';' and (self.i >= len(self.w) or self.s() in ('end', ')', ']', '}')): break
            right = self.expr(l if t.s in ('::', ';', '||', '&&') or t.s[0] in '@^' else l + 1)
            left = N('tuple' if t.s == ',' else 'op', left.a, right.b, [left, right], (t.s, at))
        return left
    def unary(self):
        i = self.i; t = self.w[i]
        if t.k == 'key':
            if t.s == 'let':
                self.i += 1; rec = False; kids = []; names = []
                while True:
                    while self.s() in ('rec', '[@'):
                        if self.s() == 'rec': rec = True; self.i += 1
                        else: self.i = close(self.w, self.i) + 1
                    h = self.i
                    while self.s() != '=': self.i = close(self.w, self.i) + 1 if self.w[self.i].k == 'br' else self.i + 1
                    head = self.w[h:self.i]; self.i += 1; kids.append(self.seq()); names.append(head)
                    if self.s() == 'and': self.i += 1; continue
                    break
                self.need('in'); kids.append(self.seq()); return N('let', i, kids[-1].b, kids, (names, rec))
            if t.s == 'if':
                self.i += 1; c = self.expr(0); self.need('then'); a = self.expr(1); kids = [c, a]
                if self.s() == 'else': self.i += 1; kids.append(self.expr(1))
                return N('if', i, kids[-1].b, kids)
            if t.s in ('match', 'try'):
                self.i += 1; kids = [self.seq()]; self.need('with'); self.arms(kids); return N(t.s, i, self.i, kids)
            if t.s == 'function': self.i += 1; kids = [N('none', i, i)]; self.arms(kids); return N('match', i, self.i, kids)
            if t.s == 'fun':
                while self.s() != '->': self.i = close(self.w, self.i) + 1 if self.w[self.i].k == 'br' else self.i + 1
                self.i += 1; b = self.seq(); return N('fun', i, b.b, [b])
            if t.s == 'begin': return self.app()
            if t.s == 'while':
                self.i += 1; c = self.expr(0); self.need('do'); b = self.seq(); self.need('done'); return N('while', i, self.i, [c, b])
            raise SyntaxError(f'{self.w[i:i+6]}')
        if t.s in ('-', '-.', '+'):
            self.i += 1; a = self.app(); return N('neg', i, a.b, [a])
        return self.app()
    def arms(self, kids):
        if self.s() == '|': self.i += 1
        while True:
            h = self.i; guard = None
            while self.s() != '->':
                if self.key() and self.s() == 'when': self.i += 1; guard = self.expr(0); break
                self.i = close(self.w, self.i) + 1 if self.w[self.i].k == 'br' else self.i + 1
            self.need('->'); b = self.seq(); kids.append(N('arm', h, b.b, ([guard] if guard else []) + [b], h))
            if self.s() == '|': self.i += 1; continue
            return
    def app(self):
        i = self.i; parts = [self.atom()]
        while self.i < len(self.w):
            t = self.w[self.i]
            if t.k in ('num', 'str', 'chr') or t.k == 'id' or t.k == 'br' and t.s in ('(', '[', '{', '#{', '[:', '[|') or t.k == 'key' and t.s == 'begin' or t.k == 'op' and t.s in ('!', '~', '?'):
                if t.s == '~':  # a named argument
                    self.i += 1
                    if self.s(1) == ':': self.i += 2
                parts.append(self.atom())
            else: break
        if len(parts) == 1: return parts[0]
        return N('app', i, self.i, parts)
    def atom(self):
        i = self.i; t = self.w[i]
        if t.s == '!': self.i += 1; a = self.atom(); return N('deref', i, self.i, [a])
        if t.k in ('num', 'str', 'chr'): self.i += 1; n = N(t.k, i, self.i); return self.fields(n)
        if t.k == 'id':
            if t.s in ('ghost_', 'local_', 'exclave_', 'stack_', 'borrow_', 'assert'):
                self.i += 1
                if t.s == 'ghost_':
                    if self.w[self.i].k == 'br': self.i = close(self.w, self.i) + 1
                    elif self.s() == 'begin': self.i = to_end(self.w, self.i) + 1
                    else: self.atom()
                    return N('ghost', i, self.i)
                a = self.atom(); return N('mark', i, self.i, [a])
            self.i += 1
            while self.s() == '.' and t.s[0].isupper():
                if self.s(1) == '(':
                    if self.w[self.i + 2].k == 'op' and self.s(3) == ')': self.i += 4; return N('sign', i, self.i, [], self.i - 2)
                    self.i += 1; q = close(self.w, self.i); p = P(self.w[:q]); p.i = self.i + 1; a = p.seq(); self.i = q + 1; return N('open', i, self.i, [a])
                if self.s(1) in ('{', '[', '[:') : self.i += 1; a = self.atom(); return N('open', i, self.i, [a])
                t = self.w[self.i + 1]; self.i += 2
            return self.fields(N('id', i, self.i, [], ''.join(z.s for z in self.w[i:self.i])))
        if t.s == '(':
            q = close(self.w, i)
            if q == i + 1: self.i = q + 1; return N('unit', i, q + 1)
            if self.w[i + 1].k == 'op' and q == i + 2: self.i = q + 1; return N('sign', i, q + 1, [], i + 1)
            p = P(self.w[:q]); p.i = i + 1; a = p.seq()
            if p.i != q and self.w[p.i].s not in (':', ':>'): raise SyntaxError(f'{self.w[p.i:p.i+8]}')
            self.i = q + 1; return self.fields(N('paren', i, q + 1, [a]))
        if t.s == 'begin' and t.k == 'key':
            q = to_end(self.w, i); p = P(self.w[:q]); p.i = i + 1; a = p.seq()
            if p.i != q: raise SyntaxError(f'{self.w[p.i:p.i+8]}')
            self.i = q + 1; return N('paren', i, q + 1, [a])
        if t.s in ('[', '[:', '[|'):
            q = close(self.w, i); kids = []
            if q > i + 1: p = P(self.w[:q]); p.i = i + 1; kids = [p.seq()]
            self.i = q + 1; return N('list', i, q + 1, kids)
        if t.s in ('{', '#{'):
            q = close(self.w, i); p = P(self.w[:q]); p.i = i + 1; kids = []; names = []
            if not (self.w[i + 1].k == 'id' and self.w[i + 2].s in ('=', ';', '}', '.')) : # { r with ...}
                kids.append(p.app()); p.need('with')
            while p.i < q:
                f = p.i
                while p.s() not in ('=', ';', None) and p.s() != ':': p.i += 1
                if p.s() == ':':
                    while p.s() not in ('=', ';', None): p.i += 1
                names.append((f, p.i))
                if p.s() == '=': p.i += 1; kids.append(p.expr(1))
                if p.s() == 'with': raise SyntaxError('with')
                if p.i < q: p.need(';')
            self.i = q + 1; return self.fields(N('record', i, q + 1, kids, names))
        raise SyntaxError(f'{self.w[i:i+8]}')
    def fields(self, n):
        while self.s() == '.':
            if self.s(1) == '(' or self.s(1) == '[': q = close(self.w, self.i + 1); p = P(self.w[:q]); p.i = self.i + 2; a = p.seq(); self.i = q + 1; n = N('at', n.a, self.i, [n, a]); continue
            j = self.i + 1
            if self.s(1) == '#': j += 1
            while self.w[j].s[0].isupper() and self.w[j + 1].s == '.': j += 2
            self.i = j + 1; n = N('field', n.a, self.i, [n], j)
        return n
def tree(body):
    p = P(body); t = p.seq()
    if p.i != len(body): raise SyntaxError(f'left over: {body[p.i:p.i+10]}')
    return t

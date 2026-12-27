"""Turns the low-level code of the Vox compiler (Cmm, 64-bit words) into C.

Usage: cmm2c.py OUT.c MODULE:function[=name] ... -- FILE.cmm ...

The files are the output of `ocamlopt -O3 -dcmm -dno-locations`. Only the
functions and data that the exported functions reach are translated. An
operation that is not listed here stops the translation. An exception becomes a
WebAssembly trap."""
import re, sys

TOKEN = re.compile(r'\s+|(?P<sym>[GL]:"[^"]*")|(?P<str>"(?:[^"\\]|\\.)*")|(?P<br>[()\[\]])|(?P<atom>[^\s()\[\]"]+)')

def tokens(text):
    # Names of anonymous functions hold brackets and may be printed bare.
    i, out = 0, []
    fn = re.compile(r'caml[\w.]*(?:\[[^\]\s]*\]\w*)+')
    while i < len(text):
        m = fn.match(text, i)
        if m: out.append(m[0]); i = m.end(); continue
        m = TOKEN.match(text, i)
        if not m: raise SystemExit(f'cannot read: {text[i:i+60]!r}')
        i = m.end()
        if m.lastgroup: out.append(m[0])
    return out

def parse(toks):
    stack = [[]]
    for t in toks:
        if t in '([': stack.append([t])
        elif t in ')]':
            top = stack.pop(); stack[-1].append(('tuple', top[1:]) if top[0] == '[' else top[1:])
        else: stack[-1].append(t)
    assert len(stack) == 1, 'unbalanced'
    return stack[0]

BINARY = {'+': '+', '-': '-', '*': '*', '+a': '+', '+v': '+', 'and': '&', 'or': '|', 'xor': '^',
          '==': '==', '!=': '!=', '<s': '<', '<=s': '<=', '>s': '>', '>=s': '>='}
UNSIGNED = {'<u': '<', '<=u': '<=', '>u': '>', '>=u': '>='}
WIDTH = {('int',): 'W', ('val',): 'W', ('float64',): 'W', ('unsigned', 'int8'): 'unsigned char'}
is_int = re.compile(r'-?\d+$').match

def arity(ty):
    """How many words a type stands for."""
    if ty == 'unit': return 0
    parts = ty.split('*')
    assert all(p in ('val', 'int', 'addr') for p in parts), ty
    return len(parts)

def cname(s): return 'f_' + re.sub(r'\W', lambda m: f'_{ord(m[0]):x}_', s)

class Function:
    def __init__(self, unit, form):
        self.unit = unit
        i = 1
        while not (isinstance(form[i], str) and form[i].startswith('caml')): i += 1
        self.name, params = form[i], form[i + 1]
        assert form[i + 2] == ':', form[i + 2]
        self.ret, self.body = arity(form[i + 3]), form[i + 4:]
        self.params = [self.var(p) for p in self.binders(params)]
        self.typed = None

    @staticmethod
    def binders(xs):
        out, i = [], 0
        while i < len(xs):
            assert xs[i].endswith(':'), xs[i]
            assert arity(xs[i + 1]) == 1, xs[i + 1]
            out.append(xs[i][:-1]); i += 2
        return out

    @staticmethod
    def var(name):
        m = re.search(r'/(\d+)$', name)
        assert m, f'not a variable: {name}'
        return 'v' + m[1]

    def compile(self, unit):
        self.lines, self.locals, self.labels, self.used, self.n = [], [], {}, unit, 0
        dests = [self.fresh() for _ in range(self.ret)]
        self.done = 'done'
        self.seq(self.body, dests)
        self.emit('done:;')
        ret = 'return' if self.ret == 0 else f'return {dests[0]}' if self.ret == 1 \
            else f'return (R{self.ret}){{{", ".join(dests)}}}'
        self.emit(ret + ';')
        self.dests = dests
        head = self.signature() + ' {'
        decl = f'  W {", ".join(f"{v} = 0" for v in dict.fromkeys(self.locals))};' if self.locals else ''
        return '\n'.join([head, decl] + self.lines + ['}'])

    def signature(self):
        r = {0: 'void', 1: 'W'}.get(self.ret, f'R{self.ret}')
        return f'static {r} {cname(self.name)}({", ".join("W " + p for p in self.params) or "void"})'

    def emit(self, s): self.lines.append('  ' + s)
    def fresh(self): self.n += 1; v = f't{self.n}'; self.locals.append(v); return v

    # The last expression of a sequence gives the value.
    def seq(self, xs, dests):
        assert xs, 'empty body'
        for x in xs[:-1]: self.run(x, None)
        self.run(xs[-1], dests)

    def value(self, x):
        if isinstance(x, str) and (is_int(x) or not x.startswith(('G:', 'L:'))):
            if is_int(x):
                n = int(x); assert -2**63 <= n < 2**63
                return f'((W){n % 2**64}ULL)'
            return self.var(x)
        t = self.fresh(); self.run(x, [t]); return t

    def width(self, x):
        """How many words an argument of an exit gives."""
        if isinstance(x, list) and x[0] == 'app': return arity(x[-1])
        if isinstance(x, tuple): return len(x[1])
        return 1

    def many(self, xs):
        out = []
        for x in xs:
            k = self.width(x)
            if k == 1: out.append(self.value(x))
            else: d = [self.fresh() for _ in range(k)]; self.run(x, d); out += d
        return out

    def run(self, x, dests):
        """Runs an expression and puts its words in dests, or drops them."""
        def give(*vals):
            if dests is None:
                for v in vals: self.emit(f'(void)({v});')
                return
            assert len(vals) == len(dests), (x, dests)
            for d, v in zip(dests, vals): self.emit(f'{d} = {v};')
        if isinstance(x, tuple):
            vals = self.many(x[1]); return give(*vals)
        if isinstance(x, str):
            if x.startswith(('G:', 'L:')): return give(self.used.address(x[3:-1]))
            return give(self.value(x))
        op, a = x[0], x[1:]
        if isinstance(op, list): raise SystemExit(f'cannot read {x}')
        if op == 'let':
            if isinstance(a[0], list): pairs, body = a[0], a[1:]
            else: pairs, body = a[:2], a[2:]
            for name, e in zip(pairs[::2], pairs[1::2]):
                v = self.var(name); self.locals.append(v)
                self.run(e, [v])
            return self.seq(body, dests)
        if op == 'seq': return self.seq(a, dests)
        if op == 'if':
            c = self.value(a[0]); self.emit(f'if ({c}) {{'); self.run(a[1], dests)
            self.emit('} else {'); self.run(a[2], dests); self.emit('}'); return
        if op == 'switch':
            self.emit(f'switch ({self.value(a[0])}) {{')
            i = 1
            while i < len(a):
                # "case 0:case 2:" is split by the blanks inside.
                cases = []
                while i < len(a) and a[i] == 'case' or (i < len(a) and isinstance(a[i], str) and re.match(r'\d+:', a[i])):
                    cases += re.findall(r'(\d+):', a[i]) if a[i] != 'case' else []; i += 1
                j = i
                while j < len(a) and a[j] != 'case': j += 1
                assert cases and j > i, x
                self.emit(' '.join(f'case {c}:' for c in cases) + ' {'); self.seq(a[i:j], dests); self.emit('break; }')
                i = j
            self.emit('default: __builtin_trap(); }'); return
        if op == 'catch':
            i = 0
            if a[0] == 'rec': i = 1
            w = next(j for j, t in enumerate(a) if isinstance(t, str) and (t == 'with'))
            body, rest = a[i:w], a[w + 1:]
            handlers, j = [], 0
            while j < len(rest):
                head = rest[j]
                assert isinstance(head, list) and is_int(head[0]), head
                j += 1
                if j < len(rest) and rest[j] == ['cold']: j += 1
                k = j
                while k < len(rest) and not (isinstance(rest[k], list) and rest[k] and isinstance(rest[k][0], str) and is_int(rest[k][0])): k += 1
                params = [self.var(p) for p in self.binders(head[1:])]
                self.locals += params
                handlers.append((head[0], params, rest[j:k])); j = k
            for l, params, _ in handlers: self.labels[l] = params
            self.n += 1; end = f'e{self.n}'
            self.seq(body, dests); self.emit(f'goto {end};')
            for l, _, b in handlers:
                self.emit(f'L{l}:;'); self.seq(b, dests); self.emit(f'goto {end};')
            self.emit(f'{end}:;'); return
        if op == 'exit':
            l = a[0]; assert is_int(l), f'exit to {l}'
            vals = self.many(a[1:]); params = self.labels[l]
            assert len(vals) == len(params), x
            tmp = [self.fresh() for _ in vals]
            for t, v in zip(tmp, vals): self.emit(f'{t} = {v};')
            for p, t in zip(params, tmp): self.emit(f'{p} = {t};')
            self.emit(f'goto L{l};'); return
        if op.startswith('raise') or op in ('invalid', 'reraise'):
            self.emit('__builtin_trap();'); return
        if op == 'app':
            f, args, ty = a[0], self.many(a[1:-1]), a[-1]
            k = arity(ty)
            r = {0: 'void', 1: 'W'}.get(k, f'R{k}')
            if isinstance(f, str) and f.startswith(('G:', 'L:')): call = self.used.call(f[3:-1], len(args), k)
            else: call = f'(({r} (*)({", ".join(["W"] * len(args))}))(P){self.value(f)})'
            call += f'({", ".join(args)})'
            if k == 0: self.emit(call + ';'); return give()
            if k == 1: return give(call)
            self.n += 1; s = f's{self.n}'
            self.emit(f'{{ {r} {s} = {call};')
            give(*[f'{s}.w[{i}]' for i in range(k)]); self.emit('}'); return
        if op == 'extcall':
            name, args = a[0].strip('"'), self.many(a[1:-1])
            if name == 'caml_array_make': return give(f'array_make({", ".join(args)})')
            if name in ('caml_modify', 'caml_initialize'):
                self.emit(f'*(W *)(P){args[0]} = {args[1]};'); return
            raise SystemExit(f'{self.name}: external function {name} is not supported')
        if op in ('alloc', 'alloc_local'):
            vals = self.many(a[1:]); t = self.fresh()
            self.emit(f'{t} = alloc({len(vals) + 1});'); self.emit(f'((W *)(P){t})[-1] = {self.value(a[0])};')
            for i, v in enumerate(vals): self.emit(f'((W *)(P){t})[{i}] = {v};')
            return give(t)
        if op in ('beginregion',): return give('((W)0)')
        if op == 'endregion': return
        if op in ('load', 'load_mut'):
            chunk = tuple(a[:-1])
            if chunk not in WIDTH: raise SystemExit(f'load {chunk} is not supported')
            return give(f'(W)*({WIDTH[chunk]} *)(P){self.value(a[-1])}')
        if op == 'store':
            chunk = a[0]; rest = a[1:]
            if rest[0] == ['init']: rest = rest[1:]
            if (chunk,) not in WIDTH: raise SystemExit(f'store {chunk} is not supported')
            p, v = self.many(rest); self.emit(f'*(W *)(P){p} = {v};'); return
        if op in ('csel',):
            c, p, q = self.many(a[1:]); return give(f'({c} ? {p} : {q})')
        if len(a) == 1 and op == 'opaque': return give(self.value(a[0]))
        if len(a) == 2:
            p, q = self.many(a)
            if op in BINARY: return give(f'(W)({p} {BINARY[op]} {q})')
            if op in UNSIGNED: return give(f'(W)((U){p} {UNSIGNED[op]} (U){q})')
            if op == '<<': return give(f'(W)((U){p} << {q})')
            if op == '>>u': return give(f'(W)((U){p} >> {q})')
            if op == '>>s': return give(f'({p} >> {q})')
            if op == '*h': return give(f'mulh({p}, {q})')
            if op == '/': return give(f'({p} / {q})')
            if op == 'mod': return give(f'({p} % {q})')
        raise SystemExit(f'{self.name}: operation {op} with {len(a)} arguments is not supported')

class Program:
    def __init__(self, files):
        self.functions = {}
        # The empty arrays of the standard library: a header and no fields.
        self.data = {n: (n, 1, [0]) for n in ('camlStdlib__Iarray__empty_array_2', 'camlStdlib__Array__empty_array_2')}
        for path in files:
            text = open(path).read()
            start = text.index('(data')
            for form in parse(tokens(text[start:])):
                if form[0] == 'function':
                    f = Function(self, form); self.functions[f.name] = f
                    if f.name.endswith('__entry') and self.acts(f.body):
                        raise SystemExit(f'{path}: the module does something when the program starts (a mutable table, for example), which is not translated')
                elif form[0] == 'data': self.read_data(form[1:])
                else: raise SystemExit(f'{path}: {form[0]}')
        self.need_f, self.need_d = [], []

    @classmethod
    def acts(cls, x):
        """Whether start-up code calls, stores or allocates."""
        if isinstance(x, tuple): return cls.acts(x[1])
        if isinstance(x, list): return any(map(cls.acts, x))
        return x in ('extcall', 'app', 'store', 'alloc', 'alloc_local') or x.startswith('raise')

    def read_data(self, xs):
        # A header word may come before the symbol, so keep it in the block.
        words, names, i = [], [], 0
        while i < len(xs):
            t = xs[i]
            if t == 'global': names.append((xs[i + 1].strip('"'), len(words))); i += 2; continue
            if t.startswith('"'): names.append((t.rstrip(':').strip('"'), len(words))); i += 1; continue
            if t == ':': i += 1; continue
            if t == 'int': words.append(int(xs[i + 1]))
            elif t == 'addr': words.append(xs[i + 1])
            elif t in ('string', 'skip', 'byte', 'double', 'single', 'int32', 'int16', 'align'): words.append(None)
            else: raise SystemExit(f'data {t}')
            i += 2
        for n, at in names: self.data[n] = (names[0][0], at, words)

    def call(self, name, n, k):
        if name not in self.functions: raise SystemExit(f'the code of {name} is not in the files given')
        f = self.functions[name]
        assert len(f.params) == n and f.ret == k, name
        if f not in self.need_f: self.need_f.append(f)
        return cname(name)

    def address(self, name):
        if name in self.functions:
            f = self.functions[name]; self.call(name, len(f.params), f.ret); return f'(W)(P)&{cname(name)}'
        if name not in self.data: raise SystemExit(f'{name} is not in the files given')
        base, at, words = self.data[name]
        if base not in self.need_d: self.need_d.append(base)
        return f'(W)(P)({cname(base)} + {at})'

    def find(self, unit, fun):
        hits = [n for n in self.functions if re.fullmatch(rf'caml{unit}__{fun}(_\d+)*_code', n)]
        assert len(hits) == 1, f'{unit}.{fun}: {hits}'
        return self.functions[hits[0]]

PRELUDE = '''/* Written by cmm2c.py. */
typedef long long W; typedef unsigned long long U; typedef __UINTPTR_TYPE__ P;
typedef struct { W w[2]; } R2; typedef struct { W w[3]; } R3; typedef struct { W w[4]; } R4;
typedef struct { W w[5]; } R5; typedef struct { W w[6]; } R6; typedef struct { W w[7]; } R7;
#define EXPORT(n) __attribute__((export_name(n)))
extern unsigned char __heap_base;
static P next;
/* Room for n words; gives the address of the second, after the header. Memory
   is not collected: the page empties it between calls. */
static W alloc(W n) {
  if (n < 0 || n > (1LL << 28)) __builtin_trap();
  P a = next; U end = (U)a + (U)n * 8;
  U have = (U)__builtin_wasm_memory_size(0) << 16;
  if (end > have) {
    U pages = ((end - have) >> 16) + 1;
    if (pages < 256) pages = 256;
    if (end > 0xfff00000ULL) __builtin_trap();
    if (__builtin_wasm_memory_grow(0, pages) == (P)-1) __builtin_trap();
  }
  next = (P)end; return (W)a + 8;
}
static inline W array_make(W n, W v) {
  n >>= 1; if (n <= 0) __builtin_trap();
  W a = alloc(n + 1); ((W *)(P)a)[-1] = n << 10;
  for (W i = 0; i < n; i++) ((W *)(P)a)[i] = v;
  return a;
}
/* The upper half of a signed product. */
static inline W mulh(W a, W b) {
  U al = (unsigned)a, bl = (unsigned)b; W ah = a >> 32, bh = b >> 32;
  W m = ah * (W)bl + (W)((al * bl) >> 32), k = (W)al * bh + (W)(unsigned)m;
  return ah * bh + (m >> 32) + (k >> 32);
}
'''

def main():
    out, rest = sys.argv[1], sys.argv[2:]
    cut = rest.index('--'); wanted, files = rest[:cut], rest[cut + 1:]
    p = Program(files); exports = []
    for w in wanted:
        spec, _, name = w.partition('='); unit, fun = spec.split(':')
        f = p.find(unit, fun); p.call(f.name, len(f.params), f.ret)
        exports.append((name or f'{unit}_{fun}', f))
    code, i = [], 0
    while i < len(p.need_f): code.append(p.need_f[i].compile(p)); i += 1
    # Data may lead to more data and to functions.
    init, datas, i = [], [], 0
    while i < len(p.need_d):
        base = p.need_d[i]; i += 1
        words = p.data[base][2]
        vals = []
        for j, w in enumerate(words):
            if isinstance(w, int): vals.append(f'(W){w % 2**64}ULL')
            else:
                vals.append('0')
                if isinstance(w, str):
                    s = w[3:-1]
                    # Only the exception blocks and closures point to code of the run-time system.
                    if s in p.functions or s in p.data: init.append(f'  {cname(base)}[{j}] = {p.address(s)};')
        datas.append(f'static W {cname(base)}[{len(words)}] = {{{", ".join(vals)}}};')
        while len(code) < len(p.need_f): code.append(p.need_f[len(code)].compile(p))
    with open(out, 'w') as f:
        f.write(PRELUDE + '\n'.join(datas) + '\n')
        f.write('\n'.join(g.signature() + ';' for g in p.need_f) + '\n' + '\n'.join(code) + '\n')
        f.write('EXPORT("start") void start(void) {\n  next = ((P)&__heap_base + 7) & ~(P)7;\n' + '\n'.join(init) + '\n}\n')
        f.write('EXPORT("room") P room(int n) { return (P)alloc(n); }\nEXPORT("mark") P mark(void) { return next; }\n'
                'EXPORT("release") void release(P p) { next = p; }\n')
        for name, g in exports:
            args = ', '.join(f'W a{i}' for i in range(len(g.params))); vals = ', '.join(f'a{i}' for i in range(len(g.params)))
            if g.ret == 1: f.write(f'EXPORT("{name}") W x_{name}({args}) {{ return {cname(g.name)}({vals}); }}\n')
            else: f.write(f'EXPORT("{name}") void x_{name}(W *out{", " + args if args else ""}) {{ R{g.ret} r = {cname(g.name)}({vals}); for (int i = 0; i < {g.ret}; i++) out[i] = r.w[i]; }}\n')
    print(f'{len(p.need_f)} functions, {len(p.need_d)} blocks of data')

main()

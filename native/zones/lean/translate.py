"""Writes the definitions of real_spec.ml in Lean, over whole numbers. usage: translate.py FILE.ml > Defs.lean
It reads a small part of the language: `open Bigint`, then definitions `let[@def] f (x : t) ... = e` with sums, products,
quotients, comparisons, `let ... in`, `if` and calls of earlier definitions. The division of Bigint is Euclidean and that of
0 gives 0, as for Lean's Int. The program stops at anything else, also at a name that is bound twice.
Vox compiles the same file, so that what is read here is a program. A comment of Vox can hold a text or another comment, and
then ends elsewhere than it seems. So a comment here has letters, digits and a few signs, and no quote or "(*",
and a brace only opens before a digit, as in the headings."""
import re, sys
TOKEN = re.compile(r'\s+|\(\*.*?\*\)|(let\[@def\]|[A-Za-z_][A-Za-z0-9_\']*|\d[\d_]*Z|&&|\|\||<=|>=|<>|[-+*/=<>():])', re.S)
PLAIN = re.compile(r'(?:[A-Za-z0-9 \n.,:;+\-*/^()<>=\[\]_}]|\{(?=\d))*')
def tokens(text):
    out, at = [], 0
    while at < len(text):
        m = TOKEN.match(text, at)
        if not m: sys.exit(f'not known: {text[at:at+40]!r}')
        if m[1]: out.append(m[1])
        elif m[0].startswith('(*') and ('(*' in m[0][2:] or not PLAIN.fullmatch(m[0])): sys.exit(f'a comment that is not plain: {m[0][:60]!r}')
        at = m.end()
    return out
# Words of the language that are not read here, and names that mean something in Lean.
WORDS = set('let in if then else open unit t rec and fun match with mod'.split())
TAKEN = {'at', 'by', 'do', 'from', 'have', 'show', 'end', 'def', 'where', 'then', 'section', 'variable', 'local', 'e', 'fun'}
class Reader:
    def __init__(self, text): self.l = tokens(text); self.i = 0; self.made = {}
    def look(self): return self.l[self.i] if self.i < len(self.l) else ''
    def take(self, *want):
        x = self.look()
        if want and x not in want: sys.exit(f'{want[0]} expected, not {x!r}, near {" ".join(self.l[max(0, self.i-8):self.i+4])}')
        self.i += 1; return x
    def new(self, local):
        x = self.take()
        if not re.fullmatch(r'[a-z][a-z0-9_]*', x) or x in WORDS | TAKEN or x in self.made or x in local: sys.exit(f'binds {x}')
        return x
    # Each gives the text in Lean and whether it is a truth.
    def expression(self, local):
        if self.look() == 'let':
            self.take(); x = self.new(local); self.take('='); a = self.number(self.expression(local)); self.take('in')
            b, kind = self.expression(local | {x}); return f'let {x} : Int := {a}\n  {b}', kind
        if self.look() == 'if':
            self.take(); c, kind = self.either(local); self.take('then'); a = self.number(self.either(local)); self.take('else')
            if not kind: sys.exit('a number where a truth should be')
            return f'if {c} then {a} else {self.number(self.either(local))}', False
        return self.either(local)
    def number(self, x):
        if x[1]: sys.exit('a truth where a number should be')
        return x[0]
    def joined(self, sign, said, below, local):
        a = below(local)
        while self.look() == sign:
            self.take(); b = below(local)
            if not (a[1] and b[1]): sys.exit('a number where a truth should be')
            a = f'({a[0]} {said} {b[0]})', True
        return a
    def either(self, local): return self.joined('||', '∨', self.both, local)
    def both(self, local): return self.joined('&&', '∧', self.order, local)
    def order(self, local):
        a = self.sum(local)
        if self.look() in ('=', '<', '<=', '>', '>='):
            s = self.take(); b = self.sum(local); return f'({self.number(a)} { {"<=": "≤", ">=": "≥"}.get(s, s)} {self.number(b)})', True
        return a
    def row(self, signs, below, local):
        a = below(local)
        while self.look() in signs: s = self.take(); a = f'({self.number(a)} {s} {self.number(below(local))})', False
        return a
    def sum(self, local): return self.row(('+', '-'), self.product, local)
    def product(self, local): return self.row(('*', '/'), self.call, local)
    def call(self, local):
        if self.look() in self.made:
            f = self.take(); n, kind = self.made[f]
            if n == 0: self.take('('); self.take(')'); return f, False
            return f'({f} {" ".join(self.number(self.atom(local)) for _ in range(n))})', kind
        return self.atom(local)
    def atom(self, local):
        x = self.take()
        if x == '(':
            a = self.expression(local); self.take(')'); return f'({a[0]})', a[1]
        if re.fullmatch(r'\d[\d_]*Z', x): return x[:-1].replace('_', ''), False
        if x in local: return x, False
        if self.made.get(x, (1,))[0] == 0: self.take('('); self.take(')'); return x, False
        sys.exit(f'not known: {x}')
    def file(self):
        self.take('open'); self.take('Bigint')
        while self.look():
            self.take('let[@def]'); f = self.new(set()); args = []; unit = False
            while self.look() == '(':
                self.take()
                x = self.new(set(args)); self.take(':'); unit |= self.take('t', 'unit') == 'unit'; self.take(')'); args.append(x)
            if unit and len(args) != 1 or not args: sys.exit(f'arguments of {f}')
            self.take('='); e, kind = self.expression(set() if unit else set(args)); self.made[f] = (0 if unit else len(args), kind)
            yield f'def {f}{"" if unit else "".join(f" ({a} : Int)" for a in args)} : {"Prop" if kind else "Int"} :=\n  {e}\n'
if __name__ == '__main__':
    parts = list(Reader(open(sys.argv[1]).read()).file())
    print('/-! Written by translate.py from real_spec.ml. -/\nset_option linter.all false\nnamespace Vox\n\n' + '\n'.join(parts) + '\nend Vox')

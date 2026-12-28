"""Writes the definitions of a file such as air.ml in Lean, by exchanging words. usage: translate.py AIR.ml > Spec.lean
The definitions are sums, products, quotients, comparisons and choices of whole numbers without a bound. The two
languages read these in the same order. Anything that the program does not know stops it: every word has to be a name
that is bound, a number or one of the signs below, and each `if` and what follows its `else` have to stand between
brackets, because there the languages differ. `/` rounds down in both for a divisor above 0."""
import re, sys
SIGNS = {'+': '+', '-': '-', '*': '*', '/': '/', '(': '(', ')': ')', '<': '<', '<=': '≤', '=': '=', '&&': '∧', '||': '∨',
         'if': 'if', 'then': 'then', 'else': 'else', 'true': 'True', 'false': 'False'}
TYPES = {'t': 'ℤ', 'bool': 'Prop'}
HEAD = re.compile(r'let\[@def\] (\w+)((?: \(\w+ : \w+\))+) : (\w+) =\s')
LOCAL = re.compile(r'let (\w+) : t = ')
WORD = re.compile(r'\s+|\d[\d_]*Z|[a-z]\w*|&&|\|\||<=|[-+*/()<=]')
def closes(words, i):
    """The place after the bracket that closes the one at i."""
    deep = 0
    for j in range(i, len(words)):
        deep += (words[j] == '(') - (words[j] == ')')
        if deep == 0: return j + 1
    raise SystemExit('open bracket')
def body(text, known):
    out, at = [], 0; words = []
    while at < len(text):
        m = LOCAL.match(text, at)
        if m:
            end = text.index(' in\n', at); inner = body(text[m.end():end], known)
            if m[1] in known or m[1] in SIGNS: raise SystemExit(f'binds {m[1]} again')
            if ''.join(out).strip(): raise SystemExit('a local name inside an expression')
            return f'let {m[1]} : ℤ := {inner}\n  ' + body(text[end + 4:].lstrip(), known | {m[1]})
        m = WORD.match(text, at)
        if not m: raise SystemExit(f'not known: {text[at:at + 40]!r}')
        w = m[0]; at = m.end()
        if w.isspace(): out.append(' '); continue
        if w == '-' and (not words or words[-1] in SIGNS and words[-1] != ')'): raise SystemExit('a minus with nothing before it')
        words.append(w)
        if re.fullmatch(r'\d[\d_]*Z', w): out.append(w[:-1].replace('_', ''))
        elif w in SIGNS: out.append(SIGNS[w])
        elif w in known: out.append(f'«{w}»')
        else: raise SystemExit(f'{w} is not bound')
    for i, w in enumerate(words):
        if w == 'if' and (i == 0 or words[i - 1] != '('): raise SystemExit('an if without brackets')
        if w == 'else' and not (words[i + 1] == '(' and words[closes(words, i + 1)] == ')') and not (words[i + 2] == ')'):
            raise SystemExit('an else without brackets')
    return re.sub(' +', ' ', ''.join(out)).strip()
def main(path):
    text = re.sub(r'\(\*.*?\*\)', '', open(path).read(), flags=re.S).strip()
    if not text.startswith('open Bigint\n'): raise SystemExit('has to begin with open Bigint')
    text = text[len('open Bigint\n'):]; heads = list(HEAD.finditer(text))
    if text[:heads[0].start()].strip(): raise SystemExit('something before the first definition')
    print('import Mathlib.Tactic\n/-! Written by translate.py. -/\nnamespace Vox\n'); made = set()
    for m, n in zip(heads, heads[1:] + [None]):
        args = re.findall(r'\((\w+) : (\w+)\)', m[2]); names = [a for a, _ in args]
        if len(set(names)) != len(names) or set(names) & made or m[1] in made or 't' in names: raise SystemExit(f'a name twice in {m[1]}')
        said = ''.join(f' («{a}» : {TYPES[t]})' + (f' [Decidable «{a}»]' if t == 'bool' else '') for a, t in args)
        print(f'def «{m[1]}»{said} : {TYPES[m[3]]} :=\n  {body(text[m.end():n.start() if n else len(text)], made | set(names))}\n'); made.add(m[1])
    print('end Vox')
if __name__ == '__main__': main(sys.argv[1])

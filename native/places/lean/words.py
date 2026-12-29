"""The words that the program and the theorems in Lean have to share, from one text: words.py vox, or words.py lean.
`lean` gives Words.lean, on which Asked.lean stands. `vox` gives the same words for the contract in ../build.sh, which proves that the program keeps
to them. So neither side can say something else than the other. All numbers are whole ones without a bound."""
import re, sys
# How the words of sphere_spec.ml are called on both sides, and the words themselves: name, arguments, formula. A premise P of a conclusion C is `not P || C`.
SPHERE = 'across along up gap step beyond short'.split()
WORDS = [
    ('right', 'x y', '-180000000000000000 <= x && x <= 180000000000000000 && -60000000000000000 <= y && y <= 60000000000000000', 'A position of the rule, in 10^-15 degrees.'),
    ('straight', 'x1 y1 x2 y2', 'gap (across x1 y1) (along x1 y1) (up y1) (across x2 y2) (along x2 y2) (up y2)', 'What is worked out for two positions.'),
    ('found', 'g m', '0 <= m && m <= 20015114 && (m = 0 || beyond g (m - 1)) && (m = 20015114 || not (beyond g m))', 'The number of metres that is found for it.'),
    ('sure', 'g m', 'm = 20015114 || short g m', 'And when it is sure.'),
    ('counted', 'x y u v m n', 'right x y && right u v && found (straight x y u v) m && n <= m && (not (m = n) || sure (straight x y u v) n)',
        'State 1: a place, a facility of the class with its number `m`, and the smallest number `n` of the class.'),
    ('grows', 'd e', 'not (0 <= d && d < e && e < 20015114) || step d < step e', 'What the proofs in Vox take from Lean.')]
NAMES = [w[0] for w in WORDS]; NUMBER = {'straight'}
def lean():
    out = ['import Defs', '', '/-! Written by words.py. `Ground.Vox` are the definitions that translate.py has written in Defs.lean. -/']
    for name, args, text, said in WORDS:
        for a, b in (('<=', '≤'), ('&&', '∧'), ('||', '∨'), ('not (', '¬ (')): text = text.replace(a, b)
        text = re.sub(r'\b[a-z]\w*', lambda m: 'Ground.Vox.' + m[0] if m[0] in SPHERE else 'Asked.' + m[0] if m[0] in NAMES else m[0], text)
        out += [f'/-- {said} -/', f'def Asked.{name} ({args} : Int) : {"Int" if name in NUMBER else "Prop"} := {text}']
    return '\n'.join(out) + '\n'
def vox():
    out = []
    for name, args, text, said in WORDS:
        text = re.sub(r'-(\d+)|\b\d+', lambda m: f'({m[0]}Z)' if m[1] else m[0] + 'Z', re.sub(r'\b[a-z]\w*', lambda m: 'Sphere_spec.' + m[0] if m[0] in SPHERE else 'asked_' + m[0] if m[0] in NAMES else m[0], text))
        out += [f'(* {said} *)', f'let[@def] asked_{name} {" ".join(f"({a} : Bigint.t)" for a in args.split())} : {"Bigint.t" if name in NUMBER else "bool"} =',
                '  ' + ''.join(f'let ( {o} ) = Bigint.( {o} ) in ' for o in ('<=', '<', '-') if f' {o} ' in text) + text]
    return '\n'.join(out) + '\n'
if __name__ == '__main__': print({'vox': vox, 'lean': lean}[sys.argv[1]](), end='')

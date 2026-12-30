"""Writes the definitions of ../../spei/curve_spec.ml, ../bounds_spec.ml and ../proved_spec.ml in Lean, over whole numbers:
translate.py VOX curve_spec.ml bounds_spec.ml proved_spec.ml > Defs.lean
The work is that of ../../spei/lean/translate.py, without its table. A definition may call itself at two places, and it may give a list."""
import pathlib, sys
source = pathlib.Path(__file__).resolve().parents[2]/'spei/lean/translate.py'; text = source.read_text(); start = "if __name__ == '__main__':\n"
CHANGES = [('\\ndecreasing_by omega\\n', '\\ndecreasing_by all_goals omega\\n'), ("own not in ('Int', 'Option', 'Bool')", "own not in ('Int', 'Option', 'Bool', 'List')")]
assert text.count(start) == 1; text = text.split(start)[0]
for old, new in CHANGES: assert text.count(old) == 1, old; text = text.replace(old, new)
exec(compile(text.replace('__file__', repr(str(source))), str(source), 'exec'))
others = term
def term(e, local, want='Int'):
    """An empty list, one with a number in front, and all that native/spei knows."""
    k = e.kids[0]
    if want == 'List' and is_(k, 'Pexp_construct'):
        if name(k) == '[]' and e.kids[1].text == 'None': return '[]'
        pair = e.kids[1].kids[0]
        if name(k) != '::' or not is_(pair.kids[0], 'Pexp_tuple'): raise Unknown(e)
        parts = pair.kids[0].kids[-1].kids if pair.kids[0].kids else pair.kids[1].kids
        if [x.text for x in parts] != ['None', 'expression', 'None', 'expression']: raise Unknown(e)
        return f'({term(parts[1], local)} :: {term(parts[3], local, "List")})'
    return others(e, local, want)
if __name__ == '__main__':
    print('/-! Written by translate.py from curve_spec.ml, bounds_spec.ml and proved_spec.ml. -/\nset_option linter.all false\nnamespace Spei.Vox\n')
    vox, *files = sys.argv[1:]
    for file in files: written(vox, file)
    print('end Spei.Vox')

"""Writes the definitions of ../../wide_spec.ml in Lean, on top of those of area_spec.ml in native/overlaps. usage: translate.py VOX WIDE_SPEC > WideDefs.lean
The translator is that of native/overlaps, unchanged. It reads one file, so it gets the text of area_spec.ml and behind it that of wide_spec.ml without its first lines, which open
what is there. The Lean of area_spec.ml, that is the file AreaDefs.lean of native/overlaps, has to stand at the front of what comes out, and is imported instead.
A definition of the name `decide` or a type of the name `int` would be a harmless one in Vox, and in Lean it would take the place of what the translator means by its own `decide` and
`Int` from there on. So no name of the Vox text may be one of WRITTEN, the names that the translator writes itself. And each name in what comes out has to be one of the Vox text or one
of WRITTEN, so that this list has them all."""
import contextlib, io, pathlib, re, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; overlaps = here.parents[2]/'overlaps'; script = overlaps/'lean/translate.py'
MORE = {'arc_corners': '(n - j).toNat', 'both_put': 'a.length + b.length', 'band': 'rounds.toNat', 'bands': '(north - low).toNat'}
# The words of Lean, the types, and `decide` for each comparison. The area of a cell on the ground is `Ground.Vox.area`. check.py lets no file of the proofs define one of them.
WRITTEN = {'def', 'structure', 'inductive', 'where', 'let', 'if', 'then', 'else', 'match', 'with', 'end', 'true', 'false', 'Int', 'Bool', 'List', 'decide', 'Ground', 'Vox'}
OPENS = 'open Bigint\nopen Area_spec\n'
def names_apart(text, bound, types, constructors):
    """[text] is the Lean of the definitions, and [bound] has each value, argument, local name and field of the Vox text. An end of a recursion is left out: it says why the definition
    ends, and Lean proves it or refuses the definition. No sign, such as + or &&, can be defined: a name that is no word stops the translator."""
    if odd := sorted([x for x in types if not re.fullmatch(r'[a-z][a-z0-9_]*', x)] + [x for x in constructors if not re.fullmatch(r'[A-Z][A-Za-z0-9_]*', x)]): sys.exit(f'{odd[0]} is no plain name of a type or a constructor')
    theirs = bound | {x.capitalize() for x in types} | {x.lower() for x in constructors}
    if both := sorted(theirs & WRITTEN): sys.exit(f'{both[0]} is a name that the translator writes itself')
    text = re.sub(r'^(?:termination_by|decreasing_by) .*$', '', text, flags=re.M)
    if odd := sorted(set(re.findall(r"[^\W\d][\w']*", re.sub(r'«[^»]*»|\bGround\.Vox\.area\b', ' ', text))) - theirs - WRITTEN - {'_'}): sys.exit(f'{odd[0]} is neither a name of the Vox text nor one of the known names of the translator')
def main(vox, wide):
    area = (overlaps/'area_spec.ml').read_text(); wide = pathlib.Path(wide).read_text()
    if wide.count(OPENS) != 1: sys.exit('wide_spec.ml has to open Bigint and Area_spec, once')
    head, wide = wide.split(OPENS)
    source = script.read_text(); marks = ("MEASURE = {", "PROOFS = {'size_least'}", 'def plain(x):\n', "    return '\\n'.join(out)\n")
    if any(source.count(m) != 1 for m in marks): sys.exit('another translator')
    source = source.replace(marks[0], marks[0] + ''.join(f'{k!r}: {v!r}, ' for k, v in MORE.items())).replace(marks[1], "PROOFS = {'size_least', 'corners_least'}").replace(marks[2], marks[2] + '    BOUND.add(x)\n').replace(marks[3], "    if was: raise Unknown('an expression is too deep: the last line of the tree is not at the left')\n" + marks[3])  # each name of a value, an argument or a field goes through `plain`. The compiler moves deep lines to the left, and when `flat` has lost their depth what follows would be left out: then the last line, a bracket at the very left, seems to be deeper
    def run(code, path, first):
        # The proofs that a file has not are not asked for.
        code = code if not first else script.read_text(); r = io.StringIO(); was = sys.argv; sys.argv = [str(script), vox, str(path)]; its = {'__name__': '__main__', '__file__': str(script), 'BOUND': set()}
        try:
            with contextlib.redirect_stdout(r): exec(compile(code, str(script), 'exec'), its)
        finally: sys.argv = was
        text = r.getvalue().split('namespace Vox\n', 1)[1]
        if not first: names_apart(text, its['BOUND'], *({x for k, x in its['done'] if k == kind} for kind in ('type', 'constructor')))
        return text
    with tempfile.TemporaryDirectory() as d:
        both = pathlib.Path(d)/'both_spec.ml'; both.write_text(area + head + wide)
        front, all_ = run(source, overlaps/'area_spec.ml', True), run(source, both, False)
    front = front.removesuffix('end Vox\n')
    if not all_.startswith(front) or len(front) < 10000: sys.exit('the definitions of area_spec.ml are not at the front')
    print('import AreaDefs\n/-! Written by lean/wide/translate.py from wide_spec.ml. -/\nset_option linter.all false\nnamespace Vox\n' + all_[len(front):], end='')
if __name__ == '__main__': main(*sys.argv[1:])

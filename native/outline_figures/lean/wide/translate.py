"""Writes the definitions of ../../wide_spec.ml in Lean, on top of those of area_spec.ml in native/overlaps. usage: translate.py VOX WIDE_SPEC > WideDefs.lean
The translator is that of native/overlaps, unchanged. It reads one file, so it gets the text of area_spec.ml and behind it that of wide_spec.ml without its first lines, which open
what is there. The Lean of area_spec.ml, that is the file AreaDefs.lean of native/overlaps, has to stand at the front of what comes out, and is imported instead."""
import contextlib, io, pathlib, subprocess, sys, tempfile
here = pathlib.Path(__file__).resolve().parent; overlaps = here.parents[2]/'overlaps'; script = overlaps/'lean/translate.py'
MORE = {'arc_corners': '(n - j).toNat', 'both_put': 'a.length + b.length', 'band': 'rounds.toNat', 'bands': '(north - low).toNat'}
OPENS = 'open Bigint\nopen Area_spec\n'
def main(vox, wide):
    area = (overlaps/'area_spec.ml').read_text(); wide = pathlib.Path(wide).read_text()
    if wide.count(OPENS) != 1: sys.exit('wide_spec.ml has to open Bigint and Area_spec, once')
    head, wide = wide.split(OPENS)
    source = script.read_text(); marks = ("MEASURE = {", "PROOFS = {'size_least'}")
    if any(source.count(m) != 1 for m in marks): sys.exit('another translator')
    source = source.replace(marks[0], marks[0] + ''.join(f'{k!r}: {v!r}, ' for k, v in MORE.items())).replace(marks[1], "PROOFS = {'size_least', 'corners_least'}")
    def run(code, path, first):
        # The proofs that a file has not are not asked for.
        code = code if not first else script.read_text(); r = io.StringIO(); was = sys.argv; sys.argv = [str(script), vox, str(path)]
        try:
            with contextlib.redirect_stdout(r): exec(compile(code, str(script), 'exec'), {'__name__': '__main__', '__file__': str(script)})
        finally: sys.argv = was
        return r.getvalue().split('namespace Vox\n', 1)[1]
    with tempfile.TemporaryDirectory() as d:
        both = pathlib.Path(d)/'both_spec.ml'; both.write_text(area + head + wide)
        front, all_ = run(source, overlaps/'area_spec.ml', True), run(source, both, False)
    front = front.removesuffix('end Vox\n')
    if not all_.startswith(front) or len(front) < 10000: sys.exit('the definitions of area_spec.ml are not at the front')
    print('import AreaDefs\n/-! Written by lean/wide/translate.py from wide_spec.ml. -/\nset_option linter.all false\nnamespace Vox\n' + all_[len(front):], end='')
if __name__ == '__main__': main(*sys.argv[1:])

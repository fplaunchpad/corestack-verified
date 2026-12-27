"""The three squared tangents are the same numbers in landforms_spec.ml and in Landforms.lean, in the bracket that each theorem states.
usage: same.py [SPEC [LEAN]]"""
import pathlib, re, sys
here = pathlib.Path(__file__).resolve().parent
spec = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else here.parent / 'landforms_spec.ml').read_text()
lean = pathlib.Path(sys.argv[2] if len(sys.argv) > 2 else here / 'Landforms.lean').read_text()
line = re.search(r'let\[@def\] squared_tangent .*?\n  match a with Five -> ([\d_]+)Z \| Six -> ([\d_]+)Z \| Twenty -> ([\d_]+)Z\n', spec)
vox = [int(n.replace('_', '')) for n in line.groups()]
for name, degrees, n in zip(('five', 'six', 'twenty'), (5, 6, 20), vox):
    said = (rf'theorem {name} : \({n} : ℝ\) / 10 \^ 12 < tan \({degrees} \* π / 180\) \^ 2\n'
            rf'    ∧ tan \({degrees} \* π / 180\) \^ 2 < {n} / 10 \^ 12 \+ 1 / 10 \^ 12 := by')
    if not re.search(said, lean): sys.exit(f'{degrees} degrees: {n} in landforms_spec.ml is not the number of the theorem {name} in Landforms.lean')

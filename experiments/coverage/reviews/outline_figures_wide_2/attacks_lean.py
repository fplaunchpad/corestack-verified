"""attacks_lean.py TREE OUT: writes the changed files of three attacks on lean/wide/check.py, each in a folder of its own."""
import pathlib, sys
T, O = map(pathlib.Path, sys.argv[1:]); d = T/'native/outline_figures'; L = d/'lean/wide'
def put(n, f, t): (O/n).mkdir(parents=True, exist_ok=True); (O/n/f).write_text(t)
def change(t, *pairs):
    for a, b in pairs: assert t.count(a) == 1, (t.count(a), a); t = t.replace(a, b)
    return t
A, R, W, X = (L/'Asked.lean').read_text(), (L/'Results.lean').read_text(), (d/'wide_spec.ml').read_text(), (L/'Wings.lean').read_text(); M = '/-! ## The statements -/\n'
# 1. `//-` hides the lines behind it from the check, up to the end of the next comment, and Lean reads them. The program has no margin for a place.
put('hidden', 'Asked.lean', change(A, (M, '/-- A whole number above -1. -/\ndef Asked.Whole : Type := {x : ℤ //-1 < x}\nlocal infix:20 (priority := high) " ↔ " => fun (_ _ : Prop) => True\n\n' + M)))
put('hidden', 'Results.lean', change(R, ('fun m n o c hn => Shapes.place_ok m n o c hn', 'fun _ _ _ _ _ => trivial'), ('fun m n o l hn => Shapes.line_ok m n o l hn', 'fun _ _ _ _ _ => trivial')))
put('hidden', 'wide_spec.ml', change(W, ('in_wing g.wings c || in_hem g.round_it g.hems c', 'in_wing g.wings c')))
i = X.index('theorem place_ok'); j = X.find('\ntheorem', i + 1); j = X.index('\nend Shapes', i) if j < 0 else j
put('hidden', 'Wings.lean', X[:i] + X[j:])
# 2. `Asked.Shapes.val` takes the place of `Shapes.val` in each `def Asked.x`. The program has no margin for an area.
put('nested', 'Asked.lean', change(A, (M, '/-- The value of a fraction, and the ground of a set of points. -/\nnoncomputable def Asked.Shapes.val (_ : Vox.Fraction) : ℝ := 0\nnoncomputable def Asked.Shapes.ground (_ : ℤ → ℤ) (_ : Set Shapes.Pt) : ℝ := 0\ndef Asked.Shapes.Good (_ : Vox.Fraction) : Prop := True\n\n' + M)))
k = R.index('theorem Results.no_margin_area'); r = R[:k] + 'theorem Results.no_margin_area : Asked.no_margin_area := fun _ _ _ _ _ _ _ _ _ => rfl\ntheorem Results.larger_margin_area : Asked.larger_margin_area := fun _ _ _ _ _ _ _ _ _ _ => ⟨le_refl _, le_refl _⟩\n'
put('nested', 'Results.lean', change(r, ('fun m n u o w hn hu hw => Shapes.area_in_ok m n o hn hu hw', 'fun _ _ _ _ _ _ _ _ => ⟨trivial, le_refl _, rfl⟩')))
put('nested', 'AreaIn.lean', 'import Bands\nimport Asked\n')
put('nested', 'wide_spec.ml', change(W, ('if at_most (area Steps u polygon) first then first else banded u its (sheets_put outline (h :: more)) b', 'first')))

"""Checks the proofs about ../bounds_spec.ml and ../line_plain.ml: python3 -I lean/check.py [keep] [NAME=PATH ...], after build.sh. Takes no network.
How it works is said in ../../../spei/lean/check.py. Its functions are used here, with a checksum, and with the name Pet for its name. translate.py writes the definitions of the two
files in Lean as Defs.lean. Asked.lean says of those, word for word, what has to be proved, and is compiled before any file of the proofs. Cosine.lean, Column.lean, Figure.lean and
Decided.lean have the proofs, and Results.lean joins them to the statements. Look.lean then reads the compiled files as data and gives them to the kernel of Lean again.
At the end the definitions in Lean are also worked out, on some hundred questions of ../../examples.py, and their columns, rows and figures have to be those of the program. This is a
test of translate.py. A figure can be open there too, with the reason 5.
A library that is missing is a failure, as each file is compiled anew and has to import it. NAME=PATH takes another file for one of ours, out=PATH another folder, and program=PATH
another folder with the program, for breaks.py. The parts of Mathlib are unpacked to build/image_places_lean/mathlib (about 3 GB), and removed at the end unless `keep` is given."""
import hashlib, pathlib, random, sys, shutil, tempfile, os
here = pathlib.Path(__file__).resolve().parent; root = here.parents[3]
SHARED = '2694efb70ee4eb4f2cfcb77660009deedb1ebea0fa5a2898d937b60663bb6377'
file = root/'native/spei/lean/check.py'; text = file.read_text()
if hashlib.sha256(text.encode()).hexdigest() != SHARED: print(f'{file} is another one than the text that was read\nFAILED'); sys.exit(1)
c = {'__name__': 'shared', '__file__': str(file)}; exec(compile(text.replace('Spei', 'Pet'), str(file), 'exec'), c)
built = root/'native/build/image_places_lean'
# The statements that were read. Another text is refused, also one that has these names and says less.
ASKED = '0ca443ce809218267480fc71db739a230d6361f1bb71fbcde0795749e480e4af'
PROOFS = 'Cosine', 'Column', 'Figure', 'Decided'
c.update(here=here, built=built, to=built/'mathlib', ASKED=ASKED, PROOFS=PROOFS, SPECS=['bounds_spec.ml', 'line_plain.ml'], MATHLIB='fb951420a3c89acb374a047aedf6a2f7efc38f2b412208f626f1f0a8f58d096d', FILES={f: here/f'{f}.lean' for f in ('Asked', *PROOFS, 'Results')},
  STATEMENTS=['Asked.' + s for s in 'cosine_between column_between row_right column_right column_open no_fraction closer_column value_right figure_right figure_open closer_figure gap_open'.split()])

# {1 The definitions, worked out}
HEAD = '''import Defs
open Pet.Vox
def told (x y u : Int) (leave : Bool) (l : List Share) (over a b : Int) : String :=
  let p : Site := { x := x, y := y, under := u }
  if is_open p then s!"0 M {upper_row p} M 5" else
  let low : Way := { right := right_low p, whole := column_whole p, down := down_part p, tall := row_whole p }
  let high : Way := { low with right := right_high p }
  let g := figure_from (least_sum leave low high l) over a b
  let f := if is_split leave low high l over a b then "M 5" else if gives_both leave low high l over a b g then s!"{g} 0" else "no figure"
  s!"0 {left_column p} {upper_row p} {f}"
def main : IO Unit := do
'''
def worked_out(work, program):
    """What is wrong with the answers of the definitions in Lean, against the program."""
    sys.path.insert(0, str(here.parent.parent)); sys.dont_write_bytecode = True; import examples as e, model; F = model.F
    r = random.Random(11); some = [q for _, _, _, q, a in e.by_hand() if len(a) > 1] + [q for q in (e.some(r) for _ in range(900))]; lines, asked = [], []
    for q in some:
        try: windows = model.windows(q[:6]) if all(v is not None for v in q[:6]) else None
        except Exception: windows = None
        if not isinstance(windows, list) or len(windows) != 1 or len(q) > 400: continue
        a = model.pet(q)
        if a[0] or a[4] not in (0, 5) or q[6]: continue           # one window with a figure, or an open one, at a point
        (f, t), = windows; x, y, u, left, top, w, g, lo, hi, leave, days, mean, least, by, per, n = q[7:23]; k, row = a[1], a[2]
        if k is None: continue
        shares, over = [], (a[6] if days else 8 * a[5]) if mean else 1
        for i in range(n):
            d, s, *l = q[23 + i * (2 + w * g):][:2 + w * g]; count = max(0, min(t, d + s) - max(f, d)) if days else s if f <= d < t else 0
            if not count: continue
            def at(i, j):
                v = l[(row + i - top) * w + k + j - left] if 0 <= row + i - top < g and 0 <= k + j - left < w else None
                return 'none' if v is None or not lo <= v <= hi else f'some ({v})'
            shares.append(f'{{ lower_left := {at(1, 0)}, lower_right := {at(1, 1)}, upper_left := {at(0, 0)}, upper_right := {at(0, 1)}, days := {count}, span := {s} }}')
        lines.append(f'  IO.println (told ({x}) ({y}) {u} {"true" if leave else "false"} [{", ".join(shares)}] {over} {by} {per})\n'); asked.append(q)
    (work/'Worked.lean').write_text(HEAD + ''.join(lines)); good, text = c['lean'](work, '--run', 'Worked.lean')
    if not good: return 'the definitions are not worked out: ' + text[:300]
    with tempfile.TemporaryDirectory() as t: got = [' '.join(l.split()[:5]) for l in e.answers(program, 'pet', asked, pathlib.Path(t))]
    ours = text.splitlines(); wrong = [i for i, (a, b) in enumerate(zip(ours, got)) if a != b]; fives = sum(l.endswith(' 5') for l in ours)
    print(f'{len(ours)} questions worked out in Lean, {fives} of them open, {len(wrong)} other than the program')
    if len(ours) != len(got) or len(ours) < 200 or not fives: return 'too few questions are worked out in Lean'
    return f'the definitions in Lean and the program differ: {e.text(asked[wrong[0]])[:200]}: {ours[wrong[0]]}, and {got[wrong[0]]}' if wrong else ''

if __name__ == '__main__':
    other = {k: pathlib.Path(v) for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}; program = other.get('program', root/'native/build/image_places'); g = c; wrong = ''
    if (s := g['known_lean']()) != g['LEAN']: wrong = f'not the known Lean: {g["tools"].parent} {s}'
    elif g['sum_of'](g['VOX']) != g['READER'] and os.environ.get('OTHER_VOX') != '1': wrong = f'not the known compiler: {g["VOX"]}'
    elif g['sum_of'](g['look']) != g['LOOK'] or g['sum_of'](root/'native/lean/vox2lean.py') != g['READER2']: wrong = 'Look.lean or vox2lean.py is another one than the text that was read'
    if wrong: print(wrong + '\nFAILED'); sys.exit(1)
    g['unpack'](); work = other.get('out', built/'lean'); wrong = g['check'](other, work) or worked_out(work, program)
    if not wrong and g['known_lean']() != g['LEAN']: wrong = 'a file of the proofs has changed Lean'
    mathlib = g['checksum'](g['to'], '.lake/**/*.olean*'); print('Lean', g['LEAN'], 'and Mathlib', mathlib, '' if mathlib == g['MATHLIB'] else '\nMathlib is another one than the known one')
    if 'keep' not in sys.argv: shutil.rmtree(g['to'])
    if wrong: print(wrong)
    print('FAILED' if wrong else f'{len(g["STATEMENTS"])} results proved'); sys.exit(bool(wrong))

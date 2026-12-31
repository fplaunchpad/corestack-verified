"""Checks in Lean what the area of a zone is: python3 lean/check.py [keep] [again] [breaks]. Takes no network.

It checks the proofs of ../../../overlaps/lean first, with the script of that folder, and then Zone.lean. The definitions come from the program: the translator of
native/overlaps writes area_spec.ml in Lean, and behind it ../zone_area.ml, without its first `open Bigint` and with the names of area_spec.ml as they are there.
The parts of Mathlib that are needed are unpacked from ~/.cache/mathlib to build/onset_rain_lean/mathlib (3 GB), and removed at the end unless `keep` is given.
With `again` the proofs of native/overlaps are those of the run before, which had `keep`. With `breaks` each of the mistakes below is made in zone_area.ml, or in a copy of area_spec.ml, and Lean has to reject it.
Then come the changes of SAID, with statements that mean something else for Lean than for a reader or that say less, and proofs that fit: Lean finds nothing wrong there, and the comparison with Said.txt has to.
At the end ../../../lean/look.py compares what the theorems of Zone.lean and the translated definitions say, as Lean has read them, with Said.txt. After a wanted change
the new text is said.txt in the folder with the compiled files, to be read before it is kept."""
import importlib.util, pathlib, re, shutil, sys
sys.dont_write_bytecode = True; here = pathlib.Path(__file__).resolve().parent; native = here.parents[2]; built = native / 'build/onset_rain_lean'
s = importlib.util.spec_from_file_location('overlaps_check', native / 'overlaps/lean/check.py'); area = importlib.util.module_from_spec(s); s.loader.exec_module(area)
area.built, area.to = built, built / 'mathlib'; work = built / 'lean'; SPEC = native / 'overlaps/area_spec.ml'; END = 'end Vox\n'
BREAKS = {'the units are changed': ('larger_shape (5Z * v)', 'larger_shape (5Z * u)'), 'a corner is four times as far': ('(5Z * v)', '(20Z * v)'), 'x and y are changed': ('x = k * c.x; y = k * c.y', 'x = k * c.y; y = k * c.x'),
    'the first corner is lost': ('c :: later -> { Area_spec.x = k * c.x; y = k * c.y } :: larger_ring k later', '_ :: later -> larger_ring k later'), 'south and north are the same': ('x = east; y = north', 'x = east; y = south'),
    'the box is in another unit': ('200Z * u * west', '100Z * u * west'), 'square centimetres': ('Area_spec.Degrees', 'Area_spec.Steps'), 'the area of the outline alone': ('(sides_at (200Z', '(larger_shape (5Z * v) outline) (sides_at (200Z'),
    'as much is more': ('b.n * a.d < a.n * b.d', 'b.n * a.d <= a.n * b.d'), 'less is more': ('b.n * a.d < a.n * b.d', 'a.n * b.d < b.n * a.d'), 'the hundredth of a degree is another': ('(2Z * (u * v))', '(4Z * (u * v))'),
    'the holes are lost when there are three or more': ('| r :: later -> larger_ring k r :: larger_part k later', '''| r :: later -> (match later with [] -> larger_ring k r :: larger_part k later | _ :: a -> (match a with [] -> larger_ring k r :: larger_part k later
    | _ :: b -> (match b with [] -> larger_ring k r :: larger_part k later | _ :: _ -> [larger_ring k r])))'''),
    'only the first four corners of a ring count': ('''let[@def] rec larger_part (k : t) (p : Area_spec.corner list list) : Area_spec.corner list list =
  match p with [] -> [] | r :: later -> larger_ring k r''', '''let[@def] cut (r : Area_spec.corner list) : Area_spec.corner list =
  match r with [] -> r | a :: i -> (match i with [] -> r | b :: j -> (match j with [] -> r | c :: m -> (match m with [] -> r | d :: _ -> [a; b; c; d])))
let[@def] rec larger_part (k : t) (p : Area_spec.corner list list) : Area_spec.corner list list =
  match p with [] -> [] | r :: later -> larger_ring k (cut r)'''),
    'the box is higher by one unit': ('y = north }; { Area_spec.x = west; y = north }', 'y = north + 1Z }; { Area_spec.x = west; y = north + 1Z }')}
SHARED = {'south of the equator the strips begin one too late': ('  let j = south / u in', '  let j = if south < 0Z then 0Z - ((0Z - south) / u) else south / u in'),
    'parts behind the first twenty do not count': ('p :: later -> part_edges part p (edges (part + step) step later rest)', 'p :: later -> if 19Z < part then rest else part_edges part p (edges (part + step) step later rest)'),
    'crossings within one part are not looked for': ('    if turn = 0Z then rest\n', '    if turn = 0Z || e.part = f.part then rest\n'), 'the parts behind one that is far away are lost': ('if apart b (part_box p Nothing) then near b later else', 'if apart b (part_box p Nothing) then [] else')}
# Another theorem in the place of the last one of Zone.lean, and what is put in front of it. The sign is hidden there: `//-` begins no comment.
LAST = '''theorem more_than_zero {u v w s e n : ℤ} (hu : 0 < u) (hv : 0 < v) (h1 : w ≤ e) (h2 : s ≤ n) (o : List (List (List Corner))) :
    more (amount u v o w s e n) zero = true ↔ 0 < volume (outline u o ∩ box v w s e n)'''
LEAN_END = '\nend\nend Zone\n'
def instead(front, proof): return [('theorem more_than_zero ', 'theorem more_than_zero_ '), (LEAN_END, f'\n{front} := {proof}{LEAN_END}')]
# NAME: (what is written behind zone_area.ml, changes in Zone.lean). The translator cuts lines by their depth, and drops what stands behind a deep one: the second `more` is not in Lean.
SAID = {'a notation behind //-': ('', instead('/-- A whole number above -1. -/\ndef Whole : Type := {x : ℤ //-1 < x}\nlocal infix:20 (priority := high) " ↔ " => fun (_ _ : Prop) => True\n\n/-- More than nothing. -/\n' + LAST, 'trivial')),
    'a name in a name space of its own': ('', instead('namespace Own\ndef more (_ _ : Fraction) : Bool := false\ndef outline (_ : ℤ) (_ : List (List (List Corner))) : Set Pt := ∅\n' + LAST.replace('more_than_zero', '_root_.Zone.more_than_zero'), 'by simp [more, outline]\nend Own')),
    'a statement says less': ('', [(LAST, LAST.replace(' :\n', ' (_ : u = v) :\n'))]),
    'another comparison behind a deep definition': ('\nlet[@def] deep (x : t) : t = ' + ''.join(f'if x = {i}Z then {i}Z else ' for i in range(17)) + 'x\nlet more (_ : Area_spec.fraction) (_ : Area_spec.fraction) : bool = false\n', [])}


def looked(folder):
    """What is wrong with what Lean has read, by ../../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = native/'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    return look['looked'](area.tools/'lean', [area.to/'.lake/build/lib/lean', *area.to.glob('.lake/packages/*/.lake/build/lib/lean')], folder, ['Defs', 'Ellipsoid', 'Ground', 'AreaDefs', *area.OURS, 'ZoneDefs', 'Zone'], ['Defs', 'AreaDefs', 'ZoneDefs'], re.findall(r'^#print axioms (\S+)', (folder/'Zone.lean').read_text(), re.M), here/'Said.txt')


def zone(text, lean=(here / 'Zone.lean').read_text()):
    """None when all of this text of Zone.lean is proved for this text of zone_area.ml, and else what is wrong."""
    text = re.sub(r'^open Bigint$', '', text, count=1, flags=re.M).replace('Area_spec.', ''); both = work / 'both.ml'; both.write_text(SPEC.read_text() + text)
    base, wrong = area.translated(native / 'overlaps/lean/translate.py', SPEC)
    if base is None: return wrong
    more, wrong = area.translated(native / 'overlaps/lean/translate.py', both)
    if more is None: return 'not translated: ' + wrong
    if not (base.endswith(END) and more.startswith(base[:-len(END)])): return 'the two translations do not fit'
    (work / 'ZoneDefs.lean').write_text('import AreaDefs\nset_option linter.all false\nnamespace Vox\n' + more[len(base) - len(END):]); (work / 'Zone.lean').write_text(lean)
    for name in ('ZoneDefs', 'Zone'):
        said, good = area.lean(work, name)
        if not good: return f'{name}: {said}'
    found = re.findall(r'depends on axioms: \[([^\]]*)\]', said)
    if len(found) != (here / 'Zone.lean').read_text().count('#print axioms') or any(not set(re.split(r',\s*', f)) <= area.PLAIN for f in found): return 'other axioms: ' + said
    return looked(work) or None


area.unpack(); text = (here.parent / 'zone_area.ml').read_text(); wrong = area.own_names() or (None if "again" in sys.argv else area.everything(work)) or zone(text); print(wrong or 'all proved'); bad = bool(wrong)
if 'breaks' in sys.argv and not bad:
    for name, (old, new) in BREAKS.items():
        if old not in text: sys.exit(f'{name}: the text to change is not there')
        changed = text.replace(old, new)
        if name.startswith('the area of the outline'): changed = re.sub(r' \(sides_at \(200Z.*\n', '\n', changed)
        said = zone(changed); good = bool(said) and said.startswith('Zone:') and 'error' in said; bad |= not good
        print(f'{name}: ' + ('Lean, ' + re.search(r'Zone.lean:(\d+)', said)[0] if good else f'NOT REJECTED AS IT SHOULD {said}'), flush=True)
    for name, (old, new) in SHARED.items():
        spec = SPEC.read_text()
        if spec.count(old) != 1: sys.exit(f'{name}: the text to change is not there once')
        other = built / 'other'; shutil.rmtree(other, ignore_errors=True); other.mkdir(); (other / 'area_spec.ml').write_text(spec.replace(old, new))
        said = area.everything(other, spec=other / 'area_spec.ml'); found = re.search(r'(\w+\.lean:\d+):\d+: error', said or ''); bad |= not found; print(f'{name}: ' + ('Lean, ' + found[1] if found else f'NOT REJECTED AS IT SHOULD {said}'), flush=True)
    for name, (behind, changes) in SAID.items():
        lean = (here / 'Zone.lean').read_text()
        for old, new in changes:
            if lean.count(old) != 1: sys.exit(f'{name}: the text to change is not there once')
            lean = lean.replace(old, new)
        said = zone(text + behind, lean); good = 'something else than Said.txt' in (said or ''); bad |= not good; print(f'{name}: ' + (said[:160].replace('\n', ' ') if good else f'NOT REJECTED AS IT SHOULD {said}'), flush=True)
    print(f'{len(BREAKS) + len(SHARED)} mistakes in Lean, {len(SAID)} against Said.txt')
if 'keep' not in sys.argv: shutil.rmtree(area.to)
sys.exit(bad)

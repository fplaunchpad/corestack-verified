"""Checks in Lean what the area of a zone is: python3 lean/check.py [keep] [again] [breaks]. Takes no network.

It checks the proofs of ../../../overlaps/lean first, with the script of that folder, and then Zone.lean. The definitions come from the program: the translator of
native/overlaps writes area_spec.ml in Lean, and behind it ../zone_area.ml, without its first `open Bigint` and with the names of area_spec.ml as they are there.
The parts of Mathlib that are needed are unpacked from ~/.cache/mathlib to build/onset_rain_lean/mathlib (3 GB), and removed at the end unless `keep` is given.
With `again` the proofs of native/overlaps are those of the run before, which had `keep`. With `breaks` each of the mistakes below is made in zone_area.ml, or in a copy of area_spec.ml, and Lean has to reject it."""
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
    'the box is higher by one unit': ('y = north }; { Area_spec.x = west; y = north }', 'y = north + 1Z }; { Area_spec.x = west; y = north + 1Z }')}
SHARED = {'crossings within one part are not looked for': ('    if turn = 0Z then rest\n', '    if turn = 0Z || e.part = f.part then rest\n'), 'the parts behind one that is far away are lost': ('if apart b (part_box p Nothing) then near b later else', 'if apart b (part_box p Nothing) then [] else')}


def zone(text):
    """None when all of Zone.lean is proved for this text of zone_area.ml, and else what is wrong."""
    text = re.sub(r'^open Bigint$', '', text, count=1, flags=re.M).replace('Area_spec.', ''); both = work / 'both.ml'; both.write_text(SPEC.read_text() + text)
    base, wrong = area.translated(native / 'overlaps/lean/translate.py', SPEC)
    if base is None: return wrong
    more, wrong = area.translated(native / 'overlaps/lean/translate.py', both)
    if more is None: return 'not translated: ' + wrong
    assert base.endswith(END) and more.startswith(base[:-len(END)])
    (work / 'ZoneDefs.lean').write_text('import AreaDefs\nset_option linter.all false\nnamespace Vox\n' + more[len(base) - len(END):]); shutil.copy(here / 'Zone.lean', work)
    for name in ('ZoneDefs', 'Zone'):
        said, good = area.lean(work, name)
        if not good: return f'{name}: {said}'
    found = re.findall(r'depends on axioms: \[([^\]]*)\]', said)
    if len(found) != (here / 'Zone.lean').read_text().count('#print axioms') or any(not set(re.split(r',\s*', f)) <= area.PLAIN for f in found): return 'other axioms: ' + said


area.unpack(); text = (here.parent / 'zone_area.ml').read_text(); wrong = area.own_names() or (None if "again" in sys.argv else area.everything(work)) or zone(text); print(wrong or 'all proved'); bad = bool(wrong)
if 'breaks' in sys.argv and not bad:
    for name, (old, new) in BREAKS.items():
        assert old in text, name; changed = text.replace(old, new)
        if name.startswith('the area of the outline'): changed = re.sub(r' \(sides_at \(200Z.*\n', '\n', changed)
        said = zone(changed); good = bool(said) and said.startswith('Zone:') and 'error' in said; bad |= not good
        print(f'{name}: ' + ('Lean, ' + re.search(r'Zone.lean:(\d+)', said)[0] if good else f'NOT REJECTED AS IT SHOULD {said}'), flush=True)
    for name, (old, new) in SHARED.items():
        spec = SPEC.read_text(); assert spec.count(old) == 1, name; other = built / 'other'; shutil.rmtree(other, ignore_errors=True); other.mkdir(); (other / 'area_spec.ml').write_text(spec.replace(old, new))
        said = area.everything(other, spec=other / 'area_spec.ml'); found = re.search(r'(\w+\.lean:\d+):\d+: error', said or ''); bad |= not found; print(f'{name}: ' + ('Lean, ' + found[1] if found else f'NOT REJECTED AS IT SHOULD {said}'), flush=True)
    print(f'{len(BREAKS) + len(SHARED)} mistakes in Lean')
if 'keep' not in sys.argv: shutil.rmtree(area.to)
sys.exit(bad)

"""Checks the proofs about ../../wide_spec.ml: python3 -I lean/wide/check.py [keep] [NAME=PATH ...]. Takes no network.
It is made like ../check.py, whose functions it uses: Asked.lean says what has to be proved and is compiled before the proofs, ../Look.lean then reads the compiled files as data, gives
them to the kernel of Lean again and looks for the theorem of each statement and its axioms.
translate.py writes the definitions of wide_spec.ml in Lean as WideDefs.lean. What they and the statements stand on is that of native/ground and native/overlaps: their two
specifications, their translators and seven of the files of proofs of native/overlaps, each with the known checksum. Of the translator of native/overlaps two versions are known, which
write the same. No name that the translators write themselves, such as `decide` or `Int`, may be defined in the text of Vox, see translate.py, or in one of our files here.
Mathlib is unpacked to native/build/outline_figures/mathlib_wide (about 3 GB), and removed at the end unless `keep` is given. NAME=PATH takes another file for one of ours, out=PATH
another folder and mathlib=PATH another place for the unpacked parts, for breaks.py. A folder of mathlib=PATH is never removed. VOX is the compiler that the translators ask."""
import hashlib, importlib.util, os, pathlib, re, shutil, subprocess, sys
here = pathlib.Path(__file__).resolve().parent; native = here.parents[2]; ground, overlaps = native/'ground', native/'overlaps'
COMMON = '59df9cb0e3a3b76e67660c265a8e87bf88a3655e447a268f0f4eb9e8284d4205'  # ../check.py
KNOWN = {ground/'ground_spec.ml': ['b3276140516589ef1587a20af427d4a0cc839f7d244d8ecb93dfaacf74be454f'], ground/'lean/translate.py': ['02496a503e59ee4aa3d68a7d88e5fae477ab9c1d5061afa3b37fa8b3f04564cc'],
    overlaps/'area_spec.ml': ['6837c3b1c5507e2c3fbae6b2447b1abb6a22f64e4e251432877c7a31483ba0b6'],
    overlaps/'lean/translate.py': ['4c00a7ef4263d1d3cef5224b1ce9a5a3514c081a5e0bcf72766549ec5ef23543', '97c3f5e5403543649ecbc064e2999df18e9289055cf4845fcb81db949bc0bbf4'],
    overlaps/'lean/Sums.lean': ['55d73dfa21639d4eac7b15f4d3551fcc138a6cdcdf86c9cb2f39dd44de376d91'], overlaps/'lean/Order.lean': ['7fb916cf3b1fd55c298bb7c98486245613a5cab391a4412a757ed742caba1a75'],
    overlaps/'lean/Points.lean': ['0011d6cbcc2b771c87f9e101eca6debe634c8b86ee4889e6cd51943601992487'], overlaps/'lean/Section.lean': ['d675398fca90b4b40412341174933f908464cca441749edbe0d034873a42a57d'],
    overlaps/'lean/Strips.lean': ['3b1ddfe87066cc66e7fd7870b409c821aa8522cef4e6beaf3713ee302a320eed'], overlaps/'lean/Cells.lean': ['324a0361f094ff5a84c45939b962be3be76488ded8cea04f73c3a7702991c2be'], overlaps/'lean/Laws.lean': ['94d98364efcd8bc6c36b8caa2d86d46b9a1e399a858073b647876671f5c1246e'],
    ground/'lean/Ellipsoid.lean': ['18a558ab5814da78acd581429e12af0cb2f71f99a231c6bcd6ad1e00dbfd9ebc'], ground/'lean/Ground.lean': ['86239325b30949f479d98a017c030ceed034458309d50d21c79f0aaf007c3a6e']}
MATHLIB = '6b8cc538f837fcea980a7a95d29c53d2921da09c20aae2cfc599888f43be86cf'
# The statements stand on Points and Strips, so these come before them.
BEFORE, AFTER = ['Ellipsoid', 'Ground', 'Sums', 'Order', 'Points', 'Section', 'Strips'], ['Cells', 'Laws']
OURS = ['Hull', 'Margin', 'Places', 'Wings', 'Lines', 'Open', 'Sheets', 'Bands', 'AreaIn', 'Results']
STATEMENTS = ['Asked.' + s for s in ('place_right', 'line_right', 'area_right', 'larger_margin', 'whole_margin', 'no_margin', 'no_margin_area', 'larger_margin_area')]
sum_of = lambda f: hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()
def end(why): print(f'{why}\nFAILED'); sys.exit(1)
if __name__ == '__main__':
    if sum_of(here.parent/'check.py') != COMMON: end('lean/check.py has changed')
    said = importlib.util.spec_from_file_location('common', here.parent/'check.py'); common = importlib.util.module_from_spec(said); said.loader.exec_module(common)
    said = importlib.util.spec_from_file_location('translate', here/'translate.py'); script_ = importlib.util.module_from_spec(said); said.loader.exec_module(script_)
    other = {k: pathlib.Path(v).resolve() for k, _, v in (a.partition('=') for a in sys.argv[1:]) if v}
    if odd := [a for a in sys.argv[1:] if a != 'keep' and a.partition('=')[0] not in ('out', 'mathlib', 'wide_spec.ml', *(f'{f}.lean' for f in ['Asked', *OURS]))]: end(f'not known: {odd}')
    if (sum_ := common.known_lean()) != common.LEAN: end(f'not the known Lean: {sum_}')
    for f, sums in KNOWN.items():
        if sum_of(f) not in sums: end(f'{f} has changed')
    known = {f.stem: f for f in KNOWN if f.suffix == '.lean'}; mine = {f: other.get(f'{f}.lean', here/f'{f}.lean') for f in ['Asked', *OURS]}
    order = ['Defs', 'AreaDefs', 'WideDefs', *BEFORE, 'Asked', *AFTER, *OURS]; common.FILES = known | {f: here/f'{f}.lean' for f in ['Asked', *OURS]}
    common.to = to = other.get('mathlib', common.built/'mathlib_wide'); common.unpack()
    (work := other.get('out', common.built/'lean_wide')).parent.mkdir(parents=True, exist_ok=True); shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    vox = os.environ.get('VOX', str(common.root/'.tools/vox/_install/bin/ocamlopt')); wrong = ''
    for name, script, spec in (('Defs', ground/'lean/translate.py', ground/'ground_spec.ml'), ('AreaDefs', overlaps/'lean/translate.py', overlaps/'area_spec.ml'), ('WideDefs', here/'translate.py', other.get('wide_spec.ml', here.parents[1]/'wide_spec.ml'))):
        r = subprocess.run([sys.executable, '-I', script, vox, spec], capture_output=True, text=True)
        if r.returncode: wrong = wrong or f'{name} not translated: {r.stderr[-600:]}'
        else: (work/f'{name}.lean').write_text(r.stdout)
    for f, p in (known | mine).items(): shutil.copy(p, work/f'{f}.lean')
    names = set() if wrong else {n for d in ('Defs', 'AreaDefs', 'WideDefs') for n in re.findall(r'^def (\S+)', (work/f'{d}.lean').read_text(), re.M)}
    if not wrong and not {'region_of', 'place_in', 'line_in', 'area_in', 'shared', 'cell'} <= names: wrong = 'the definitions of wide_spec.ml are not there'
    for f in mine: wrong = wrong or common.refused(f, (work/f'{f}.lean').read_text(), names | script_.WRITTEN)
    first = order[:order.index('Asked') + 1]; stand = lambda: [(work/f'{f}.olean').read_bytes() for f in first]; asked = []
    for step in order:
        if not wrong:
            good, text = common.lean(work, '-Dlinter.all=false', '-o', f'{step}.olean', f'{step}.lean')
            if not good: wrong = f'{step}: {text[:3000]}'
        if step == 'Asked' and not wrong: asked = stand()
    if not wrong and (asked != stand() or common.known_lean() != common.LEAN): wrong = 'a file of the proofs has changed the statements or Lean'
    if not wrong:
        shutil.copy(here.parent/'Look.lean', work/'Look.lean'); good, text = common.lean(work, '--run', 'Look.lean', *order); print(text, end='')
        if not good or sorted(re.findall(r'^proved: (\S+) by', text, re.M)) != sorted(STATEMENTS) or len(text.splitlines()) != len(STATEMENTS): wrong = 'not each statement of Asked.lean has its theorem'
    mathlib = common.checksum(to, '.lake/**/*.olean*'); print('Lean', common.LEAN, 'and Mathlib', mathlib, '' if mathlib == MATHLIB else '\nMathlib is another one than the known one')
    if 'keep' not in sys.argv and 'mathlib' not in other: shutil.rmtree(to)
    if wrong: end(wrong)
    print(f'{len(STATEMENTS)} results proved')

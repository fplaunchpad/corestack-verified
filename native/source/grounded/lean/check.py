"""Checks Sums.lean on top of the proofs of native/ground: python3 lean/check.py [keep]. Takes no network. The parts
of Mathlib are unpacked to build/grounded/mathlib (3.1 GB), and removed at the end unless `keep` is given. ../../../lean/look.py then
compares what the theorems and the translated definitions say, as Lean has read them, with Said.txt. After a wanted change the new text is said.txt in the folder with the
compiled files, to be read before it is kept."""
import importlib.util, pathlib, shutil, sys; sys.dont_write_bytecode = True
here = pathlib.Path(__file__).resolve().parent; native = here.parents[2]
spec = importlib.util.spec_from_file_location('ground_check', native/'ground/lean/check.py')
ground = importlib.util.module_from_spec(spec); spec.loader.exec_module(ground)
ground.built = native/'build/grounded'; ground.to = ground.built/'mathlib'
RESULTS = 'set_error by_rows sum_those sum_error set_share millionth'.split()
def axioms(folder, results=here/'Results.lean'):
    """Results.lean has each statement word for word, and the proofs rest on the axioms of Lean and Mathlib alone."""
    (folder/'Axioms.lean').write_text('import Sums\n'+results.read_text()+''.join(f'#print axioms Ground.{r}\n' for r in RESULTS))
    r = ground.run(folder, 'Axioms.lean'); text = r.stdout+r.stderr
    found = ground.re.findall(r'depends on axioms: \[([^\]]*)\]', text)
    good = len(found) == len(RESULTS) and all(set(ground.re.split(r',\s*', f)) <= ground.PLAIN for f in found)
    return '' if r.returncode == 0 and good else text
def looked(folder):
    """What is wrong with what Lean has read, by ../../../lean/look.py. Its text is read, so that no compiled file can stand for it."""
    path = native/'lean/look.py'; look = {'__name__': 'look', '__file__': str(path)}; exec(compile(path.read_text(), str(path), 'exec'), look)
    return look['looked'](ground.tools/'lean', [ground.to/'.lake/build/lib/lean', *ground.to.glob('.lake/packages/*/.lake/build/lib/lean')], folder, ['Defs', 'Ellipsoid', 'Ground', 'Sums'], ['Defs'], [f'Ground.{r}' for r in RESULTS], here/'Said.txt')
if __name__ == '__main__':
    ground.unpack(); work = ground.built/'lean'; shutil.rmtree(work, ignore_errors=True); work.mkdir(parents=True)
    defs, wrong = ground.translate(native/'ground/ground_spec.ml')
    if defs is None: sys.exit(wrong)
    (work/'Defs.lean').write_text(defs); shutil.copy(here/'Sums.lean', work)
    for f in ('Ellipsoid', 'Ground'): shutil.copy(native/f'ground/lean/{f}.lean', work)
    for step in ('Defs', 'Ellipsoid', 'Ground', 'Sums'):
        wrong = ground.lean(work, step)
        if wrong: print(wrong); sys.exit(f'{step}.lean FAILED')
    wrong = axioms(work) or looked(work)
    if 'keep' not in sys.argv: shutil.rmtree(ground.to)
    if wrong: print(wrong); sys.exit('other statements or axioms')
    print('proved:', ', '.join(RESULTS))

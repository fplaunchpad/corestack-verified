"""Shared by the scripts of this folder. Runs functions of CoRE Stack at revision 800ff992 (read with `git show`, nothing of its
code is stored here) and the proved programs in native/build, and counts what is compared."""
import ast, importlib.util, json, logging, math, os, random, subprocess, sys, types, warnings
from fractions import Fraction as Q
from pathlib import Path
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')
ROOT = Path(__file__).resolve().parents[3]
CODE, BUILD, REVISION = ROOT / '.tools/core-stack-backend', ROOT / 'native/build', '800ff992'
if len(sys.argv) != 2: sys.exit('usage: SCRIPT SCRATCH_FOLDER')
TMP = Path(sys.argv[1]).resolve(); os.makedirs(TMP, exist_ok=True)
nan = float('nan')
quiet = logging.getLogger('quiet'); quiet.addHandler(logging.NullHandler()); quiet.propagate = False


def source(path): return subprocess.run(['git', '-C', str(CODE), 'show', f'{REVISION}:{path}'], capture_output=True, text=True, check=True).stdout


def pull(path, names=None, **given):
    """The functions, classes and constants with these names, or all functions and plain constants."""
    def name(n):
        if isinstance(n, (ast.FunctionDef, ast.ClassDef)): return n.name
        if isinstance(n, ast.Assign) and isinstance(n.targets[0], ast.Name): return n.targets[0].id
    nodes = [n for n in ast.parse(source(path)).body if (name(n) in names if names else isinstance(n, ast.FunctionDef))]
    if names: assert {name(n) for n in nodes} == set(names), set(names) - {name(n) for n in nodes}
    for n in nodes:
        if isinstance(n, ast.FunctionDef): n.decorator_list = []
    space = dict(logger=quiet, math=math, print=lambda *a, **k: None, os=os, json=json); space.update(given)
    exec(compile(ast.Module(nodes, []), path, 'exec'), space)
    return space


def run(program, *files, stdin=None):
    r = subprocess.run([str(BUILD / program), *map(str, files)], input=stdin, capture_output=True, text=True)
    assert r.returncode == 0, (program, r.returncode, r.stderr[:300])
    return r.stdout


def lines(program, questions):
    """Programs with IN and OUT, one question on a line. Gives the words of each answer."""
    (TMP / 'in').write_text('\n'.join(' '.join(map(str, q)) for q in questions) + '\n')
    run(program, TMP / 'in', TMP / 'out')
    out = (TMP / 'out').read_text().split('\n')[:-1]
    assert len(out) == len(questions), (len(out), len(questions))
    return [l.split() for l in out]


def near(q): return math.floor(Q(q) + Q(1, 2))


def whole(v, unit):
    """A number as a sheet shows it, in whole units; an error when that is not exact."""
    q = Q(repr(float(v))) * unit
    assert q.denominator == 1, (v, unit)
    return q.numerator


class Tally:
    """Counts the comparisons of one kind and keeps the first that differ."""
    def __init__(self, name): self.name, self.n, self.bad, self.worst, self.first = name, 0, 0, 0, []
    def equal(self, a, b, what=''):
        self.n += 1
        if a != b:
            self.bad += 1
            if len(self.first) < 3: self.first.append((what, a, b))
    def close(self, a, b, limit, what=''):
        d = abs(a - b); self.n += 1; self.worst = max(self.worst, d)
        if not d <= limit:
            self.bad += 1
            if len(self.first) < 3: self.first.append((what, a, b))
    def say(self):
        print(f'{self.name}: {self.n} compared, {self.bad} differ' + (f', largest difference {float(self.worst):.3g}' if self.worst else ''))
        for f in self.first: print('     ', *f)


def layer(path): return json.load(open(BUILD / path))['features']
def shed_file(): return BUILD / 'india/watersheds.json'


class Book:
    """Sheets in memory in the place of an Excel file: what the readers of the reports give back."""
    def __init__(self, **sheets):
        import pandas as pd
        self.sheets = {k: pd.DataFrame(v) for k, v in sheets.items()}; self.sheet_names = list(self.sheets)
    def read(self, path=None, name=None, **k): return self.sheets[name or k['sheet_name']].copy()


def published(names):
    """The sheets that CoRE Stack's own writers make of the published layers of Chintamani, two decimals each."""
    import pandas as pd
    made, t = {}, 'chik_ballapur_chintamani'
    keys = type('Keys', (dict,), {'__missing__': lambda s, k: k})()
    S = pull('stats_generator/utils.py', None, pd=pd, EXCEL_SHEET_BY_KEY=keys)
    keep = pd.DataFrame.to_excel; pd.DataFrame.to_excel = lambda df, w, sheet_name, index: made.__setitem__(sheet_name, df.reset_index(drop=True))
    try:
        f = lambda p: json.load(open(BUILD / p))
        if 'terrain' in names:
            S['create_excel_for_terrain'](f('terrain-scout/published/cluster.json'), None, None)
            S['create_excel_for_terrain_lulc_slope'](f('terrain-scout/published/lulc_slope.json'), None, None)
            S['create_excel_for_terrain_lulc_plain'](f('terrain-scout/published/lulc_plain.json'), None, None)
        if 'crops' in names:
            S['create_excel_crop_inten'](f(f'pipelines/B/crop_intensity.{t}_intensity.json'), None, None, 2017, 2025)
            S['create_excel_crop_drou'](f(f'pipelines/B/drought.{t}_drought.json'), None, None, 2017, 2025)
            S['create_excel_for_swb'](f(f'pipelines/A/swb.surface_waterbodies_{t}.json'), None, None, 2017, 2025)
    finally: pd.DataFrame.to_excel = keep
    proper = {k.lower(): k for k in ('croppingIntensity_annual', 'croppingDrought_kharif', 'surfaceWaterBodies_annual')}
    return {proper.get(k, k): v for k, v in made.items()}

"""Changes every comparison, number, operator, season and field of the definitions, one at a time,
and asks what notices: Vox with the second description or another law, or the tests. The code is
left out, and the changed definition itself is run, so this also stands for the same mistake made in
definition and code.

    sweep.py [FILTER]        needs build.sh first; about 20 minutes for all"""
import collections, pathlib, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent/'build/water/obj'
FILES = ('water_spec', 'water_valid', 'water_laws', 'water_accept', 'water_second', 'water_refused', 'water_figures', 'water_whole', 'water_text')
QUICK = '-smt-assume-verified'
SWAPS = [(r' <= ', [' < ']), (r' < ', [' <= ']), (r' <> ', [' = ']), (r'(?<=[\w)]) = (?=-?[\w(])', [' <> ']),
 (r' && ', [' || ']), (r' \|\| ', [' && ']), (r'\bnot ', ['']), (r'(?<![\w.])\d[\d_]*Z?\b', None),
 (r'\bKharif\b', ['Rabi']), (r'\bRabi\b', ['Zaid', 'Kharif']), (r'\bZaid\b', ['Rabi']), (r'\bEverywhere\b', ['(Held 1)']),
 (r'\bSeen y\b', ['Unseen y']), (r'Bigint\.add', ['Bigint.sub']), (r'Bigint\.sub', ['Bigint.add']), (r'\bmore (?=\d|\()', ['not @@ more ']),
 (r'l\.kr\b', ['l.k', 'l.krz']), (r'l\.krz\b', ['l.kr']), (r'l\.k\b', ['l.kr']), (r'l\.area\b', ['l.k']), (r'l\.given\b', ['l.whole']), (r'l\.whole\b', ['l.given']),
 (r'(?<=[a. ])\.?only_kharif\b', None), (r'c\.double\b', ['c.triple']), (r'c\.triple\b', ['c.double']), (r'c\.only_kharif\b', ['c.only_other']), (r'c\.only_other\b', ['c.only_kharif']),
 (r'\(w - 1\)', ['0']), (r'\(b - 1\)', ['0', 'b']), (r'x\.holder\b', ['x.body']), (r'i\.watersheds\b', ['i.years']), (r'\ba\.extent\b', ['(look a (Area (Kharif, 0)))']),
 (r'\bi\.(gaps|split|base|bare)\b', None), (r'a\.kharif\b', ['a.rabi']), (r'a\.rabi\b', ['a.zaid']), (r'a\.zaid\b', ['a.rabi'])]
def mutants(name):
    s = (here/f'{name}.ml').read_text(); hidden = [m.span() for m in re.finditer(r'\(\*.*?\*\)|\[@@decreases.*?\n|^type .*?(?=\n\n)', s, re.S | re.M)]
    for pattern, new in SWAPS:
        for m in re.finditer(pattern, s):
            if any(a <= m.start() < b for a, b in hidden): continue
            whole = s[s.rfind('\n', 0, m.start()) + 1:s.index('\n', m.start())]
            if whole.lstrip().startswith('let j :') or (m.group(0) == ' = ' and re.match(r'\s*let|.*=$', whole) and s[:m.end()].rstrip().endswith('=') and (whole.lstrip().startswith('let') and whole.index(' = ') == m.start() - s.rfind('\n', 0, m.start()) - 1)): continue
            line = s[:m.start()].count('\n') + 1; old = m.group(0)
            if new is None:
                if old[0].isdigit():
                    z = 'Z' if old.endswith('Z') else ''; v = int(old.rstrip('Z').replace('_', '')); options = [f'{v + 1}{z}'] + ([f'{v - 1}{z}'] if v else [])
                elif old.startswith('i.'): options = [f'i.{o}' for o in ('gaps', 'split', 'base', 'bare') if o != old[2:]]
                else: continue
            else: options = new
            for o in options: yield name, line, old.strip(), o.strip(), s[:m.start()] + o + s[m.end():]
def run(args, t): return subprocess.run(args, cwd=t, capture_output=True, text=True, stdin=subprocess.DEVNULL)
def judge(mutant):
    name, line, old, new, text = mutant; voxc = str(here.parent/'areas/voxc')
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t)
        for f in built.iterdir():
            if f.stem in ('values', 'rounding') and f.suffix != '.ml': shutil.copy(f, t)
        for f in (*FILES, 'run'): shutil.copy(here/f'{f}.ml', t)
        (t/f'{name}.ml').write_text(text)
        s = (t/'run.ml').read_text(); assert 'Water_kernel.answer_of i' in s
        (t/'run.ml').write_text(s.replace('Water_kernel.answer_of i', 'Water_valid.answer i'))
        # the second description first, with the laws that it uses taken as proved, and then these laws;
        # the files after them are compiled again, to be linked
        for f, *skip in [('water_spec',), ('water_valid',), ('water_laws', QUICK), ('water_accept', QUICK), *((f,) for f in FILES[4:]), ('water_laws',), ('water_accept',), *((f, QUICK) for f in FILES[4:])]:
            r = run([voxc, *skip, '-c', f + '.ml'], t)
            if r.returncode:
                if 'could not be proved' not in r.stdout + r.stderr: return 'does not compile'
                return 'definition refused' if f in FILES[:2] else 'second description' if f in FILES[4:6] else 'law'
        r = run([voxc, *(f + '.cmx' for f in ('values', 'rounding', *FILES)), 'run.ml', '-o', 'p'], t)
        if r.returncode: return 'does not compile'
        try: r = subprocess.run([sys.executable, str(here/'test.py'), '1500', str(t/'p')], capture_output=True, text=True, timeout=120)
        except subprocess.TimeoutExpired: return 'test'
        return 'test' if r.returncode else 'NOT NOTICED'
if __name__ == '__main__':
    todo = [m for n in ('water_spec', 'water_valid') for m in mutants(n)]
    if len(sys.argv) > 1: todo = [m for m in todo if sys.argv[1] in f'{m[0]}:{m[1]}:']
    seen = collections.Counter()
    with ThreadPoolExecutor(3) as pool:
        for m, verdict in zip(todo, pool.map(judge, todo)):
            seen[verdict] += 1; print(f'{verdict:18} {m[0]}:{m[1]}: {m[2]} -> {m[3]}', flush=True)
    print(len(todo), dict(seen)); sys.exit(seen['NOT NOTICED'] > 0)

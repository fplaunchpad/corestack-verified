"""Changes one token of the definition at a time, with a program that follows the change.

python3 suitability/tokens.py [PART OF]   Every PART-th change of OF. Run build.sh first.

A mistake in a definition is proved along with the code that makes it. Here the code is
replaced by a slow program that calculates what the definition says and nothing else, so it
follows every change. A change is caught by a proof when a law does not compile. When all
laws do, the examples (edges.ml) and 300 random cases (test.py) are run against the
rule in Python. The changed line, and who caught it, goes to build/suitability/tokens.txt."""
import collections, pathlib, random, re, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).parent.resolve()
sys.path.insert(0, str(here))
import test
from rule import solve, flat, read
out = here.parent / 'build/suitability'; built = out / 'objects'; voxc = str(here.parent / 'areas/voxc')
OLD = ['products', 'near_laws', 'laws']                     # the laws of version 1
NEW = ['faults', 'meaning', 'scores', 'places']
PLAIN = '(* The same names in plain numbers.', '(* The class is 0 or 1. *)'   # laws inside spec.ml

SLOW = '''open Spec
let search n good (s : scale) =
  let r = ref (99, 99) in
  for q = 10_000 downto -1 do for v = -1 to 1 do if is_verdict s n good v q then r := (v, q) done done;
  !r
let answer (i : input) (s : site) : answer =
  let suitable, confidence = search (divisor i s) (number i s Suitable) i.choices.scale in
  { suitable; confidence; aridity_name = Levels.level aridity_names s.mean_aridity; aspect_name = direction s.mean_aspect }
let rows w h (f : int -> int -> figures) : figures iarray iarray =
  (Iarray.init : int -> local_ (int -> figures iarray) -> figures iarray iarray) h (fun y ->
    (Iarray.init : int -> local_ (int -> figures) -> figures iarray) w (fun x -> f x y))
let run (i : input) : result =
  if acceptable i then { accepted = true; pixels = rows (width i) (height i) (fun x y -> figures i x y);
    answers = (Iarray.init : int -> local_ (int -> answer) -> answer iarray) (Iarray.length i.sites) (fun k -> answer i (Iarray.get i.sites k)) }
  else { accepted = false; pixels = [: :]; answers = [: :] }
'''

NEXT = {'<': ['<='], '<=': ['<'], '>': ['>='], '>=': ['>'], '=': ['<>'], '<>': ['='], '&&': ['||'], '||': ['&&'],
        '+': ['-'], '-': ['+'], '*': ['+'], 'not': [''], 'true': ['false'], 'false': ['true']}
FAMILIES = ['rain temperature aridity evapotranspiration', 'topsoil_ph topsoil_carbon topsoil_cec topsoil_density',
            'subsoil_ph subsoil_carbon subsoil_cec subsoil_density', 'elevation slope aspect ndvi', 'road stream settlement',
            'topsoil_texture subsoil_texture drainage water', 'Best Worst No_label', 'Lowest Latest No_class', 'Accept Refuse',
            'Every With_class Suitable', 'Leave Count', 'Five Two Wanted', 'roads streams', 'areas small_areas', 'width height',
            'climate topsoil subsoil rooting', 'soil final', 'topography distances', 'climate_of soil_of topography_of ecology_of distances_of',
            'topsoil_of subsoil_of rooting_of', 'missing unknown', 'x y', 'a b', 'i j', 'w h', 'n good', 'above bounds', 'From_to', 'Below Above',
            'measured codes', 'road_label stream_label settlement_label', 'mean_aridity mean_aspect', 'suits land_class', 'state suits',
            'aridity_names directions', 'suitable confidence', 'pixels answers', 'tests otherwise', 'ranges wanted', 'tables lines', 'below equal_to']
for f in FAMILIES:
    l = f.split()
    for k, t in enumerate(l):
        if len(l) > 1: NEXT.setdefault(t, []).append(l[(k + 1) % len(l)])
EXTRA = {'c': ['b'], 'd': ['c'], 'e': ['d']}
NEXT.update(EXTRA)


def changes(s):
    """The places in the bodies of the definitions, without comments, types and measures."""
    hide = lambda m: re.sub(r'[^\n]', ' ', m.group(0))
    t = re.sub(r'\(\*.*?\*\)', hide, s, flags=re.S)
    t = re.sub(r'\[@@decreases[^\n]*', hide, t)
    t = re.sub(r'\{[^{}\n]*\|[^{}\n]*\}', hide, t)
    found = []
    blocks = list(re.finditer(r'^let(\[@def\][^\n]*| aridity_names| directions)', t, re.M))
    module = list(re.finditer(r'^  let\[@def\]', t, re.M))
    for b in blocks + module:
        end = re.compile(r'\n\n|\n(?=let|type|module|\(\*)|\nend|\n  let').search(t, b.end())
        end = end.start() if end else len(t)
        # the body begins after the "=" that ends the header
        depth, k = 0, b.start()
        while k < end:
            depth += t[k] in '([{'; depth -= t[k] in ')]}'
            if t[k] == '=' and depth == 0 and t[k - 1] == ' ': break
            k += 1
        name = re.search(r'(?:let\[@def\](?: rec)?|let) (\w+)', t[b.start():]).group(1)
        for m in re.finditer(r"[A-Za-z_][\w']*|\d[\d_]*|<=|>=|<>|&&|\|\||->|[<>=+*-]", t[k + 1:end]):
            w, at = m.group(0), k + 1 + m.start()
            if w[0].isdigit():
                n = int(w.replace('_', '')); new = [str(n + 1), str(n - 1)] if n else ['1']
            else: new = NEXT.get(w, [])
            for x in new: found.append((name, at, w, x))
    return found


def proof(t, m):
    r = subprocess.run([voxc, '-O3', '-c', m + '.ml'], cwd=t, capture_output=True, text=True, timeout=600)
    e = r.stdout + r.stderr
    if not r.returncode: return 'ok'
    if not re.search('could not be proved|resource limit|does not decrease|[Tt]ermination|solver', e): return 'other: ' + e[-300:]
    at = [int(n) for n in re.findall(r'line (\d+)', e)] or [int(n) for n in re.findall(r'lines (\d+)', e)]
    law = re.findall(r'^ *let (?:rec )?\(?(\w+)', '\n'.join((t / f'{m}.ml').read_text().split('\n')[:at[0]]), re.M)[-1] if at else ''
    return ('gave up' if 'resource limit' in e else 'proof') + ' of ' + law


def random_cases(n):
    r = random.Random(41); l = []
    for _ in range(n):
        case = test.make(r)
        if case['inside'] and r.random() < .35: case = test.spoil(r, case)
        l.append((flat(case).tobytes(), solve(case), len(case['inside']), len(case['inside'][0]) if case['inside'] else 0, len(case['sites'])))
    return l


def tests(t):
    link = [m + '.cmx' for m in ('vox_sequence', 'vox_int_sequence', 'vox_iarray', 'borrow_iarray', 'values', 'rounding', 'levels', 'shares', 'fill', 'spec', 'whole', 'default')]
    (t / 'whole.ml').write_text(SLOW)
    for m in ('run', 'edges'): shutil.copy(here / f'{m}.ml', t)
    for a in (['-c', 'whole.ml'], ['-c', 'default.ml'], ['-I', '+unix', 'unix.cmxa', *link, 'run.ml', '-o', 'run'], [*link, 'edges.ml', '-o', 'edges']):
        r = subprocess.run([voxc, '-O3', *a], cwd=t, capture_output=True, text=True)
        if r.returncode: return 'tests do not build: ' + (r.stdout + r.stderr)[-300:]
    try:
        e = subprocess.run([str(t / 'edges')], capture_output=True, timeout=120).returncode
        bad = 0
        for data, want, h, w, n in CASES:
            (t / 'in').write_bytes(data)
            if subprocess.run([str(t / 'run'), 'in', 'out'], cwd=t, capture_output=True, timeout=60).returncode: bad += 1; continue
            bad += read(str(t / 'out'), w, h, n) != (None if want is None else ([list(map(tuple, row)) for row in want[0]], want[1]))
    except subprocess.TimeoutExpired: return 'tests'
    return 'examples' if e else 'random cases' if bad else 'nothing'


def one(change):
    name, at, a, b = change
    s = SPEC[:at] + b + SPEC[at + len(a):]
    line = s[s.rfind('\n', 0, at) + 1:s.find('\n', at)].strip()
    with tempfile.TemporaryDirectory(dir=out) as d:
        t = pathlib.Path(d)
        for f in built.iterdir():
            if f.suffix in ('.cmi', '.cmx', '.o') and f.stem not in ['spec', 'near', 'pixel', 'whole', 'default', 'run', 'edges'] + OLD[1:] + NEW: shutil.copy(f, t)
        for m in OLD + NEW + ['default']: shutil.copy(here / f'{m}.ml', t)
        head, rest = s.split(PLAIN[0]); short = head + PLAIN[1] + rest.split(PLAIN[1])[1]
        (t / 'spec.ml').write_text(short)
        r = proof(t, 'spec')
        if r.startswith('other'): return change, line, 'no program', r
        if r != 'ok': return change, line, 'definition', r
        for m in OLD[1:]:
            r = proof(t, m)
            if r != 'ok': return change, line, 'version 1', m + ' ' + r
        (t / 'spec.ml').write_text(s)
        for m in ['spec'] + OLD[1:] + NEW:
            r = proof(t, m)
            if r != 'ok': return change, line, 'version 2', m + ' ' + r + ' | without it: ' + (tests(t) if WITHOUT else '')
        return change, line, 'left', tests(t)


SPEC = (here / 'spec.ml').read_text(); CASES = random_cases(300); WITHOUT = True
if __name__ == '__main__':
    all_ = changes(SPEC)
    if len(sys.argv) > 2: all_ = all_[int(sys.argv[1])::int(sys.argv[2])]
    print(len(all_), 'changes', flush=True)
    count = collections.Counter()
    with open(out / 'tokens.txt', 'w') as f, ThreadPoolExecutor(2) as pool:
        for (name, at, a, b), line, who, more in pool.map(one, all_):
            count[who, more.split('without it: ')[-1] if who == 'version 2' else more if who == 'left' else ''] += 1
            print(f'{who} | {more} | {name}: {a} -> {b or "nothing"} | {line}'.replace('\n', ' '), file=f, flush=True)
    for k, n in sorted(count.items()): print(n, *k)

"""Deliberate mistakes. Vox has to reject those in CHANGES, with a proof that fails. Those in LEFT are made in the definition, or in
the definition and the code together, and no proof here can see them: edges.ml or second.py has to. Those in RUNNER are for the
part that is not proved. Needs build.sh first, and Python with rasterio for the comparison.
usage: breaks.py [PART OF A NAME]"""
import pathlib, shutil, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor
here = pathlib.Path(__file__).resolve().parent; built = here.parent / 'build/landforms'
S, R, M, K, L, W, H = 'landforms_spec', 'ring', 'measure', 'limits', 'landforms', 'landforms_laws', 'handover'
CHANGES = {
 # rings
 'code: half a disc is one place too wide': (R, '(sum + (look q g t (r + m) (i + o + 1)', '(sum + (look q g t (r + m) (i + o + 2)'),
 'code: the west end is left out': (R, '- look q g t (r + m) (i - o)))', '- look q g t (r + m) (i - o + 1)))'),
 'code: the small disc is not taken away': (R, 'large r i (-k.outer) 0 - disc q g t k.inner k.outer small r i (-k.outer) 0', 'large r i (-k.outer) 0'),
 'code: running sums are not checked': (R, '  if get a k <> now then false\n  else if', '  if'),
 'code: half the widths are not checked': (R, 'o = h && o <= w && check_halved', 'o <= w && check_halved'),
 'code: a missing height counts as 0': (R, 'if is_height h then (match q with Cells -> 1 | Heights -> h) else 0\n\nlet rec (check_summed', '(match q with Cells -> 1 | Heights -> if is_height h then h else 0)\n\nlet rec (check_summed'),
 'code: beyond the east edge there is nothing to add up': (R, "let k' = if k < w then k else w in", "let k' = if k < w then k else 0 in"),
 'definition: the inner circle belongs to the ring': (S, '&& not (Exact.within k.inner dy dx)', '&& not (Exact.within (k.inner - 1) dy dx)'),
 'definition: rows count from the pixel down': (S, 'let[@def] rec ring_rows (q : count) (g : grid) (k : ring) (r : int) (i : int) (m : int) =\n  if -k.outer <= m', 'let[@def] rec ring_rows (q : count) (g : grid) (k : ring) (r : int) (i : int) (m : int) =\n  if 0 <= m'),
 # positions
 'code: mean less height': (M, 'let v = 10_000 * h + q in', 'let v = q - 10_000 * h in'),
 'code: rounded down': (M, 'let q = Rounding.divide Rounding.Nearest n cells in', 'let q = Rounding.divide Rounding.Down n cells in'),
 'code: millimetres': (M, 'let n = -10_000 * sum in', 'let n = -1_000 * sum in'),
 'code: a ring without heights has the mean 0': (M, 'end else begin ghost_ (is_position_def g k r i (none ())); none () end\n  end', 'end else begin ghost_ (is_position_def g k r i 0); 0 end\n  end'),
 'definition: halves go down': (S, '<= 20_000Z * (of_int cells * of_int h - of_int sum) + of_int cells\n', '< 20_000Z * (of_int cells * of_int h - of_int sum) + of_int cells\n'),
 # sums, spread and places
 'code: missing values are counted': (M, '    if v = none () then row_scan g r (i + 1) n s q\n', '    if v = none () then row_scan g r (i + 1) (Bigint.add n 1Z) s q\n'),
 'code: squares are not squares': (M, '(Bigint.add q (Bigint.mul b b))', '(Bigint.add q b)'),
 'code: the first row is left out': (M, 'scan g 0 0Z 0Z 0Z', 'scan g 1 0Z 0Z 0Z'),
 'code: low without equality': (L, 'if t <= c.low then Low else if c.high <= t then High else Middle\n\nlet (class_of', 'if t < c.low then Low else if c.high <= t then High else Middle\n\nlet (class_of'),
 'code: the two scales exchanged': (L, 'let q = place_at l limit cl u in', 'let q = place_at l limit cl t in'),
 'code: the search stops too early': (M, 'if b = a + 1 then b\n', 'if b <= a + 2 then b\n'),
 'definition: the variance has the wrong sign': (S, 'n * squares - sum * sum', 'sum * sum - n * squares'),
 'definition: a low pixel can lie above a middle one': (S, 'a < 0Z || a * a < c * c * v', 'a < 0Z || a * a > c * c * v'),
 # the limit
 'code: the limit is not checked': (L, 'match l with Fixed _ -> true | Relief -> Limits.check_limit relief shown', 'true'),
 'definition: any limit that is enough': (S, '  && (l.k = 3000 || (is_tenth_power (2999 - l.k) l.before && not (deviates_at_most heights l.before)))', ''),
 'definition: any limit that is not too large': (S, '  && (l.k = 300 || deviates_at_most heights l.step)\n', ''),
 # slope and classes
 'code: east for south': (L, 'let y = length_of south r in', 'let y = length_of east r in'),
 'code: the pixel itself for its neighbour': (L, 'let b = value heights r (i - 1) in', 'let b = value heights r i in'),
 'code: a missing neighbour is not noticed': (L, 'if is_height a && is_height b && is_height c && is_height d then', 'if is_height a && is_height b && is_height c then'),
 'code: outside is without a landform': (L, 'if value zone r i <> 1 then 15', 'if value zone r i <> 1 then 14'),
 'code: one missing position is enough': (L, 'if t = none () || u = none () then 14', 'if t = none () && u = none () then 14'),
 'definition: ridges and valleys exchanged': (S, '  | High, Low -> 9\n  | High, Middle -> 10', '  | High, Low -> 10\n  | High, Middle -> 9'),
 'definition: hill slopes from 6 degrees': (S, 'by_slope slope 5 6 8 1 3', 'by_slope slope 5 6 8 1 2'),
 'definition: no class for a pixel': (S, '  | Low, High -> 3', '  | Low, High -> 0'),
 # maps and answers
 'code: one pixel of each row is not looked at': (L, '    v = x && check_row w make g r (n - 1)', '    (n = 1 || v = x) && check_row w make g r (n - 1)'),
 'code: rows are not looked at': (L, 'width_of g (m - 1) = n && check_row w make g (m - 1) n && check_rows', 'width_of g (m - 1) = n && check_rows'),
 'code: shapes are not compared': (L, 'check_shape m.zone m.heights && check_shape m.slopes m.heights', 'check_shape m.zone m.heights'),
 'code: everything is refused': (L, 'status = (if good then 0 else if known then 2 else 1);', 'status = 1;'),
 'code: everything is a failure': (L, 'status = (if good then 0 else if known then 2 else 1);', 'status = (if known then 2 else 1);'),
 'code: a refusal has classes': (L, 'classes = (if good then p.classes else empty);', 'classes = p.classes;'),
 'code: the rings see everything': (L, '  let seen : grid = if r.clip then p.clipped else m.heights in\n  let relief', '  let seen : grid = m.heights in\n  let relief'),
 'code: the deviation of the positions for that of the heights': (L, 'let relief = sums_for p.clipped in', 'let relief = sums_for p.small_position in'),
 'code: slopes are not checked': (L, 'let ok = check_surveyed m && shaped && check_slopes m slopes in', 'let ok = check_surveyed m && shaped in'),
 'code: pixels without a size': (L, 'if m = 0 then true else 0 < length_of a (m - 1) && check_positive', 'if m = 0 then true else check_positive'),
 'code: another code is handed over': (H, 'Terrain_zone.value z r (n - 1) = value g r (n - 1) && check_row', 'check_row'),
}
LEFT = {
 'definition: places on the outer circle are outside the ring, those on the inner one inside': [(S, 'of_int dx * of_int dx + of_int dy * of_int dy <= of_int radius', 'of_int dx * of_int dx + of_int dy * of_int dy < of_int radius')],
 'both: no half in the index': [(S, 'Exact.shifted k 5', 'Exact.shifted k 0'), (S, 'Exact.shifted k (-5)', 'Exact.shifted k 0'), (M, 'Exact.shifted k 5', 'Exact.shifted k 0'), (M, 'Exact.shifted k (-5)', 'Exact.shifted k 0'), (W, 'Exact.shifted_def k 5', 'Exact.shifted_def k 0'), (W, 'Exact.shifted_def k (-5)', 'Exact.shifted_def k 0'), (W, '(Exact.shifted k 5)', '(Exact.shifted k 0)'), (W, '(Exact.shifted k (-5))', '(Exact.shifted k 0)')],
 'definition: another tangent': [(S, '7_654_266_245Z', '7_754_266_245Z')],
 'definition: the deviation in decimetres': [(S, 'square (100Z * n * (of_int g', 'square (10Z * n * (of_int g'), (K, '100Z * n', '10Z * n')],
 'definition: east for south': [(S, 'square (of_int dx * of_int south) + square (of_int dy * of_int east)', 'square (of_int dx * of_int east) + square (of_int dy * of_int south)')],
}
RUNNER = {
 'runner: the first row twice': ('run', 'f ((r0 + r) * w + c0 + c)', 'f ((r0 + max r 1 - 1) * w + c0 + c)'),
 'runner: width and height exchanged': ('run', 'east = column fst; south = column snd', 'east = column snd; south = column fst'),
 'runner: the two rings exchanged': ('run', 'let rule = { small; large;', 'let rule = { small = large; large = small;'),
}
def build(change, t):
    for f in built.iterdir():
        if f.suffix in ('.ml', '.mli') or f.name in ('voxc', 'names'): shutil.copy(f, t)
    for part, a, b in change:
        p = t / f'{part}.ml'; s = p.read_text(); assert a in s, (part, a); p.write_text(s.replace(a, b))
    names = (t / 'names').read_text().split(); first = min([names.index(c[0]) for c in change if c[0] in names], default=len(names))
    for n in names[:first]:
        for f in built.glob(n + '.*'): shutil.copy(f, t)
    vox = lambda *a: subprocess.run([str(here.parent / 'areas/voxc'), '-O3', *a], cwd=t, capture_output=True, text=True)
    for n in names[first:]:
        r = vox('-c', n + '.ml')
        if r.returncode: return r.stdout + r.stderr
    for p in ('run', 'edges'):
        r = vox(*[n + '.cmx' for n in names], p + '.ml', '-o', p)
        if r.returncode: return r.stdout + r.stderr
    return ''
def one(item):
    name, change = item; kind = 'proof' if name in CHANGES else 'left' if name in LEFT else 'runner'
    with tempfile.TemporaryDirectory(dir=built) as t:
        t = pathlib.Path(t); out = build(change if isinstance(change, list) else [change], t)
        if kind == 'proof' or out:
            ok = 'could not be proved' in out and kind == 'proof'
            return ok, f"{'rejected ' if ok else 'ACCEPTED ' if not out else 'OTHER ERROR'} {name}{'' if ok else ' ' + out[:500]}"
        edges = subprocess.run([t / 'edges'], capture_output=True, text=True)
        made = subprocess.run([sys.executable, here / 'compare.py', 'made', '60', str(t / 'run')], capture_output=True, text=True)
        seen = [n for n, r in (('edges', edges), ('second.py', made)) if r.returncode]
        return bool(seen), f"{'noticed by ' + ' and '.join(seen) if seen else 'NOT NOTICED'}: {name}"
if __name__ == '__main__':
    part = sys.argv[1] if len(sys.argv) > 1 else ''; bad = 0
    todo = {k: v for k, v in {**CHANGES, **LEFT, **RUNNER}.items() if part in k}
    with ThreadPoolExecutor(4) as pool:
        for ok, line in pool.map(one, todo.items()): bad += not ok; print(line, flush=True)
    print(f'{len(todo) - bad} of {len(todo)} rejected or noticed'); sys.exit(bad > 0)

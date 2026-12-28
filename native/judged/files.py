"""Makes input files and reads the results. For the tests."""
import pathlib, struct, subprocess, tempfile
P = 625_000_000
M = -10**18
MAPS = ('inside', 'first', 'start', 'early', 'late', 'density')

def packed(h, w, maps, period=2, hectares=1, whole=0, sizes={}, head={}):
    """[maps] has a list of numbers for each map, row after row; a single number stands for the whole map, and one that is left out for 1 in
    `inside` and `start` and for 0 elsewhere. [sizes] gives a map another size than H by W, and [head] another number to a place of the first 17."""
    at = {m: sizes.get(m, (h, w)) for m in MAPS}; numbers = [h, w, period, hectares, whole] + [v for m in MAPS for v in at[m]]
    for k, v in head.items(): numbers[k] = v
    b = [struct.pack('<17q', *numbers)]
    for m in MAPS:
        v = maps.get(m, 1 if m in ('inside', 'start') else 0); n = at[m][0] * at[m][1]
        if isinstance(v, int): v = [v] * n
        b.append(struct.pack(f'<{len(v)}i', *v))
    return b''.join(b)

class Result:
    """The lines of the page as lists, and the two maps."""
    def __init__(self, code, page, out, w=None):
        self.code, self.page = code, page; lines = [l.split() for l in page.splitlines()]
        self.refused = page[8:].strip() if page.startswith('refused ') else None
        self.cells = [tuple(map(int, l[1:])) for l in lines if l[0] == 'cell']; self.residuals = [tuple(map(int, l[1:])) for l in lines if l[0] == 'residual']
        self.one = {l[0]: int(l[1]) for l in lines if len(l) == 2 and l[0] != 'refused'}
        v = struct.unpack(f'<{len(out) // 4}i', out) if out is not None else (); n = len(v) // 2; self.numbers, self.codes = list(v[:n]), list(v[n:])

def ran(program, data, folder):
    i, o = pathlib.Path(folder) / 'in', pathlib.Path(folder) / 'out'; i.write_bytes(data); o.unlink(missing_ok=True)
    r = subprocess.run([program, i, o], capture_output=True, timeout=120)
    return Result(r.returncode, r.stdout.decode(), o.read_bytes() if o.exists() else None)

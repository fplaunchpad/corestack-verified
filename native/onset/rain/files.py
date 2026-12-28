"""Makes input files for the program and runs it. A file is a row of whole numbers of 8 bytes, the lowest byte first, with a sign."""
import os, pathlib, struct, subprocess, tempfile
MISSING = -1
TABLE = [[2500, 3, 3], [5000, 4, 0], [1000, 3, 3], [500, 2, 5], [500, 8, 5], [1000, 3, 3], [-1, 3, 0]]   # limit, speed, margin of the regions 1 to 7


def pack(numbers): return struct.pack(f'<{len(numbers)}q', *numbers)


def outline(parts):
    """The numbers of an outline: a list of parts, each a list of rings, each a list of corners (x, y)."""
    out = [len(parts)]
    for p in parts:
        out.append(len(p))
        for r in p:
            out.append(len(r)); out += [v for c in r for v in c]
    return out


def regions(row, col, down, across, land, areas, mainland, unit=40, lands=None):
    out = [2, row, col, down, across, len(land) if lands is None else lands, unit, len(areas), len(mainland)] + land
    for code, o in areas: out += [code] + outline(o)
    for o in mainland: out += outline(o)
    return out


def onset(season, row, col, down, across, region, india, stations, rain, table=TABLE, years=None, shape=None):
    """[stations][year][day] has 12 numbers and [rain][year][day] one for each cell."""
    s = shape or (len(rain), len(rain[0]), len(rain[0][0]), len(stations), len(stations[0]), len(stations[0][0]))
    out = [3, len(rain) if years is None else years, season, row, col, down, across, len(region), len(india), len(table), *s]
    for l in table: out += l
    out += region + india
    for block in (stations, rain):
        for y in block:
            for d in y: out += d
    return out


def deviation(cells, ratios=0, strict=0, older=0, past=None, shape=None):
    """[cells]: a weight, the 28 numbers of the season, and a list of 28 numbers for each past year."""
    p = len(cells[0][2]) if past is None else past
    s = shape or (len(cells), 1 + len(cells[0][2]), len(cells[0][1]))
    out = [4, ratios, strict, older, p, *s] + [c[0] for c in cells]
    for _, season, before in cells:
        out += season
        for y in before: out += y
    return out


def older(years, percent=75, step=0, seven=0, on=0, own=1, count=None):
    out = [6, percent, step, seven, on, own, len(years) if count is None else count, len(years)]
    for y in years: out += [len(y)] + y
    return out


class Program:
    def __init__(self, path): self.path = str(pathlib.Path(path).resolve()); self.dir = tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR'))

    def raw(self, data):
        a, b = os.path.join(self.dir.name, 'in'), os.path.join(self.dir.name, 'out')
        with open(a, 'wb') as f: f.write(data)
        r = subprocess.run([self.path, a, b], capture_output=True, text=True)
        text = open(b).read()
        assert r.returncode == (2 if text.startswith('refused') else 0), (r.returncode, r.stderr)
        return text

    def __call__(self, numbers):
        """The lines of the answer: lists of numbers, None for a cell without an answer, or ('refused', why)."""
        lines = self.raw(pack(numbers)).split('\n'); assert lines.pop() == ''
        return [None if l == '-' else ('refused', int(l.split()[1])) if l.startswith('refused') else [int(v) for v in l.split(' ')] for l in lines]

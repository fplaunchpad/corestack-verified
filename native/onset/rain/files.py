"""Makes input files for the program and runs it. A file is a row of whole numbers of 8 bytes, the lowest byte first, with a sign."""
import fractions, os, pathlib, struct, subprocess, sys, tempfile
MISSING = -1
TABLE = [[2500, 3, 3], [5000, 4, 0], [1000, 3, 3], [500, 2, 5], [500, 8, 5], [1000, 3, 3], [-1, 3, 0]]   # limit, speed, margin of the regions 1 to 7


def need(good, *said):
    """A test that also counts when Python is told to leave its own `assert` out."""
    if not good: sys.exit('WRONG ' + ' '.join(str(s)[:600] for s in said))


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


BOXES = [('69.17606600131256', '26.132493256032653', '82.09598787631256', '37.50688033728282', 75), ('67.68192537631256', '18.36801791110178', '76.00956209506256', '26.148475498372616', 75),
         ('76.0413365622055', '18.346936996159776', '82.0398717184555', '26.089074629747927', 69), ('82.15028471689531', '18.390939094394867', '99.33290190439531', '30.784246603238188', 65),
         ('72.28204341674216', '7.596336766662568', '84.43292232299216', '18.348999397274717', 50)]   # section 6 of the rule: west, south, east, north, percent
THOUSANDTH = 10 ** 15                                                                                     # the unit in which all their sides are whole
RULE_BOXES = [[int(fractions.Fraction(v) * THOUSANDTH) for v in l[:4]] + [l[4]] for l in BOXES]


def zone(parts, largest=1, unit=40, table=RULE_BOXES, table_unit=THOUSANDTH, lines=None):
    """The corners are in 1 / [unit] of a degree, the sides of the boxes in 1 / [table_unit]."""
    out = outline(parts); return [61, largest, unit, table_unit, len(table) if lines is None else lines, out[0]] + [v for l in table for v in l] + out[1:]


class Program:
    def __init__(self, path): self.path = str(pathlib.Path(path).resolve()); self.dir = tempfile.TemporaryDirectory(dir=os.environ.get('TMPDIR'))

    def raw(self, data):
        a, b = os.path.join(self.dir.name, 'in'), os.path.join(self.dir.name, 'out')
        with open(a, 'wb') as f: f.write(data)
        r = subprocess.run([self.path, a, b], capture_output=True, text=True)
        text = open(b).read()
        need(r.returncode == (2 if text.startswith('refused') else 0), 'the program ends with', r.returncode, r.stderr)
        return text

    def __call__(self, numbers):
        """The lines of the answer: lists of numbers, None for a cell without an answer, or ('refused', why)."""
        lines = self.raw(pack(numbers)).split('\n'); need(lines.pop() == '', 'the last line has no end')
        out = [None if l == '-' else ('refused', int(l.split()[1])) if l.startswith('refused') else [int(v) for v in l.split(' ')] for l in lines]
        # The characters are those that Python writes: no zero in front of a number, and one blank between two.
        for l, v in zip(lines, out): need(l == ('-' if v is None else f'refused {v[1]}' if isinstance(v, tuple) else ' '.join(map(str, v))), 'other characters', l)
        return out

"""Compares the program with reference/zones, which another author wrote from the rule alone.
usage: against_reference.py [SEED] [COUNT]
Positions are cut to 20 decimals first, for both programs, since a file cannot hold 1/3. The made-up cases are those of
reference/zones/made_up.py, and circles with points on, just inside and just outside. This is a test, not a proof."""
import pathlib, random, struct, subprocess, sys, tempfile
from collections import Counter
from fractions import Fraction
here = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[1] / 'reference/zones'))
import made_up, zones
RUN = here.parent / 'build/zones_proof/build/zones'
seed, count = (int(sys.argv[i]) if len(sys.argv) > i else d for i, d in ((1, 1), (2, 1000)))
REASON = {'fewer than 3 corners': 'few_corners', 'a corner out of range': 'corner_out_of_range', 'more than 2 degrees across': 'too_wide',
          'no area': 'no_area', 'an area out of range': 'area_out_of_range', 'no first date': 'missing_end', 'no last date': 'missing_end',
          'not a date': 'not_a_date', 'first date after the last': 'first_after_last', 'no whole year': 'no_full_year', 'a part of a year': 'not_full_years'}
seen, wrong, reasons = Counter(), Counter(), Counter()
def cut(v):
    n = round(Fraction(v) * 10**20); return f"{'-' if n < 0 else ''}{abs(n) // 10**20}.{abs(n) % 10**20:020}"
def check(what, case, want, got):
    seen[what] += 1
    if want != got:
        wrong[what] += 1
        if wrong[what] <= 3: print('DIFFERS', what, str(case)[:600], '\n  reference', str(want)[:400], '\n  program  ', str(got)[:400])
def tail(z): return [z['kx'], z['ky'], 1, z['radius'], int(z['sure']), z['zone area'], int(z['beyond']), 1]
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t)
    def run(lines, *files):
        (t / 'in').write_text('\n'.join(map(str, lines)) + '\n')
        r = subprocess.run([RUN, t / 'in', *files], capture_output=True, text=True, check=True)
        return [l.split(' ') for l in r.stdout.split('\n')[:-1]]
    def maps(c):
        c = {**c, 'grid': [cut(v) for v in c['grid']]}
        a = zones.from_maps(**{**c, 'grid': [Fraction(v) for v in c['grid']]})
        first = c['maps'][0] if c['maps'] else c['inside']; rows, columns = len(first), len(first[0]) if first else 0
        flat = lambda m: bytes(v % 256 for row in m for v in row)
        (t / 'inside').write_bytes(flat(c['inside'])); names = []
        for i, m in enumerate(c['maps']): names.append(t / f'map{i}'); names[-1].write_bytes(flat(m))
        (t / 'numbers').unlink(missing_ok=True)
        out = run(['bodies', rows, columns, *c['grid'], c['years'], c['gap'], c['join'], c['least'], c['round'], *c['areas']], t / 'numbers', t / 'inside', *names)
        if 'refused' in a:
            reasons[a['refused'], ' '.join(out[0])] += 1
            return check('maps, refused', c, True, out[0][0] == 'refused' and len(out) == 1 and not (t / 'numbers').exists())
        want, numbers = [['accepted']], [-1] * (rows * columns)
        for k, b in enumerate(a['bodies']):
            for r, q in b['pixels']: numbers[r * columns + q] = k
            if 'refused' in b: want.append(['too_wide' if b['refused'].startswith('more') else 'too_large', k, b['number']])
            else: want.append(['body', k, b['number'], b['area'], *b['centre'], *tail(b)])
        check('maps', c, ([list(map(str, w)) for w in want], numbers), (out, list(struct.unpack(f'<{rows * columns}i', (t / 'numbers').read_bytes()))))
        seen['bodies'] += len(a['bodies'])
    r = random.Random(seed); lines, wants = [], []
    for i in range(count):
        maps(made_up.maps_case(r))
        for kind in ('body', 'watershed'):
            c = made_up.body_case(r) if kind == 'body' else dict(parts=made_up.parts_of(r), stored=None, prefer='stored', round='none')
            c['parts'] = [[[[cut(v) for v in p] for p in ring] for ring in part] for part in c['parts']]
            exact = made_up.fractions(c['parts']); s = c['stored']; k = len(wants)
            a = zones.from_outline(**{**c, 'parts': exact}) if kind == 'body' else zones.watershed(exact)
            lines += [kind, c['prefer'], c['round'], '-' if s is None else '=' + (s if isinstance(s, str) else repr(s)), len(exact)]
            for part in c['parts']:
                lines.append(len(part))
                for ring in part: lines += [len(ring), *(v for p in ring for v in p)]
            w = ['refused', REASON[a['refused']], k] if 'refused' in a else ['centre', k, *a['centre']] if kind == 'watershed' else ['zone', k, *a['centre'], zones.outline(exact)[1], a['area'], *tail(a)]
            wants.append((kind + (', refused' if 'refused' in a else ''), c, w))
        area, how = max(1, min(10**15, made_up.area_case(r))), r.choice(made_up.ROUNDS)
        x, y = r.randint(-179 * 10**9, 179 * 10**9), r.randint(-59 * 10**9, 59 * 10**9)
        z = zones.zone((x, y), area, how); points = []
        for a, b in ((1, 0), (0, 1), (Fraction(3, 5), Fraction(4, 5)), (Fraction(-4, 5), Fraction(3, 5))):
            d = z['radius'] + r.choice([0, 0, 1, -1]); points.append([cut(Fraction(x, 10**9) + a * d / z['kx']), cut(Fraction(y, 10**9) + b * d / z['ky'])])
        inside = [int(zones.inside_zone([Fraction(v) for v in p], [Fraction(x, 10**9), Fraction(y, 10**9)], z['radius'])) for p in points]
        check('circle', (x, y, area, how, points), [['circle', *map(str, tail(z))], ['inside', *map(str, inside)]], run(['circle', x, y, area, how, 4, *(v for p in points for v in p)]))
        c = made_up.window_case(r); a = zones.window(**c); end = lambda d, y: [*(d or ['none'] * 3), 'none' if y is None else y]
        check('window' + (', refused' if 'refused' in a else ''), c, ['refused', REASON[a['refused']]] if 'refused' in a else ['years', str(a['years'][0]), str(a['years'][-1])],
              run(['window', *end(c['first'], c['y1']), *end(c['last'], c['y2']), c['part']])[0])
    out = run(['outlines', len(wants), *lines]); assert out[0] == ['accepted'] and len(out) == len(wants) + 1, out[:2]
    for (what, c, w), o in zip(wants, out[1:]): check(what, c, list(map(str, w)), o)
    if seed == 1:
        for c in made_up.large_maps(): maps(c)
print(f'seed {seed}: {sum(wrong.values())} differ', dict(wrong), dict(sorted(seen.items()))); print('  refused maps:', dict(reasons)); sys.exit(bool(wrong))

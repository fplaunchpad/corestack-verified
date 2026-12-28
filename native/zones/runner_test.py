#!/usr/bin/env python3
"""The built program on files, from their bytes to the bytes that it writes. usage: runner_test.py [PROGRAM]
What is wanted is written out here by hand or follows from the rule at once. This is the only check of run.ml, and a test, not a
proof. build.sh runs it."""
import pathlib, resource, signal, struct, subprocess, sys, tempfile
RUN = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1] / 'build/zones_proof/build/zones').resolve()
bad = done = 0

def run(call, **more):
    """A run that does not end within a minute counts as one with the code -99."""
    try: return subprocess.run(call, capture_output='stdout' not in more, timeout=60, **more)
    except subprocess.TimeoutExpired: return subprocess.CompletedProcess(call, -99, b'no end', b'')

def go(name, text, wanted, files=None, numbers=None, code=0):
    """`files`: INSIDE and the maps. `numbers`: the bytes wanted in NUMBERS, or None when there has to be no such file."""
    global bad, done
    done += 1
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); (t / 'input').write_bytes(text); names = []
        for i, f in enumerate(files or []): names.append(t / f'file{i}'); names[-1].write_bytes(bytes(f))
        r = run([RUN, t / 'input', *([t / 'numbers', *names] if files is not None else [])])
        found = (t / 'numbers').read_bytes() if (t / 'numbers').exists() else None
    if (r.stdout, r.returncode, found) != (wanted, code, numbers): bad += 1; print('WRONG', name, r.stdout[:300], r.returncode, (found or b'-')[:40])

def head(rows, cols, areas, dx='0.0001', dy='0.0001', years='all', gap='ignore', join=8, least=1, how='none'):
    return '\n'.join(map(str, ['bodies', rows, cols, '78', '13.5', dx, dy, years, gap, join, least, how, *areas, ''])).encode()
four = lambda *v: b''.join(struct.pack('<i', x) for x in v)

# Bodies, with every number of the line.
one = b'accepted\nbody 0 1 1000000 78000050000 13499950000 108263497 110634813 1 26723 1 22 0 1\n'
go('one pixel', head(1, 1, [10**6]), one, [[1], [2]], b'\0\0\0\0')
go('one pixel, no line feed at the end', head(1, 1, [10**6])[:-1], one, [[1], [2]], b'\0\0\0\0')
go('one pixel, with returns', head(1, 1, [10**6]).replace(b'\n', b'\r\n'), one, [[1], [2]], b'\0\0\0\0')
go('no body', head(1, 2, [1]), b'accepted\n', [[1, 1], [6, 6]], b'\xff' * 8)
go('more decimals in dy', head(1, 1, [1], dx='0.001', dy='0.0005'), b'accepted\nbody 0 1 1 78000500000 13499750000 108263587 110634811 1 3595 1 0 0 1\n', [[1], [2]], bytes(4))
two = b'accepted\nbody 0 1 1 78000050000 13499950000 108263497 110634813 1 3595 1 0 0 1\nbody 1 1 1 78000250000 13499950000 108263497 110634813 1 3595 1 0 0 1\n'
go('two bodies', head(1, 3, [1], join=4), two, [[1, 1, 1], [2, 6, 2]], b'\0\0\0\0' b'\xff\xff\xff\xff' b'\1\0\0\0')
go('INSIDE is the first file', head(1, 3, [1]), two, [[7, 0, 255], [2, 2, 2]], four(0, -1, 1))
# The oldest year comes first: with but_last the last file is the one that is left out.
left = b'accepted\nbody 0 1 1 78000050000 13499950000 108263497 110634813 1 3595 1 0 0 1\n'
go('the order of the years', head(1, 2, [1], years='but_last'), left, [[1, 1], [2, 6], [6, 2]], four(0, -1))
go('three years', head(1, 3, [1], years='but_last'), left, [[1] * 3, [6] * 3, [2, 6, 6], [6, 2, 2]], four(0, -1, -1))
# Numbers with two and with three bytes: every other pixel of a row is a body.
n = 140_001; flat = [2, 6] * ((n + 1) // 2); rows = 5; cols = n // rows + 1; codes = (flat + flat)[:rows * cols]
names, k = [], -1
for r in range(rows):
    for c in range(cols): wet = r % 2 == 0 and c % 2 == 0; k += wet; names.append(k if wet else -1)
with_lines = lambda: b'accepted\n' + b''.join(b'too_wide %d 1\n' % i for i in range(k + 1))
wide = head(rows, cols, [1] * rows, dx='0.0001', dy='2.1'); go('42,003 bodies that are too high', wide, with_lines(), [[1] * (rows * cols), [2 if v >= 0 else 6 for v in names]], four(*names))
rows, cols = 9, 30_001; names, k = [], -1
for r in range(rows):
    for c in range(cols): wet = r % 2 == 0 and c % 2 == 0; k += wet; names.append(k if wet else -1)
go('75,005 bodies that are too high', head(rows, cols, [1] * rows, dy='2.1'), with_lines(), [[1] * (rows * cols), [2 if v >= 0 else 6 for v in names]], four(*names))
# Refusals: a line with the reason, and no NUMBERS.
go('no map', head(1, 1, [1]), b'refused no_map\n', [[1]]); go('no map and no files', head(1, 1, [1]), b'refused no_map\n')
go('a map that is too long', head(1, 1, [1]), b'refused do_not_fit\n', [[1], [2, 2]]); go('two areas', head(1, 1, [1, 1]), b'refused do_not_fit\n', [[1], [2]])
for why, h in dict(step=head(1, 1, [1], dx='0'), grid_out_of_range=head(1, 1, [1], dy='-0').replace(b'\n-0\n', b'\n80\n'), pixel_area=head(1, 1, [0]), least=head(1, 1, [1], least=0)).items(): go(why, h, b'refused %s\n' % why.encode(), [[1], [2]])

# Outlines.
def shape(*parts): return [len(parts), *(x for p in parts for x in [len(p), *(y for r in p for y in [len(r), *(v for c in r for v in c)])])]
def box(a, b, c, d): return [(a, b), (c, b), (c, d), (a, d)]
def outlines(*l, count=None): return '\n'.join(map(str, ['outlines', len(l) if count is None else count, *(x for o in l for x in o), ''])).encode()
q = box('78', '13', '78.002', '13.001')
zone = b'zone 0 78001000000 13000500000 240033954 240033954 108484539 110630490 1 '
go('whole', outlines(['body', 'shape', 'whole', '-', *shape([q])]), b'accepted\n' + zone + b'625000 1 12272 0 1\n')
go('none', outlines(['body', 'shape', 'none', '-', *shape([q])]), b'accepted\n' + zone + b'625472 1 12290 0 1\n')
go('stored', outlines(['body', 'stored', 'none', '=1.0', *shape([q])]), b'accepted\nzone 0 78001000000 13000500000 240033954 100000000 108484539 110630490 1 506831 1 8070 0 1\n')
go('a watershed and two refusals', outlines(['watershed', 'x', '', ' y', *shape([q])], ['body', 'shape', 'none', '-', *shape([box('0', '0', '0', '3')])], ['body', 'shape', 'second', '-', *shape([q[:2]])]),
   b'accepted\ncentre 0 78001000000 13000500000\nrefused too_wide 1\nrefused few_corners 2\n')
go('no outline', b'outlines\n0\n', b'accepted\n')
bad_text = b'unreadable\n'
for v in '1.0', '1', '', ' ', '--', '- ', '-1', ' =1', 'none', '0.5': go(f'stored area {v!r} without =', outlines(['body', 'stored', 'none', v, *shape([q])]), bad_text)
good = ['body', 'shape', 'none', '-', *shape([q])]
go('-1 outlines', b'outlines\n-1\n', bad_text); go('-0 outlines', b'outlines\n-0\n', b'accepted\n'); go('-1 parts', outlines(['body', 'shape', 'none', '-', -1]), bad_text)
go('-1 rings', outlines(['body', 'shape', 'none', '-', 1, -1]), bad_text); go('-1 corners', outlines(['body', 'shape', 'none', '-', 1, 1, -1]), bad_text)
go('an outline too few', outlines(good, count=2), bad_text); go('an outline too many', outlines(good, good, count=1), bad_text)

# A circle, with points off its axes: some are in the square around the circle and not in the circle.
circle = lambda area, how, points, x='78000000000', y='13000000000', n=None: '\n'.join(map(str, ['circle', x, y, area, how, len(points) if n is None else n, *(v for p in points for v in p), ''])).encode()
at = b'circle 108484756 110630486 1 506831 1 8070 0 1\n'
go('off the axes', circle(10**8, 'none', [('78.004204719', '13.004123166'), ('78.003', '13.003'), ('77.9966', '13.0033'), ('77.9966', '12.9966'), ('78.0033', '12.9966'), ('77.997', '12.997'), ('78.003', '12.997')]), at + b'inside 0 1 0 0 0 1 1\n')
go('many decimals', circle(10**8, 'none', [('78.0000000000000000000000000000000000000001', '13')]), at + b'inside 1\n')
go('no point', circle(10**8, 'none', []), at + b'inside\n'); go('-1 points', circle(10**8, 'none', [], n=-1), bad_text)
go('beyond, whole', circle(61487500000, 'whole', [], '0', '0'), b'circle 111319491 110574276 1 1399000 1 61487 1 1\ninside\n')
go('beyond, none', circle(61487500000, 'none', [], '0', '0'), b'circle 111319491 110574276 1 1399010 1 61488 0 1\ninside\n')
go('scales of the latitude', circle(1, 'none', [], '0', '13500000399'), b'circle 108263474 110634813 1 3595 1 0 0 1\ninside\n')
go('the logarithm of 2', circle(1334567890, 'none', [], '0', '0'), b'circle 111319491 110574276 1 863291 1 23413 0 1\ninside\n')
go('centre before area', circle(0, 'none', [], '0', '60000000001'), b'refused centre_out_of_range\n'); go('area', circle(0, 'none', []), b'refused area_out_of_range\n')

# Windows.
window = lambda *l: '\n'.join(map(str, ['window', *l, ''])).encode()
none = ['none'] * 3
go('years alone', window(*none, 2017, *none, 2019, 'accept'), b'years 2017 2019\n'); go('dates', window(2017, 8, 1, 'none', 2020, 6, 29, 'none', 'whole'), b'years 2018 2018\n')
go('year 0', window(1, 1, 1, 'none', 1, 1, 1, 'none', 'accept'), b'years 0 0\n'); go('no end', window(2017, 7, 1, 'none', *none, 'none', 'accept'), b'refused missing_end\n')
go('part of a date', window(2017, 'none', 1, 'none', 2018, 1, 1, 'none', 'accept'), bad_text)
for text in b'', b'\n', b'window', b'windows\n', b' window\n', b'\xff\n', b'bodies\nx\n': go(repr(text), text, bad_text)
go('no file with codes', head(1, 1, [1]), b'refused do_not_fit\n', [[], []])
r = run([RUN]); done += 1
if (r.stdout, r.returncode) != (b'', 2): bad += 1; print('WRONG no argument')

# More maps than one digit counts, with names that are not in the order of the years when they are sorted; a long input; a large map.
go('eleven years, the last left out', head(1, 2, [1], years='but_last'), left, [[1, 1], *[[6, 6]] * 9, [2, 6], [6, 2]], four(0, -1))
long_ring = [(f'78.{i:06}', '13') for i in range(9000)] + [('78.009000', '13.001')]
go('an input of 117,000 characters', outlines(['watershed', '-', '-', '-', *shape([long_ring])]), b'accepted\ncentre 0 78005999667 13000333333\n')
go('a map of 1,001,000 pixels', head(1001, 1000, [1] * 1001), b'accepted\n', [b'\1' * 1001000, b'\6' * 1001000], b'\xff' * 4004000)
# Every code of a byte: in INSIDE all but 0 are inside, and in a map 2, 3 and 4 are water.
def codes(name, inside, codes, wet):
    """One pixel for each run, so that the number of the pixel says whether it is wet."""
    for i in range(256):
        w = wet(i); go(f'{name} {i}', head(1, 1, [1]), left if w else b'accepted\n', [[inside(i)], [codes(i)]], four(0 if w else -1))
codes('INSIDE is', lambda i: i, lambda i: 2, lambda i: i > 0); codes('the map is', lambda i: 1, lambda i: i, lambda i: i in (2, 3, 4))
# A refusal leaves a NUMBERS from before as it is.
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); (t / 'input').write_bytes(head(1, 1, [1], least=0)); (t / 'one').write_bytes(b'\2'); (t / 'numbers').write_bytes(b'old'); done += 1
    r = run([RUN, t / 'input', t / 'numbers', t / 'one', t / 'one'])
    if r.stdout != b'refused least\n' or not (t / 'numbers').exists() or (t / 'numbers').read_bytes() != b'old': bad += 1; print('WRONG a refusal leaves NUMBERS as it was')
# What is read and what is not, one step beside it.
for name, text in {'a whole number with a point': head(1, 1, [1], least='2.5'), 'an area with a point': head(1, 1, ['7.0']), 'a point too many': circle(1, 'none', [(78, 13), (79, 13)], n=1), 'no such rounding': head(1, 1, [1], how='secnd'),
                   'a date without a day': window(2017, 7, 'none', 'none', 2018, 6, 30, 'none', 'whole'), 'an empty line at the end': window(*none, 2017, *none, 2019, 'accept') + b'\n',
                   '401 places': circle(1, 'none', [('1e-401', 1)]), 'a blank before a number': circle(1, 'none', [(' 1', 1)]), 'an empty stored area': outlines(['body', 'shape', 'none', '', *shape([q])])}.items(): go(name, text, bad_text)
go('any line beside a date', window(2017, 7, 1, 'x', 2018, 6, 30, '', 'whole'), b'years 2017 2017\n'); go('a plus and zeros', window(*none, '+02017', *none, '2019', 'accept'), b'years 2017 2019\n'); go('29 February', window(2024, 2, 29, 'none', 2025, 6, 30, 'none', 'accept'), b'years 2023 2024\n')
for text in '=0.5', '= 0.5  ', '=5e-1 ': go(f'stored {text}', outlines(['body', 'stored', 'none', text, *shape([q])]), b'accepted\nzone 0 78001000000 13000500000 240033954 50000000 108484539 110630490 1 416303 1 5445 0 1\n')
go('stored with a tab', outlines(['body', 'stored', 'none', '=\t0.5', *shape([q])]), b'accepted\nzone 0 78001000000 13000500000 240033954 240033954 108484539 110630490 1 625472 1 12290 0 1\n')

# No room: the limit on the size of a file stands for a full disk. NUMBERS has 4 bytes for each of 199 pixels, and the line is `accepted`.
def little():
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN); resource.setrlimit(resource.RLIMIT_FSIZE, (5, 5))
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); (t / 'input').write_bytes(head(1, 199, [1])); (t / 'inside').write_bytes(b'\1' * 199); (t / 'map').write_bytes(b'\1\0' * 99 + b'\1')
    call = [RUN, t / 'input', t / 'numbers', t / 'inside', t / 'map']
    whole = run(call); size = (t / 'numbers').stat().st_size
    if whole.returncode or size != 796 or whole.stdout != b'accepted\n': bad += 1; print('WRONG the file for the full disk', whole, size)
    if run(call, preexec_fn=little).returncode != 2: bad += 1; print('WRONG no room for NUMBERS')
    with open(t / 'lines', 'wb') as lines:
        (t / 'circle').write_bytes(circle(1, 'none', [])); r = run([RUN, t / 'circle'], stdout=lines, stderr=subprocess.DEVNULL, preexec_fn=little)
        if r.returncode != 2: bad += 1; print('WRONG no room for the lines')
    done += 3
print(f'{done} runs on files, {bad} wrong'); sys.exit(bad > 0)

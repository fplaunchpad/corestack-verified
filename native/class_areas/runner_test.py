#!/usr/bin/env python3
"""The linked runner on files that are written by hand: large sizes, both forms of pixels, files too long and too short.
A test of run.ml and of the step that asks for arrays, not a proof. Needs build.sh to have run.

    runner_test.py [RUNNER]
"""
import pathlib, struct, subprocess, sys, tempfile
RUN = sys.argv[1] if len(sys.argv) > 1 else pathlib.Path(__file__).resolve().parents[1] / 'build/class_areas_proof/run'
TABLE = '0 1 -1000000  1  1 1 1 1 0 1 8 8  1 1 0  '; M = -1000000; N = 10**6; bad = done = 0

def go(name, header, pixels, wanted):
    global bad, done
    done += 1; binary = isinstance(pixels, bytes)
    with tempfile.TemporaryDirectory() as t:
        t = pathlib.Path(t); (t / 'h').write_text(header)
        (t / 'p').write_bytes(pixels) if binary else (t / 'p').write_text(pixels)
        p = subprocess.run([RUN] + ['-b'] * binary + [t / 'h', t / 'p'], capture_output=True, text=True)
    if (p.stdout, p.returncode) != (wanted, 0): bad += 1; print('WRONG', name, repr(p.stdout[:80]), p.stderr[:80])

def pack(*v): return struct.pack(f'<{len(v)}i', *v)
def both(name, header, numbers, wanted):
    go(name + ', text', header, ' '.join(map(str, numbers)), wanted); go(name + ', binary', header, pack(*numbers), wanted)

two = '1 1000000 1000000 0 1000000 1000000\n2 1000000 0 0 1000000 0\n'; h = TABLE + f'2 1 2 1  {N}'
both('two watersheds', h, [1, 2, 8, 6], two)
both('one number more', h, [1, 2, 8, 6, 8], 'refused\n'); both('one number less', h, [1, 2, 8], 'refused\n'); both('no numbers', h, [], 'refused\n')
for n in 1, 2, 3: go(f'{n} bytes more', h, pack(1, 2, 8, 6) + b'\0' * n, 'refused\n'); go(f'{n} bytes less', h, pack(1, 2, 8, 6)[:-n], 'refused\n')
both('ends of a class', TABLE + f'1 1 3 1  {N}', [1, 1, 1, -32768, 32767, 8], '1 3000000 1000000 0 3000000 333333\n')
for v in 32768, -32769, 2**31 - 1, -2**31: both(f'class {v}', TABLE + f'1 1 1 1  {N}', [1, v], 'refused\n')
none = lambda a, b: ''.join(f'{k} {M} {M} {M} {M} {M}\n' for k in range(a, b))
for w in 1000, 1001, 4096, N: both(f'{w} watersheds', TABLE + f'{w} 1 1 1  1', [w, 8], none(1, w) + f'{w} 1 1 0 1 {N}\n')
both('1,000,000 columns', TABLE + f'1 1 {N} 1  1', [1] * N + [8] * N, f'1 {N} {N} 0 {N} {N}\n')
both('1,000,000 rows', TABLE + f'1 {N} 1 1  ' + '1 ' * N, [1] * N + [8] * N, f'1 {N} {N} 0 {N} {N}\n')
both('two rows and maps', f'117 2018  2 2 1 2  1 10', [1, 2, 8, 6, 6, M], '1 1 1 0 -1000000 -1000000\n2 10 0 10 -1000000 -1000000\n')
go('large header, wrong grid', TABLE + f'{N} {N} {N} 20  1', '1 8', 'refused\n'); go('large header, wrong grid, binary', TABLE + f'{N} {N} {N} 20  1', pack(1, 8), 'refused\n')
for w in '8.0', '8.', '8,', '+8', 'x', '-': go('pixel ' + w, TABLE + '1 1 1 1  1', '1 8 ' + w, 'refused\n'); go('header ' + w, TABLE + '1 1 1 1  1 ' + w, '1 8', 'refused\n')
go('empty line first', '\n\n' + h, '\n1 2\n8 6', two); go('text as long as the binary file', TABLE + f'1 1 1 1  {N}', '1     8\n', f'1 {N} {N} 0 {N} {N}\n')
for w in 2, 3, 5, 10: both(f'{w} watersheds', TABLE + f'{w} 1 1 1  1', [w, 8], none(1, w) + f'{w} 1 1 0 1 {N}\n')
both('200 figures', '0 1 -1000000  200 ' + '1 1 1 0 0 ' * 200 + f'1 1 1 1  {N}', [1, 8], f'1 {N}' + f' {N} 0 {M} {M}' * 200 + '\n')
both('20 maps of 1,000,000 columns', f'338 20 1 8 8  1 1 {N} 20  1', [1] * N + [8] * (20 * N), f'1 {N} {N} 0 {M} {M}\n')
go('a binary file of 104,000,000 bytes', TABLE + f'1 13 {N} 1  ' + '1 ' * 13, bytes(104 * N), f'1 {M} {M} {M} {M} {M}\n')
for v in 256, 2**15 + 8, 2**16 + 8, 2**20 + 8, 2**24 + 8, 999_999_999, M - 1, M + 1: both(f'class {v}', TABLE + f'1 1 1 1  {N}', [1, v], f'1 {N} 0 0 {N} 0\n' if v == 256 else 'refused\n')
both('a missing class', TABLE + f'1 1 1 1  {N}', [1, M], f'1 {N} 0 {N} {N} 0\n')

def stops(name, *arguments):
    global bad, done
    done += 1; p = subprocess.run([RUN, *arguments], capture_output=True, text=True)
    if p.returncode != 2 or p.stdout or not p.stderr or 'exception' in p.stderr: bad += 1; print('WRONG', name, p.returncode, repr(p.stdout[:80]), p.stderr[:80])
with tempfile.TemporaryDirectory() as t:
    t = pathlib.Path(t); (t / 'h').write_text(h); (t / 'p').write_text('1 2 8 6')
    for b in [], ['-b']: stops('no pixel file', *b, t / 'h', t / 'none'); stops('no header file', *b, t / 'none', t / 'p')
    stops('one file only', t / 'h'); stops('a folder', t / 'h', t)
print(f'{done - bad} of {done} files right'); sys.exit(bool(bad))

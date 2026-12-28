"""Lines that find the changes that passed everything, for examples.py. more_examples.py PROGRAM : prints those that are wrong. The model agrees with each."""
import sys, subprocess, tempfile, pathlib
here = pathlib.Path(__file__).resolve().parent; sys.path.insert(0, str(here/'base/native/drought_layers')); sys.dont_write_bytecode = True
from model import answer
MORE = [('group and weight', '3 1 0 1 1 1 2 0 1 1', '31'), ('weight and value', f'3 1 0 1 1 1 1 0 1 {10**12+1}', '32'), ('value and times', f'3 1 0 0 1 1 1 1 1 {10**12+1}', '33'),
        ('grid and corner of a mask', f'5 5 0 0 0 1 1 1 {10**23+1} 0', '50'), ('grid of a mask without a corner', '5 5 0 0 0 0', '50'), ('size and mask', '6 0 1 1 0 0 0 1 2 0', '60'), ('mask and tile', f'6 1 1 1 0 0 0 1 2 1 5 5 1 1 1 {2**31}', '61'),
        ('grid and no watershed', '2 0 3 0 0 1 1 0', '20'), ('a tile of -1 by -1', '6 1 1 1 0 0 -9 1 1 1 0 0 1 -1 -1 5', '2'), ('a tile without rows', '6 1 1 1 0 0 -9 1 1 1 0 0 1 0 5', '62'), ('-1 members', '3 1 0 1 1 -1', '2'), ('-1 tiles', '6 1 1 1 0 0 -9 1 1 -1', '2'), ('-1 corners', '1 1 1 1 -1', '2'),
        ('two minus signs', '3 1 0 --1 1 0', '1'), ('a minus alone', '3 1 0 - 1 0', '1'), ('a minus behind', '3 1 0 1- 1 0', '1'), ('turn 3 of a median', '3 3 3 1 1 0', '2'), ('an area south of 0', f'1 1 1 1 4 0 {-5*10**14} {3*10**14} {-5*10**14} {3*10**14} 0 0 0', '0 15'),
        ('tiles made before 0', '6 1 1 1 0 0 -9 1 1 2 0 0 -5 1 1 7 0 0 -4 1 1 8', '0 8 0')]
for n, q, w in MORE:
    try: m = ' '.join(map(str, answer(list(map(int, q.split())))))
    except ValueError: m = '1'
    assert m == w, (n, m, w)
with tempfile.TemporaryDirectory(dir=here/'t') as t:
    a, b = pathlib.Path(t)/'a', pathlib.Path(t)/'b'; a.write_text(''.join(q+'\n' for _, q, _ in MORE)); subprocess.run([sys.argv[1], a, b], check=True, capture_output=True)
    bad = [(n, q, 'gives', g, 'and not', w) for (n, q, w), g in zip(MORE, b.read_text().split('\n')) if g != w]
print(f'{len(MORE)} lines, {len(bad)} wrong', *bad, sep='\n  ')

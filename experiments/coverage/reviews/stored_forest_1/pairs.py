"""The smallest questions that show the changes 25 to 29: pairs.py RUNNER. They are asked of own.py and of the runner."""
import sys, pathlib, subprocess, tempfile, importlib.util
s = importlib.util.spec_from_file_location('own', pathlib.Path(__file__).with_name('own.py')); own = importlib.util.module_from_spec(s); s.loader.exec_module(own)
Z = [[0]*4]*17; HOT = [[10**18+1, 0, 0, 0]] + Z[1:]; P = [0]*10
def q(**m): return dict(leave=0, a=1, b=1, time=0, place=[0, 1, 0, 1], zones=[7], images=[(0, Z)], forests=[(7, [[(5,)]])], pixels=[P]) | m
L = [(25, q(images=[(0, HOT), (0, Z)])), (26, q(images=[(i, Z) for i in range(101)], pixels=[[0, 0, -1] + [0]*7])), (27, q(place=[0, 0, 0, 1], zones=[7, 7])), (28, q(zones=[7, 7], forests=[(7, [[]])])), (29, q(forests=[(7, [[]])], b=0))]
with tempfile.TemporaryDirectory() as d:
    a, b = pathlib.Path(d)/'i', pathlib.Path(d)/'o'; a.write_text(''.join(' '.join(map(str, own.words(x))) + '\n' for _, x in L)); subprocess.run([sys.argv[1], a, b], check=True, capture_output=True)
    for (n, x), g in zip(L, b.read_text().split('\n')): print(n, 'right', *own.answer(x), 'runner', g)

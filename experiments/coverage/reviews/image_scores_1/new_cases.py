"""new_cases.py EXAMPLES_FOLDER PROGRAM ...: only the cases that more_examples.patch adds, on each program."""
import sys, subprocess, tempfile, pathlib
sys.path.insert(0, sys.argv[1]); import examples as e
e.ends(); N=('half a unit','hi for the lower','a sum','two years'); l=[c for c in e.asked if c[1].startswith(N)]
for p in sys.argv[2:]:
    with tempfile.TemporaryDirectory() as t:
        a,b=pathlib.Path(t)/'a',pathlib.Path(t)/'b'; a.write_text(''.join(q+'\n' for *_,q,_ in l)); subprocess.run([p,a,b],check=True,capture_output=True)
        print(p.split('/')[-1], len(l), 'cases; wrong:', [(n,g,'not',w) for (_,n,q,w),g in zip(l,b.read_text().split('\n')) if g!=w])

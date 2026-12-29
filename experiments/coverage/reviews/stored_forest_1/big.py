import importlib.util, pathlib, random, subprocess, sys, time, tempfile
s = importlib.util.spec_from_file_location('own', pathlib.Path(__file__).with_name('own.py')); own = importlib.util.module_from_spec(s); s.loader.exec_module(own)
r = random.Random(3); q = own.made(r); T = 0; G = 10**9
q = dict(leave=1, a=1, b=10**4, time=0, place=[0, G, 0, G], zones=[8], images=[(t*10800000, [[r.randint(0, 300*G) for _ in range(4)] for _ in range(17)]) for t in range(-4, 4)], pixels=[], forests=[])
for n in (1, 1000):
    q['pixels'] = [[r.randint(0, G), r.randint(0, G)] + [r.randint(7000, 30000) for _ in range(8)] for _ in range(n)]
    q['forests'] = [(8, [own.made_tree(r, q, 849) for _ in range(10)])]
    with tempfile.TemporaryDirectory() as d:
        a, b = pathlib.Path(d)/'i', pathlib.Path(d)/'o'; a.write_text(' '.join('M' if v is None else str(v) for v in own.words(q)) + '\n'); t = time.time(); subprocess.run([sys.argv[1], a, b], check=True, capture_output=True); t = time.time() - t
        print(n, 'pixels', f'{t:.2f} s', b.read_text().split() == ['M' if v is None else str(v) for v in own.answer(q)])

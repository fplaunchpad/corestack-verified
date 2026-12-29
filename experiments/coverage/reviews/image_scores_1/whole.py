"""whole.py COPY NUMBER ...: applies changes of changes.py to the sources of COPY and to the equations and checksums of build.sh. Then run build.sh there."""
import hashlib, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent)); import changes
d = pathlib.Path(sys.argv[1])/'native/image_scores'; s=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
for n in sys.argv[2:]:
    for f, a, b in changes.C[int(n)][2]:
        p = d/('build.sh' if f == 'words.ml' else f); old = s(p); t = p.read_text(); assert t.count(a) == 1, (n, f, t.count(a)); p.write_text(t.replace(a, b))
        if f.endswith('.py'): q = d/'build.sh'; q.write_text(q.read_text().replace(old, s(p)))

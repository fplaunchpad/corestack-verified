"""together.py COPY NUMBER ...: puts changes made everywhere alike into native/stored_forest of COPY, with the texts and checksums in build.sh, so that build.sh can be run."""
import hashlib, pathlib, re, sys, changes
d = pathlib.Path(sys.argv[1]) / 'native/stored_forest'; b = d / 'build.sh'; t = b.read_text()
for n in map(int, sys.argv[2:]):
    for f, edits in changes.CHANGES[n][2].items():
        inside = f in ('contract', 'words', 'premises'); p = d / (f if f.endswith('.py') else f'{f}.ml')
        if inside: i = t.index(f"cat > build/stored_forest/{f}.ml <<'END'"); j = t.index('\nEND\n', i); s = t[i:j]
        else: s = p.read_text()
        for old, new in edits:
            if old not in s: assert new in s, (n, f, old)
            else: s = s.replace(old, new)
        if inside: t = t[:i] + s + t[j:]
        else: p.write_text(s)
sums = lambda name: hashlib.sha256((d / name).read_bytes()).hexdigest()
for name in ('model.py', 'examples.py'): t = re.sub(rf'^[0-9a-f]{{64}} stored_forest/{re.escape(name)}$', f'{sums(name)} stored_forest/{name}', t, flags=re.M)
b.write_text(t)

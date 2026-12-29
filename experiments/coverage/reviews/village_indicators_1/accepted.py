"""accepted.py: the programs of the changes that passed the tests, and the unchanged one, on the inputs that show them."""
import subprocess, tempfile, pathlib
h = pathlib.Path(__file__).parent; n = 1_800_000; Q = b'6 0 0'; M = b' -1000000000000'
one = b'6 %d ' % n + b' '.join(b'%d' % v for v in range(1, n + 1)) + b' 0\n'
T = {50: ('65,536 characters: 65,530 blanks and "6 0 0" and a line feed', b' ' * 65530 + Q + b'\n'), 52: ('"6 0 0", a line feed, a blank', Q + b'\n '), 56: ('70,000,001 line feeds', b'\n' * 70_000_001), 51: ('"6 0", 250,000,000 blanks, "0"', b'6 0' + b' ' * 250_000_000 + b'0\n'), 49: ('130,000,000 line feeds', b'\n' * 130_000_000), 57: ('6 with %d villages and no layer' % n, one)}
def run(p, text):
    with tempfile.TemporaryDirectory(dir=h) as t:
        a, b = pathlib.Path(t) / 'a', pathlib.Path(t) / 'b'; a.write_bytes(text); r = subprocess.run([p, a, b], capture_output=True); o = b.read_bytes() if b.exists() else None
        return r.returncode, None if o is None else len(o), None if o is None else o[-24:]
for k, (say, text) in T.items():
    p = h / 'bins' / str(k); p = p / 'village_indicators' if p.is_dir() else p
    print(k, say, '\n   changed', run(p, text), '\n   right  ', run(h / 'built/village_indicators', text), flush=True)

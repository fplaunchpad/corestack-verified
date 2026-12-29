"""How a question is written as a file, and how the program is run. For the tests.

A text is a string, a group a list of numbers, and None stands for M. A place is None, a pair for a position, or a list of parts for an outline.
A line is (number, rows, place)."""
import array, pathlib, subprocess, sys, tempfile
DEG = 10**15; HUN = 10**13
def rect(w, s, e, n, u=HUN): return [(w*u, s*u), (e*u, s*u), (e*u, n*u), (w*u, n*u)]
def box(w, s, e, n, u=HUN): return [[rect(w, s, e, n, u)]]
def numbers(section, a=0, b=0, c=0, asked=(), one=(), two=()):
    out = [section, a, b, c]
    def row(r):
        if r is None: out.append(-1)
        else: out.append(len(r)); out.extend(map(ord, r) if isinstance(r, str) else r)
    def rows(l):
        out.append(len(l))
        for r in l: row(r)
    def lines(l):
        out.append(len(l))
        for n, r, p in l:
            out.extend([0] if n is None else [1, n]); rows(r)
            if p is None: out.append(0)
            elif isinstance(p, tuple): out.extend((1, *p))
            else:
                out.extend((2, len(p)))
                for part in p:
                    out.append(len(part))
                    for ring in part:
                        out.append(len(ring))
                        for c in ring: out.extend(c)
    rows(asked); lines(one); lines(two); return out
def packed(l):
    a = array.array('q', l)
    if sys.byteorder == 'big': a.byteswap()
    return a.tobytes()
def question(*a, **k): return packed(numbers(*a, **k))
def ask(program, data, folder):
    i, o = pathlib.Path(folder)/'in', pathlib.Path(folder)/'out'; i.write_bytes(data); o.unlink(missing_ok=True)
    r = subprocess.run([program, i, o], capture_output=True, text=True)
    return o.read_text() if r.returncode == 0 and o.exists() else f'exit {r.returncode}: {r.stderr[:200]}'

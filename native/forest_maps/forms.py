"""The files of forest_maps: writes inputs and reads outputs. The layouts are described in README.md."""
import struct, subprocess
KINDS = {'degrees': 1, 'metres': 2}; MAPS = ('inside', 'division', 's1', 's2', 's3'); DEGREE = 10**15
def longs(*v): return struct.pack(f'<{len(v)}q', *v)
def ints(v): v = list(v); return struct.pack(f'<{len(v)}i', *v)
def maps_file(kind, h, w, maps, x0=0, y0=0, dx=30_000, dy=30_000, regrown=1, border=1, blank=0, share=500, sizes=None):
    """[maps] has five lists with one number for each pixel, row after row."""
    sizes = sizes or [(h, w)]*5
    return longs(KINDS.get(kind, kind), h, w, x0, y0, dx, dy, regrown, border, blank, share, *(v for s in sizes for v in s)) + b''.join(ints(m) for m in maps)
def classes_file(n, top, risk, use, counts=None):
    return longs(*(counts or (len(risk), len(use))), n, top) + ints(risk) + ints(use)
def slope_file(h, w, east, south, heights, counts=None, size=None):
    return longs(h, w, *(counts or (len(east), len(south))), *(size or (h, w))) + longs(*east) + longs(*south) + ints(heights)
def run(binary, program, data, folder, env=None):
    """The exit code, the page as lines and the bytes of OUT, None when there is none."""
    a, b = folder/'in', folder/'out'; a.write_bytes(data); b.unlink(missing_ok=True)
    r = subprocess.run([binary, program, a, b], capture_output=True, text=True, env=env)
    return r.returncode, r.stdout.splitlines(), b.read_bytes() if b.exists() else None
PIXEL = struct.Struct('<bi24b3i')      # 41 bytes
NAMES = ('inside', 'division', 's1', 's2', 's3', 't1', 't2', 't3', *(f'{k}{p}{s}' for s in ('', '_counted') for p in ('12', '23', '13') for k in ('change', 'loss', 'gain')), 'd1', 'd2', 'd3')
def read_maps(page, out):
    """rows, cols: the sources. Then each of NAMES as a list of rows. sure and limit."""
    word, h, d = page[0].split(); h, d = int(h), int(d); size = 4*(h+d) + 41*h*d
    if word != 'made' or len(out) != size: raise ValueError(f'{page} and {len(out)} bytes')
    r = {'rows': list(struct.unpack_from(f'<{h}i', out)), 'cols': list(struct.unpack_from(f'<{d}i', out, 4*h)), 'sure': page[1] == 'sure true', 'limit': page[2]}
    cells = list(PIXEL.iter_unpack(out[4*(h+d):]))
    for k, name in enumerate(NAMES): r[name] = [[cells[i*d+j][k] for j in range(d)] for i in range(h)]
    return r

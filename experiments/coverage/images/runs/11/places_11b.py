"""The places kept by grids_11a.py against formulas, in 60 digits where a function is no fraction. No request is made.
UTM to degrees: the series of Krueger to n^4, inverse, with the constants of WGS 84."""
import json, pathlib, sys
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
getcontext().prec = 60
def num(q): q = F(q); return D(q.numerator) / D(q.denominator)
PI = D('3.14159265358979323846264338327950288419716939937510582097494459')
def cos(x):
    x = D(x); t = s = D(1); k = 0
    while abs(t) > D(10)**-55: k += 2; t = -t * x * x / (k * (k - 1)); s += t
    return s
def sin(x):
    x = D(x); t = s = x; k = 1
    while abs(t) > D(10)**-55: k += 2; t = -t * x * x / (k * (k - 1)); s += t
    return s
def cosh(x): return (D(x).exp() + (-D(x)).exp()) / 2
def sinh(x): return (D(x).exp() - (-D(x)).exp()) / 2
def atan(x):
    x = D(x); r = 1
    while abs(x) > D('0.05'): x = x / (1 + (1 + x * x).sqrt()); r *= 2
    t = s = x; k = 1
    while abs(t) > D(10)**-55: t = -t * x * x; k += 2; s += t / k
    return r * s
def degrees(easting, northing, zone, terms=4):
    """longitude and latitude in degrees of a point of UTM north"""
    a, f = D(6378137), 1 / D('298.257223563'); n = f / (2 - f); A = a / (1 + n) * (1 + n**2 / 4 + n**4 / 64); k = D('0.9996')
    xi, eta = num(northing) / (k * A), (num(easting) - 500000) / (k * A)
    b = [n / 2 - 2 * n**2 / 3 + 37 * n**3 / 96 - n**4 / 360, n**2 / 48 + n**3 / 15 - 437 * n**4 / 1440, 17 * n**3 / 480 - 37 * n**4 / 840, 4397 * n**4 / 161280][:terms]
    x = xi - sum(q * sin(2 * j * xi) * cosh(2 * j * eta) for j, q in enumerate(b, 1)); y = eta - sum(q * cos(2 * j * xi) * sinh(2 * j * eta) for j, q in enumerate(b, 1))
    s = sin(x) / cosh(y); conf = atan(s / (1 - s * s).sqrt())
    e = (2 * f - f * f).sqrt(); tc = sin(conf) / cos(conf); t = tc                 # tangent of the latitude, by steps of Newton
    for _ in range(12):
        r = (1 + t * t).sqrt(); z = e * t / r; g = sinh(e * ((1 + z) / (1 - z)).ln() / 2); h = t * (1 + g * g).sqrt() - g * r
        d = (tc - h) / (1 + h * h).sqrt() * (1 + (1 - e * e) * t * t) / ((1 - e * e) * r); t += d
        if abs(d) < D(10)**-50: break
    return 6 * zone - 183 + atan(sinh(y) / cos(x)) * 180 / PI, atan(t) * 180 / PI
def modis(lon, lat, stored=False):
    """column and row in the grid of 463.3 m, the edge of the first cell at 0"""
    lon, lat = D(lon), D(lat)
    if not stored: return (180 + lon * cos(lat * PI / 180)) * 240, (90 - lat) * 240
    R, w, w2 = D('6371007.181'), D('463.3127165279165'), D('463.3127165279167'); return (R * lon * PI / 180 * cos(lat * PI / 180) + D('20015109.354')) / w, (D('10007554.677003') - R * lat * PI / 180) / w2
if __name__ == '__main__':
    import pyproj
    f = json.loads(pathlib.Path(__file__).with_name('found.json').read_text()); G = f['grids']; worst = {}
    def far(k, v): worst[k] = max(worst.get(k, 0), abs(float(v)))
    for k, rows in f.items():
        if not k.startswith('places') or 'error' in rows: continue
        _, name, target = k.split()
        for r in rows:
            lon, lat = D(r['longitude']), D(r['latitude'])
            if target == 'scene':
                wkt, tr, _ = G[name]; zone = int(wkt.split('zone ')[1].split('N')[0]); x0, y0 = (float(tr.split(f'elt_{q}_2\", ')[1].split(']')[0]) for q in '01'); E, N = F(x0) + 30 * F(r['X']), F(y0) - 30 * F(r['Y'])
                if abs(E - 500000) > 400000: continue                 # beyond the use of a zone
                a, b = degrees(E, N, zone); far('UTM to longitude, degrees', a - lon); far('UTM to latitude, degrees', b - lat); q = pyproj.Transformer.from_crs(32600 + zone, 4326, always_xy=True).transform(float(E), float(N)); far('the same by PROJ, longitude', a - D(q[0])); far('the same by PROJ, latitude', b - D(q[1])); worst['points in UTM'] = worst.get('points in UTM', 0) + 1
                worst.setdefault('eastings modulo 30', set()).add(float(E % 30))
            else:
                p = 30 / (6378137 * float(PI) / 180); far('column of the output in degrees', (D(r['X']) * num(F(p)) - lon) / num(F(p))); worst['points in degrees'] = worst.get('points in degrees', 0) + 1
            for s in (False, True): c, l = modis(lon, lat, s); w = ', stored constants' if s else ', 240 cells in a degree'; far('MODIS column' + w, c - D(r['modis_x'])); far('MODIS row' + w, l - D(r['modis_y']))
            far('line between cells of MODIS less half', D(r['modis_line_x']) - D(r['modis_x']) + D('.5')); far('and in the rows', D(r['modis_line_y']) - D(r['modis_y']) + D('.5')); far('degree cells', D(r['degree_line_x']) - lon + D('.5')); far('degree cells, rows', D(r['degree_line_y']) - lat + D('.5'))
    for k, v in worst.items(): print(f'{k}: {v}')

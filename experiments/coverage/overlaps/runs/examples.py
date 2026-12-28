"""Every example of rule.md, computed by rule.py. Prints one line for each."""
from fractions import Fraction as F
from rule import *
from shared import *
W = rect(78, '13.001', '78.01', '13.009')                                  # in strip 1300
def x(a, b, s='13.001', n='13.009'): return rect(F('78') + F(a) / 100, s, F('78') + F(b) / 100, n)
n = 0
def p(what, v):
    global n; n += 1; print(n, '|', what, '|', v)
def sh(s): return overlaps(W, [(1, s)])
def fig(s): o = sh(s); return show(o)['shared'].get(1, 'does not meet')
print('weights', {j: weight(j) for j in (-1, 0, 1300, 1349, 1350, 2860, 3699, 5999)})
p('W itself', show(sh(W)))
p('west half', fig(x('0', '0.5')))
p('shares a border', fig(x('1', '2')))
p('shares a corner', fig(rect('78.01', '13.009', '78.02', '13.02')))
p('hole', fig([x('0', '1')[0] + x('0.25', '0.75')[0]]))
p('W lies in the hole', fig([rect(77, 12, 79, 14)[0] + rect('77.9', '12.9', '78.1', '13.1')[0]]))
p('two parts that overlap', fig([x('0', '0.5')[0], x('0.25', '0.75')[0]]))
eight = [[[(78, '13.001'), ('78.01', '13.009'), ('78.01', '13.001'), (78, '13.009')]]]
p('figure of eight', fig(eight))
p('loop run twice', fig([[x('0', '0.5')[0][0] * 2]]))
p('triangle below the diagonal', fig([[[(78, '13.001'), ('78.01', '13.001'), ('78.01', '13.009')]]]))
p('two triangles that cross', fig([[[(78, '13.001'), ('78.01', '13.001'), ('78.005', '13.009')]]]))
o = overlaps([[[(78, '13.001'), ('78.01', '13.001'), ('78.005', '13.009')]]], [(1, [[[(78, '13.009'), ('78.01', '13.009'), ('78.005', '13.001')]]])])
p('triangle and the same upside down, share', (o['shared'][1] / o['area'], show(o)))
p('a line', fig([[[(78, 13), ('78.02', '13.01')]]]))
o = overlaps(rect(78, '12.995', '78.01', '13.005'), [(1, rect(78, '12.995', '78.01', 13)), (2, rect(78, 13, '78.01', '13.005'))])
p('across a strip', show(o)); H = [(1, rect(78, '12.995', '78.01', 13)), (2, rect(78, 13, '78.01', '13.005'))]; o = overlaps(rect(78, '12.995', '78.01', '13.005'), H, 'degrees'); print('   the same in degrees', {k: str(v / o['area']) for k, v in o['shared'].items()})
o = overlaps(W, [(1, x('0', '0.5')), (2, x('0.5', '0.9'))]); p('gap', show(o))
o = overlaps(W, [(1, x('0', '0.6')), (2, x('0.4', '1'))]); p('overlap in the layer', show(o))
o = overlaps(W, [(7, x('0', '0.3')), (3, x('0.4', '0.6')), (7, x('0.7', '1'))]); p('one key, two shapes', show(o))
p('largest of it', largest(o))
p('tie', largest(overlaps(W, [(9, x('0', '0.5')), (4, x('0.5', '1'))])))
b = '0.5000000001'
p('nearly a tie', largest(overlaps(W, [(4, x('0', '0.4999999999')), (9, x('0.4999999999', '1'))])))
o = overlaps(W, [(5, x('0.97', '2'))]); p('covers little', (largest(o), largest(o, F(1, 2))))
p('none', largest(overlaps(W, [(5, x('1', '2'))])))
o = overlaps(W, [(4, x('0', '0.9984')), (6, x('0.9984', '0.9994')), (2, x('0.9994', '1'))]); p('list at 0.001', (ordered(o, F(1, 1000)), ordered(o)))
print('--- yields')
p('all known', yields(W, [(300, x('0', '0.6')), (200, x('0.6', '1'))]))
p('60% known', yields(W, [(300, x('0', '0.6')), (None, x('0.6', '1'))]))
p('exactly half', yields(W, [(300, x('0', '0.5'))]))
p('less than half', yields(W, [(300, x('0', '0.4999999')), (None, x('0.4999999', '1'))]))
p('nothing known', yields(W, [(None, W)]))
p('the same 40% twice', yields(W, [(300, x('0', '0.4')), (100, x('0', '0.4'))]))
p('yield 0', yields(W, [(0, x('0', '0.5')), (100, x('0.5', '1'))]))
print('--- rocks, alluvium = 14, basalt = 2, granite = 6')
two = [(2, x('0', '0.3')), (2, x('0.3', '0.6')), (14, x('0.6', '1'))]
p('issue 400 by rock', rocks(W, two, 14)); p('by polygon', rocks(W, two, 14, 'polygon'))
p('blank name', rocks(W, [(0, x('0', '0.7')), (14, x('0.7', '0.9'))], 14))
p('none', rocks(W, [(0, W)], 14))
p('twice the same basalt', rocks(W, [(2, x('0', '0.6')), (2, x('0', '0.6')), (14, x('0.6', '1'))], 14))
print('--- pixels')
g = (78, '13.003', '0.001', '0.001', 2, 3)
farm = rect('78.0005', '13.0015', '78.0025', '13.0025')
v = {(0, 0): 2, (0, 1): 3, (0, 2): 4, (1, 0): 5, (1, 1): 6, (1, 2): 7}
A, I = pixels(farm, g); print({k: str(q / A) for k, q in I.items()})
p('mean', mean(farm, g, v.get)); v2 = dict(v); v2[0, 1] = None; v2[1, 0] = -1; p('two missing', mean(farm, g, v2.get))
p('pixel exactly', mean(rect('78.001', '13.002', '78.002', '13.003'), g, v.get))
p('that pixel missing', mean(rect('78.001', '13.002', '78.002', '13.003'), g, v2.get))
p('partly outside the grid', mean(rect('78.002', '13.002', '78.006', '13.003'), g, v.get)); p('with enough 1/2', mean(rect('78.002', '13.002', '78.006', '13.003'), g, v.get, F(1, 2)))
p('zeros', mean(farm, g, lambda q: 0))
print('--- intensity')
def m(*r): return lambda q: r[q[0]][q[1]]
M = [m([8, 10, 6], [6, 6, 6]), m([6, 11, 6], [9, 6, 6]), m([6, 6, 6], [6, 0, 0])]
for y in range(3): p('year %d' % y, intensity(farm, g, M, y))
p('year 0 with only the first map', intensity(farm, g, M[:1], 0))
p('year 2, zero', intensity(farm, g, M, 2, 'zero')); 
N = [m([8, 8, 8], [8, 8, 8]), m([8, 0, 0], [8, 0, 0])]
p('gap known', intensity(farm, g, N, 1)); p('gap zero', intensity(farm, g, N, 1, 'zero'))
p('never cropped', intensity(farm, g, [m([6, 6, 6], [6, 6, 6])], 0)); p('no land cover', intensity(farm, g, [m([0, 0, 0], [0, 0, 0])], 0))
p('no land cover, zero', intensity(farm, g, [m([0, 0, 0], [0, 0, 0])], 0, 'zero'))
p('three crops everywhere', intensity(farm, g, [m([11] * 3, [11] * 3)], 0))

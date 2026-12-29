"""Small facts on Earth Engine, on constant images."""
from made import *
begin(); N = None
two = lambda a, b, kind='Double': one(a, 'a', kind).addBands(one(b, 'b', kind))
nd = lambda a, b, kind='Double': two(a, b, kind).normalizedDifference(['a', 'b'])
ALL = {
    'nd 3 1': nd(3, 1), 'nd first below 0': nd(-1, 3), 'nd second below 0': nd(3, -1), 'nd both below 0': nd(-1, -3), 'nd 0 0': nd(0, 0), 'nd 0 5': nd(0, 5), 'nd first masked': nd(N, 3), 'nd second masked': nd(3, N),
    'nd in 16 bits 65535 65534': nd(65535, 65534, 'Uint16'),
    'own quotient 3 -1': one(3).subtract(-1).divide(one(3).add(-1)), 'own quotient 1 -1': one(1).subtract(-1).divide(one(1).add(-1)), '1 over 0': one(1).divide(0), '0 over 0': one(0).divide(0),
    'and of a masked': one(N, 'x', 'Uint16').bitwiseAnd(8).eq(0), 'and 24 of 8': one(8, 'x', 'Uint16').bitwiseAnd(24), 'and 31 of 65535': one(65535, 'x', 'Uint16').bitwiseAnd(31),
    'times 0 of masked': one(N).multiply(0), 'root of -1': one(-1).sqrt(), 'root of -1 in an expression': one(-1).expression('1 - sqrt(b(0))'), 'root of 2': one(2).sqrt(),
    'tanh of a quarter': one(.25).tanh(), 'tanh -3': one(-3).tanh(), 'pow minus a half 2': one(-.5).pow(2), 'pow in 16 bits 40001 2': one(40001, 'x', 'Uint16').pow(2),
    'expression 16 bits 2 x and 1': one(65535, 'x', 'Uint16').expression('2*b(0)+1'), 'expression 16 bits 7 over 2': one(7, 'x', 'Uint16').expression('b(0)/2'), '16 bits 1 minus 3': one(1, 'x', 'Uint16').subtract(one(3, 'x', 'Uint16')),
    'masked pixel, line': one(N).multiply(2).add(1), 'clamp of 3 halves': one(1.5).clamp(-1, 1), 'mask by a masked': one(5).updateMask(one(N)), 'mask by one half': one(5).updateMask(.5)}
got = look('small facts', ALL)
if isinstance(got, dict):
    for k in got: print(k, '=', got[k])
    print('masked:', [k for k in ALL if k not in got])
for k, i in (('nd of doubles', lambda: nd(3, 1)), ('nd of 16 bits', lambda: nd(3, 1, 'Uint16')), ('16 bits times 0.0000275', lambda: one(9000, 'x', 'Uint16').multiply(.0000275).add(-.2)), ('32 bits times slope', lambda: one(.3, 'x', 'Float').multiply(1.01991)), ('nd, squared, tanh', lambda: nd(3, 1, 'Uint16').pow(2).tanh()), ('expression with 1.5 on 16 bits', lambda: two(3, 1, 'Uint16').expression('((b(0)-b(1))/(b(0)+b(1)+0.5))*1.5')), ('nd of 32 bits', lambda: nd(3, 1, 'Float'))):
    ask('type: ' + k, lambda: i().bandTypes())
print('requests', total())

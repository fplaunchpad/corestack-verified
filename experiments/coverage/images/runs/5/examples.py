"""The examples of rule_5.md, by rule.py and refuse.py."""
from rule import *
from refuse import refusal
seen = wrong = 0
def is_(name, got, want):
    global seen, wrong
    seen += 1
    if got != want: wrong += 1; print(name, 'gives', got, 'and not', want)
t = lambda v, m, ok=(0,): (v, m, ok); c = lambda *x: clear(list(x))
for v, w in ((8, (0, [0])), (16, (2, [16])), (24, (2, [16]))): is_(1, c(t(v, 16)), w)
for v, w in ((8, 2), (16, 2), (24, 2), (7, 0), (32, 0)): is_(1, c(t(v, 24))[0], w)
for v, m, w in ((64, 63, 0), (128, 63, 0), (32, 63, 2), (9, 0, 0), (65535, 0, 0), (M, 0, 1)): is_(2, c(t(v, m))[0], w)
for ok in ((0, 3), (3, 0, 3)):
    for v in (0, 3, 8): is_(3, c(t(v, 1031, ok))[0], 0)
    for v in (1, 2, 4, 1024, 1027, 65535): is_(3, c(t(v, 1031, ok))[0], 2)
is_(4, c(t(M, 24), t(8, 24)), (1, [M, 8])); is_(4, c(t(8, 24), t(M, 24)), (1, [8, M])); is_(4, c(), (0, []))
L = [forth(*SR)]; ONE = (0, 1, 1); o = lambda j, w: (w, SLOPE['OLI'][j], OFFSET['OLI'][j], 10**5); s = lambda j: ('back', SLOPE['MSI'][j], OFFSET['MSI'][j], 10**5); U4 = forth(*TENTHOUSANDTHS)
def val(x, l=(), lim=None, a=10**6): y, why = value(x, l, lim); return (M if y is M else nearest(y * a)), why
for x, w in ((9000, 47500), (20000, 350000), (0, -200000)): is_(5, val(x, L), (w, 0))
for x, w in ((7272, (M, 4)), (7273, (8, 0)), (43636, (999990, 0)), (43637, (M, 4))): is_(6, val(x, L, ONE), w)
for x, w in ((0, (0, 0)), (1, (10**6, 0)), (2, (M, 4)), (-1, (M, 4))): is_(7, val(x, (), ONE), w)
is_(8, val(1, [o(RED, 'forth')]), (1017810, 0)); is_(8, val(1, [o(RED, 'forth'), o(RED, 'back')]), (10**6, 0))
is_(9, val(20000, L + [o(NIR, 'forth')]), (382914, 0)); is_(9, val(20000, L + [o(NIR, 'back')]), (321144, 0)); is_(9, value(20000, L + [o(NIR, 'forth')])[0], F(3829135, 10**7))
is_(10, val(44000, [forth(*HEAT)], a=1000), (299393, 0)); is_(11, val(M), (M, 3)); is_(11, val(M, L, ONE), (M, 3))
def ix(kind, p, q, lp=(), lq=None, **k): return index(kind, [], (p, lp), (q, lp if lq is None else lq), **k)
d = 'difference'
for p, q, w in ((3, 1, 500000), (1, 3, -500000), (0, 5, -10**6), (2, 1, 333333)): is_(12, ix(d, p, q), (w, 0))
is_(13, ix(d, 0, 0), (0, 6)); is_(13, ix(d, 0, 0, zero='none'), (M, 6)); is_(13, ix(d, 3, -1), (M, 5)); is_(13, ix(d, 3, -1, below='use'), (2 * 10**6, 0)); is_(13, ix(d, 1, -1, below='use', zero='none'), (M, 6)); is_(13, ix(d, M, -1), (M, 3))
is_(14, ix(d, 20000, 9000), (379310, 0)); is_(14, ix(d, 20000, 9000, L), (761006, 0))
two = lambda k, w: ix(k, 20000, 9000, L + [o(NIR, w)], L + [o(RED, w)])
is_(15, two(d, 'forth'), (784066, 0)); is_(15, two(d, 'back'), (736966, 0))
for p, q, w, v in ((400, 500, -85969, -22651), (3000, 500, 726493, 721290)): is_(16, ix(d, p, q, [s(NIR)], [s(RED)]), (w, 0)); is_(16, ix(d, p, q, [U4, s(NIR)], [U4, s(RED)]), (v, 0))
for p, q, w in ((3, 1, 1), (1, 3, 0), (299, 101, 0)): is_(17, ix(d, p, q, a=1), (w, 0))
H = [forth(1, 0, 2)]; C = [forth(1, 0, 100)]
is_(18, ix('soil', 20000, 9000, L), (505571, 0)); is_(18, ix('soil', 20000, 9000, below='use'), (568956, 0)); is_(18, ix('soil', 1, -2, H, below='use', zero='none'), (M, 6))
for p, q, w in ((1, 0, 10**6), (2, 1, 438447), (0, 3, -2 * 10**6), (20000, 9000, 549994)): is_(19, ix('modified', p, q), (w, 0))
is_(19, ix('modified', 20000, 9000, L), (507217, 0)); is_(20, ix('modified', 1, 0, H), (10**6, 0)); is_(20, ix('modified', 1, -2, H, below='use'), (M, 7)); is_(20, ix('modified', 1, -2, H), (M, 5))
for p, q, w in ((75, 25, 1), (75, 26, 0), (25, 75, 0), (25, 76, -1)): is_(21, ix('modified', p, q, C, a=1), (w, 0))
k = 'kernel'
for p, q, w in ((3, 1, (244919, 0)), (1, 3, (244919, 0)), (1, 0, (761594, 0)), (5, 5, (0, 0)), (0, 0, (0, 6))): is_(22, ix(k, p, q), w)
is_(23, ix(k, 20000, 9000, L), (522033, 0)); is_(23, two(k, 'forth'), (547469, 0)); is_(23, two(k, 'back'), (495346, 0))
is_(24, ix(k, 1, 0, a=1, b=2), (0, 0)); is_(24, ix(k, 3, -1, a=1, b=2, below='use'), (0, 0))
try: ix(k, 11, -9, a=1, b=2, below='use'); is_(24, 'decided', 'too close')
except AssertionError: seen += 1
A = [356, 130, 373, 85, 72]; stored = [9000, 9500, 10000, 9000, 20000]
is_(25, mixture([], [(x, L) for x in stored], A, -18, 1016), (63076, 0)); is_(25, mixture([], [(x,) for x in stored], A, -18, 1016, a=1), (10211, 0))
is_(26, mixture([], [(5,)], [-2], 1, 2, a=1), (-4, 0)); is_(26, mixture([], [(M,)], [0], 0, 1), (M, 3))
is_(27, mixture([], [(M,), (-1, (), ONE)], [1, 1], 0, 1), (M, 3)); is_(27, mixture([], [(-1,), (2, (), ONE)], [1, 1], 0, 1), (M, 4))
b = lambda x=1, n=1, m=1, lim=None: (x, [('forth', m, 0, 1)] * n, lim); q = lambda v=0, m=0, n=1: (v, m, [0] * n)
for kw, w in ((dict(tests=[q()] * 5), 'Size'), (dict(tests=[q(n=0)]), 'Size'), (dict(tests=[q(n=17)]), 'Size'), (dict(tests=[q(n=16)] * 4), None), (dict(tests=[q(65536)]), 'Test'), (dict(tests=[q(m=-1)]), 'Test')): is_(28, refusal(**kw), w)
for kw, w in ((dict(bands=[b(n=4)]), 'Size'), (dict(bands=[b(n=3)]), None), (dict(bands=[b(m=0)]), 'Line'), (dict(bands=[b(lim=(1, 0, 1))]), 'Limits'), (dict(bands=[b(lim=(1, 1, 1))]), None), (dict(bands=[b(10**9 + 1)]), 'Value'), (dict(weights=[]), 'Size'), (dict(bands=[b()] * 9, weights=[1] * 9), 'Size'), (dict(bands=[b()] * 8, weights=[1] * 8), None), (dict(bands=[b()], weights=[1], over=0), 'Weight'), (dict(bands=[b()], a=0), 'Scale')): is_(29, refusal(**kw), w)
is_(29, val(10**9, [('back', 1, 0, 10**9)] * 3, a=10**9), (10**45, 0))
is_(30, refusal(tests=[q(65536)], bands=[b(n=5)]), 'Size'); is_(30, refusal(bands=[b(10**9 + 1, m=0)]), 'Value'); is_(30, refusal(tests=[q(8, 24)], bands=[b(m=0)]), 'Line')
for v, w in ((F(3, 10), .09), (F(6, 10), .35), (F(8, 10), .56)): is_('section 9', round(float(tanh(v * v)), 2), w)
print(seen, 'answers,', wrong, 'wrong')

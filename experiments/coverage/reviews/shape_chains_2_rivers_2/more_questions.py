"""Ten more answers by hand for section 6, for mistakes that no answer by hand of examples.py finds: more_questions.py FOLDER asks the program in FOLDER and model.py."""
import os, pathlib, sys, tempfile
sys.path.insert(0, os.environ.get('BESIDE') or str(pathlib.Path(__file__).resolve().parent.parent / 'shape_chains_2'))
import examples as e, model
F, M, k = e.F, None, 108_263_475  # k thousandths of a mm are 0.001 degree to the east at 13.5
def hand():
    out = []; step = e.level('13.5', '78.001', '78.002'); add = lambda name, q, a: out.append((name, q, list(a))); one = lambda name, lines, *rivers: add(name, e.river_question(lines), e.streams(rivers))
    one('a line and the same line the other way round', [('a', step), ('b', []), ('A', e.level('13.5', '78.002', '78.001'))], (1, 2 * k), (2, 0))
    one('two lines of a river that nearly meet', [('a', step), ('a', e.level('13.5', '78.002005', '78.003'))], (1, k + e.long_('0.000995', 0)))
    one('150 rivers', [(f'{i:03}', step) for i in range(150)], *((i + 1, k) for i in range(150)))
    one('1,500 lines of one river, of two edges each', [('a', e.path(('78.001', '13.5'), ('78.002', '13.5'), ('78.001', '13.5')))] * 1500, (1, 3000 * k))
    # By the numbers of the signs: 0, 11, 12 and 127 are signs like others.
    one('signs without a picture, and unnamed', [(n, step) for n in ('ab', 'a\x0bb', 'a\x0cb', 'a b', 'a\x00b', 'a\x7fb', 'unnamed', M)], *((i, k) for i in (5, 2, 3, 4, 1, 6, 7, 8)))
    # A band from 78.004 to 78.006 as a hole that stands out in the south and the north: 10 by 10 less 2 by 20 squares. Where it is in the part the place is in two rings and out, and beyond the part it is in one and in.
    band = [[e.box(78, '13.495', '78.01', '13.505'), e.box('78.004', '13.49', '78.006', '13.51')]]; lake = lambda s, n: (M, e.rect(78, s, '78.01', n))
    add('a hole whose corners are all outside its part', e.river_question([('a', e.level('13.5', 78, '78.01')), ('b', e.level('13.507', 78, '78.01'))], [lake('13.5', '13.501'), lake('13.507', '13.508')], band), e.streams([(1, 8 * k), (2, 2 * k)], [e.ground('0.000008'), e.ground('0.000002')]))
    # An outline of 100 bars or with 100 holes, each 0.00004 degree wide and as far from the next one: from 78.001 to 78.00896.
    bars = [[e.box(F('78.001') + F(i, 12500), '13.4995', F('78.001') + F(2 * i + 1, 25000), '13.5005')] for i in range(100)]; line = [('a', e.level('13.5', '78.001', '78.009'))]; pond = [(M, e.rect('78.001', '13.5', '78.009', '13.5005'))]
    add('an outline of 100 parts', e.river_question(line, pond, bars), e.streams([(1, 4 * k)], [e.ground('0.000002')], east='78.00498'))
    add('an outline with 100 holes', e.river_question(line, pond, [[e.box('78.001', '13.4995', '78.009', '13.5005'), *(b[0] for b in bars)]]), e.streams([(1, 4 * k)], [e.ground('0.000002')], east='78.00502'))
    # 600 stairs of 0.000005 degree: 600 * 601 / 2 = 180,300 squares, with 1,202 corners.
    t = F(1, 2 * 10 ** 5); stairs = [[e.ring(('78.001', '13.5'), ('78.004', '13.5'), *(c for i in range(600) for c in ((F('78.004') - i * t, F('13.5') + (i + 1) * t), (F('78.004') - (i + 1) * t, F('13.5') + (i + 1) * t))))]]
    add('a pond of 1,202 corners', e.river_question([], [(M, stairs)]), e.streams([], [e.ground(180_300 * t * t)]))
    # A third of a millionth of a degree further north a degree to the east is a mm shorter: 108,263,474.
    add('the scale is that of the centre in 10^-9 degree', e.river_question([('a', step)], [], e.rect(78, '13.495000321', '78.01', '13.505000321')), e.streams([(1, k - 1)], north='13.500000321', kx=108_263_474))
    return out
if __name__ == '__main__':
    l = hand(); bad = 0
    with tempfile.TemporaryDirectory() as t: got = e.answers(sys.argv[1], [q for _, q, _ in l], pathlib.Path(t)) if len(sys.argv) > 1 else [e.text(a) for _, _, a in l]
    for (n, q, a), g in zip(l, got):
        m = model.shape_chains(q)
        if e.text(a) != g or m != a: bad += 1; print(n, '| wanted', e.text(a)[:300], '| program', g[:300], '| model', e.text(m)[:300])
    print(len(l), 'questions,', bad, 'wrong'); sys.exit(bad > 0)

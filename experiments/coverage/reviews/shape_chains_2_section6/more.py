"""Questions of section 6 with an answer by hand, for the changes that no answer by hand in examples.py finds. more.py FOLDER asks the program."""
import sys, pathlib
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / 'shape_chains_2'))
import examples as e, model
M = None; mm = lambda v: (2 * v + 1000) // 2000; K = 1_197_746_466; STEP = 108_263_475  # thousandths of a mm in 0.001 degree to the east at 13.5
def hand():
    """In the outline of the rule, (78, 13.495, 78.01, 13.505), 0.001 degree is STEP to the east and 110,634,813 to the north."""
    out = []; tail = (78_005 * 10 ** 6, 135 * 10 ** 8, e.KX, e.KY); step = e.level('13.5', '78.001', '78.002'); add = lambda name, q, *a: out.append((name, q, list(a)))
    # Open to the east between 13.498 and 13.502 from 78.005 on: 100 - 20 = 80 squares, the centre at (100 * 5 - 20 * 7.5) / 80 = 4.375. A line along 78.008 from 13.496 to 13.504 is in for 2 and 2 of its 8 parts.
    c = [[e.ring((78, '13.495'), ('78.01', '13.495'), ('78.01', '13.498'), ('78.005', '13.498'), ('78.005', '13.502'), ('78.01', '13.502'), ('78.01', '13.505'), (78, '13.505'))]]
    add('both ends are in, the middle is out', e.river_question([('a', e.path(('78.008', '13.496'), ('78.008', '13.504')))], [], c), 0, 1, 1, mm(4 * 110_634_813), 78_004_375_000, *tail[1:])
    long = e.level('13.5', -180, 180); small = e.rect(78, '13.499995', '78.00001', '13.500005')
    add('a hundredth of a degree of a line of 360', e.river_question([('a', long)]), 0, 1, 1, mm(10 * STEP), *tail)
    add('a hundred-thousandth of a degree of a line of 360', e.river_question([('a', long)], [], small), 0, 1, 1, 1083, 78_000_005_000, *tail[1:])   # 1,082.63475 mm
    add('a pond of half a square metre', e.river_question([], [(M, e.rect('78.002', '13.5', '78.00201', '13.500005'))]), 0, 0, 5989, *tail)              # 0.00001 * 0.000005 * 100,000 * K = 5,988.7
    stairs = [[e.ring(('78.001', '13.5'), ('78.002', '13.5'), *(p for i in range(100) for p in ((e.F('78.002') - e.F(i, 10 ** 5), e.F('13.5') + e.F(i + 1, 10 ** 5)), (e.F('78.002') - e.F(i + 1, 10 ** 5), e.F('13.5') + e.F(i + 1, 10 ** 5)))))]]
    add('a pond of 202 corners', e.river_question([], [(M, stairs)]), 0, 0, 60_486_197, *tail)                                                          # 5,050 squares of 0.00001 degree: 0.0505 * K = 60,486,196.5
    add('1,500 parts', e.river_question([('a', step * 1500)]), 0, 1, 1, mm(1500 * STEP), *tail)
    loop = [('78.002', '13.499'), ('78.004', '13.499'), ('78.004', '13.501'), ('78.002', '13.501'), ('78.002', '13.499')]; round_ = 4 * STEP + 4 * 110_634_813
    add('a line that ends where it began', e.river_question([('a', e.path(*loop))]), 0, 1, 1, mm(round_), *tail); add('once round and one side again', e.river_question([('a', e.path(*loop, loop[1]))]), 0, 1, 1, mm(round_ + 2 * STEP), *tail)
    names = ['na.', 'Asha River', 'NA', 'Asha Nadi', 'Asha']; add('nadi, river and na.', e.river_question([(n, step) for n in names]), 0, 5, *(v for i in (5, 4, 2, 1, 3) for v in (i, mm(STEP))), *tail)
    # From the equator 50 strips to each side, 1.5 degrees wide: 1,500 cells in each strip. The 50 values of K from the formula of the rule add up to 61,544,600,156.
    add('a lake of 18,463 square km', e.river_question([], [(M, e.rect(78, '-0.5', '79.5', '0.5'))], e.rect(78, '-0.5', '79.5', '0.5')), 0, 0, 2 * 1500 * SUM, 78_750_000_000, 0, 111_319_491, 110_574_276)
    return out
SUM = 61_544_600_156
if __name__ == "__main__":
    import tempfile
    l = hand(); bad = 0
    with tempfile.TemporaryDirectory() as t: got = e.answers(sys.argv[1], [q for _, q, _ in l], pathlib.Path(t))
    for (n, q, a), g in zip(l, got):
        if e.text(a) != g or model.shape_chains(q) != a: bad += 1; print(n, "| wanted", e.text(a), "| program", g, "| model", e.text(model.shape_chains(q)))
    print(len(l), "questions,", bad, "wrong"); sys.exit(bad > 0)

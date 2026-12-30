"""Questions about an area with answers by hand: more_examples.py PROGRAM. The scores of the cells are those that examples.py has by hand for one cell: 14 and 115 after 10 20 30, 248 after 197 dry years more,
and 0.144 in thousandths. No model is asked."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / 'rain_scores')); import examples as e
M, P, G = None, [10, 20, 30], 10 ** 9; both = [[p, p] for p in P]; dry = [0] * 197
def by_hand():
    yield 'weights 3,000,000 and 1,000,000', e.area([20, 30], both, weights=(3_000_000, 1_000_000)), [0, 39, 0, 4_000_000, 14, 0, 115, 0]
    yield 'weights 5,000 and 15,000', e.area([20, 30], both, weights=(5_000, 15_000)), [0, 90, 0, 20_000, 14, 0, 115, 0]
    yield 'a cell of 200 years, three of them wet', e.area([20], [[p] for p in dry + P], weights=(1,)), [0, 248, 0, 1, 248, 0]
    yield 'a missing cell with fine 1,000', e.area([20, M], both, fine=1000), [0, 14, 0, 1, 144, 0, M, 1]
    yield 'the same with short', e.area([20, M], both, fine=1000, short=1), [0, M, 2, 1, 144, 0, M, 1]
    yield 'fine 500', e.area([20], [[p] for p in P], weights=(1,), fine=500), [0, 14, 0, 1, 72, 0]
    yield 'fine 37', e.area([20], [[p] for p in P], weights=(1,), fine=37), [0, 14, 0, 1, 5, 0]          # 0.144 * 37 = 5.3, and 5 / 37 = 0.135
    n = 1000; yield 'the last of 1,000 cells', e.area([M] * (n - 1) + [30], [[p] * n for p in P], weights=range(1, n + 1)), [0, 115, 0, n, *[M, 1] * (n - 1), 115, 0]
    yield '1,000 cells and 200 past windows', e.area_of([(3, 4)] + [(0, 1)] * 200, [1] * n, []), [0, M, 1, 0, *[M, 1] * n]
    for kind, make, a in (('a score', e.rain, [0, M, 3, 1, 0]), ('an area', e.area_of, [0, M, 1, 0, M, 3])): yield f'84,005 days, {kind}', make([(84_004, 84_005), (0, 1)], [1], [[i, 0] for i in range(84_005)]), a
def check(run):
    every = list(by_hand()); got = e.answers(run, [e.text(q) for _, q, _ in every]); bad = [(n, g[:80], e.text(a)[:80]) for (n, _, a), g in zip(every, got) if g != e.text(a)]
    for x in bad: print('WRONG', *x, sep=' | ')
    print(f'more examples: {len(every)}, {len(bad)} wrong'); return bool(bad)
if __name__ == '__main__': sys.exit(check(sys.argv[1]))

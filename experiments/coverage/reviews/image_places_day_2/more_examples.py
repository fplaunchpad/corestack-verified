"""Answers by hand to add to examples.py of image_places/day, one h(...) for each. Each of the eight numbers alone is above 0, or stands beside one other, so that no two of them can change places.
Feature 7 is (0.356 B1 + 0.130 B2 + 0.373 B3 + 0.085 B4 + 0.072 B5 - 0.018) / 1.016. With B1 = 10,160 alone it is (3616.96 - 0.018) / 1.016 = 3559.98228..., with B2 1299.98..., B3 3729.98...,
B4 849.98... and B5 719.98... So a limit of 1,000 parts B1, B2 and B3 from B4 and B5, one of 3,000 B2 from B1 and B3, one of 3,650 B1 from B3, and one of 800 B4 from B5.
B6 and B7 have no part in it: feature 5 is (B6 - B5) / (B6 + B5), and feature 6 is (B5 - B7) / (B5 + B7)."""
def eight_numbers():
    global group; group = 'numbers'
    def one(k, limit, feature=7, beside=()): return ask(bands=tuple(10_160 if i == k or i in beside else 0 for i in range(8)), forests=[(8, [[(feature, limit * G, 1, 2), 100, 200]])])
    for k, above in ((0, (800, 1000, 3000)), (1, (800, 1000)), (2, (800, 1000, 3000, 3650)), (3, (800,)), (4, ()), (5, ()), (6, ()), (7, ())):
        for limit in (800, 1000, 3000, 3650): h(f'number {k + 1} alone, limit {limit}', one(k, limit), 0, 200 if limit in above else 100, 0, 8)
    # B4 alone is 849.98 and B5 719.98, which 800 parts. B5 to B7 and T alone: feature 5 is -1, 1, 0 and 0, and feature 6 is 1, 0, -1 and 0. Feature 8 is 0.00341802 * 10,160 + 149 = 183.7 for T, and else 149.
    for k, five, six, eight in ((4, 100, 200, 100), (5, 200, 100, 100), (6, 100, 100, 100), (7, 100, 100, 200)):
        for feature, limit, want in ((5, 0, five), (6, 0, six), (8, 150, eight)): h(f'number {k + 1} alone, feature {feature}', one(k, limit, feature), 0, want, 0, 8)
    h('number 7 alone, feature 6 at -1', one(6, -1, 6), 0, 100, 0, 8); h('number 6 alone, feature 6 at -1', one(5, -1, 6), 0, 200, 0, 8)

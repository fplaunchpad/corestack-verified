# Bounds of the gamma distribution

The SPI of [`../indices`](../indices/rule.md) needs G(x) = P(a, a x / m), the probability of a rain of at most x. The shape a and the mean m come from the rain of the past years. This folder gives two whole numbers of billionths with G between them, with a certificate for them. [`gamma.ml`](gamma.ml) makes the certificate and checks it. A theorem in Lean says that a certificate that passes the check gives bounds of G, with the definition of G in [`../indices/lean/Spi.lean`](../indices/lean/Spi.lean) and the gamma distribution of Mathlib.

```
gamma/build.sh                                       # the proofs in Vox, 5 s
python3 -I gamma/lean/check.py keep                  # the proofs in Lean, 25 s and 3.3 GB on disk; without `keep` it is removed
../.tools/venv/bin/python gamma/real.py [weekly|clear]    # 22,572 windows of Chintamani, 20 s
../.tools/venv/bin/python gamma/edges.py             # 316 made-up windows
../.tools/venv/bin/python gamma/join.py              # the definition in Vox against the one in Lean
../.tools/venv/bin/python gamma/breaks.py not        # deliberate mistakes; `lean:` for those in Lean
```

## The rule

The gamma function, powers and exponentials cancel. With y = a x / m,

- G = S d / (1 + S d), where S = S(0) and d = d(0)
- (a + i) S(i) = 1 + y S(i+1), and 0 <= S(i) <= 1 / (a + i - y) when y < a + i. This is the part of the integral up to x.
- d(i) = y + (i + 1 - a) u(i) and u(i) = d(i+1) / (d(i+1) + i + 1), and 0 <= u(i) <= 1. This is the part from x on.

Both are run backwards from their bounds at a large i, with intervals for a, y, S and u. So nothing has to be said about how P changes with a.

- With g = ln m - mean ln, the shape is the positive number with 12 g a^2 = 6 a + 1. The two ends of an interval are checked by this equation, without a root.
- w g is the logarithm of one fraction: the product over the w wet years of m over the rain. Powers of 2 are taken out, and the series of ln((1+t)/(1-t)) gives the rest. The bounds of ln 2 are those of Mathlib.
- Fractions are whole numbers over 10^20. [`gamma_spec.ml`](gamma_spec.ml) has the inequalities.
- G rises with x. So a certificate for a larger window also gives a bound from above, and one for a smaller window a bound from below.

## What is proved

- **Lean, [`Gamma.lean`](lean/Gamma.lean)**: the three lines above for all a, y > 0 (`cdf_eq`, `S_step`, `S_start`, `u_step`, `u_range`).
- **Lean, [`Answer.lean`](lean/Answer.lean)**: when `bounded` holds, g_low / 10^9 <= G <= g_high / 10^9 (`bounded_is_right`). This covers the logarithm, the shape and both recursions, for any number of years and any whole numbers. `low_verdict` and `not_low_verdict` go on to the index: with the arithmetic of `verdict` in `indices_spec.ml`, "low" means that the SPI is under -1.5, and "not low" that it is not. They hold for a window with rain. For one without, `Spi.H_zero` needs no bounds.
- **Vox, `gamma.ml`**: every answer of `bounds` is `bounded`. An answer without a certificate that passes is 0 and 1.
- **Vox, [`handover.ml`](handover.ml)**: from the record of images that `../indices` reads, the past years and the window are the totals `fallen` of its definition, and years with rain are counted as there. `decide` gives its `verdict` with these bounds.

## What is not proved

- **That the definitions in Vox and in Lean are the same.** [`lean/same.py`](lean/same.py) compares the text of all inequalities, from `odd_ok` to `bounded`. It does not see how `&&` and `||` are nested. The four sums and products over the past years are written differently. `join.py` runs both definitions on right and changed certificates. That `chance` and `verdict` are the arithmetic of the two theorems on the verdict is joined by reading.
- **That there is an answer.** The contract also allows 0 and 1 for every window, which `../indices` calls "open". Only the tests show that this does not happen where it should not.
- **That a gamma distribution, and Thom's shape, are right for rain.** They are the definition.

## What the tests say

- Real data: all 22,572 windows are decided, each with the verdict in use: 423 low, 22,149 not low. The widest bounds are 6 billionths apart. All hold the number of scipy and lie within the bounds in use. The H nearest to the limit is 0.0000882 away.
- Made-up windows: shapes from 0.05 to 200,000. Windows within a ten-millionth of the limit are decided for shapes up to 200. At a shape of 13,000 the bounds are about 1,300 billionths apart.
- Open: a window without rain, fewer than two different wet totals, and a shape over about 50,000, which needs more than 100,000 steps. Far below the mean, or far above it, one bound comes from another window and the other is 0 or 1.

## What `../indices` has to exchange

`g_low` and `g_high` are inputs of `Indices_season.input`, and its contract takes them as given.

1. Take the two arrays out of the input. In `side_in` call `Handover.decide i.rain i.first_rain i.cells (19 + k) (i.year - i.first_rain)` in place of `verdict_of`. `Handover.for_window` gives the bounds alone.
2. The result has to carry what `decide` returns for each window, the totals and the certificate, and the contract has to say `Handover.right` of it. Otherwise the caller has only a verdict for some bounds.
3. `real.py`, `data.py` and `run.ml` lose the bounds, and scipy stays for comparison only. `../source/season` loses `low` and `high` of `season`.
4. `decide` is not `total`, since what makes the certificate is not. `side_in` is, so it and its callers lose that, or the bounds are worked out before.

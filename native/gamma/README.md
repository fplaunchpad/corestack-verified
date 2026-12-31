# Bounds of the gamma distribution

The SPI of [`../indices`](../indices/rule.md) needs G(x) = P(a, a x / m), the probability of a rain of at most x. The shape a and the mean m come from the rain of the past years. This folder gives two whole numbers of billionths with G between them, with a certificate for them. [`gamma.ml`](gamma.ml) makes the certificate and checks it. A theorem in Lean says that a certificate that passes the check gives bounds of G, with the definition of G in [`../indices/lean/Spi.lean`](../indices/lean/Spi.lean) and the gamma distribution of Mathlib.

```
gamma/build.sh                                       # the proofs in Vox, 5 s
python3 -I gamma/lean/check.py keep                  # the proofs in Lean, 45 s and 3.3 GB on disk; without `keep` it is removed
../.tools/venv/bin/python gamma/real.py [weekly|clear]    # 22,572 windows of Chintamani, 55 s
../.tools/venv/bin/python gamma/edges.py             # 827 made-up windows, 100 s
../.tools/venv/bin/python gamma/limits.py 0 200      # which windows are open, by shape, share of the mean and dry years, 3 min; six such ranges, 9 min for all
../.tools/venv/bin/python gamma/join.py              # both definitions on the same certificates
../.tools/venv/bin/python gamma/breaks.py not        # deliberate mistakes; `lean:` and `said:` for those in Lean
```

## The rule

The gamma function, powers and exponentials cancel. With y = a x / m,

- G = S d / (1 + S d), where S = S(0) and d = d(0)
- (a + i) S(i) = 1 + y S(i+1), and 0 <= S(i) <= 1 / (a + i - y) when y < a + i. This is the part of the integral up to x.
- d(i) = y + (i + 1 - a) u(i) and u(i) = d(i+1) / (d(i+1) + i + 1), and 0 <= u(i) <= 1. This is the part from x on.

Both are run backwards from their bounds at a large i, with intervals for a, y, S and u. So nothing has to be said about how P changes with a.

- With g = ln m - mean ln, the shape is the positive number with 12 g a^2 = 6 a + 1. The two ends of an interval are checked by this equation, without a root.
- w g is the logarithm of one fraction: the product over the w wet years of m over the rain. Powers of 2 are taken out, and the series of ln((1+t)/(1-t)) gives the rest. The bounds of ln 2 are those of Mathlib.
- Fractions are whole numbers over 10^60. The rounding of each step adds up over the steps, whose number grows with the shape. The further a window is from the mean, the more places it needs. After dry years the limit is far from the mean of the wet ones: with 3 of 45 years dry it is over three deviations away. Over 10^30 and 10^40 such windows stay open from a shape of 6,000 or 20,000 on. [`gamma_spec.ml`](gamma_spec.ml) has the inequalities.
- G rises with x. So a certificate for a larger window also gives a bound from above, and one for a smaller window a bound from below.

## What is proved

- **Lean, [`Gamma.lean`](lean/Gamma.lean)**: the three lines above for all a, y > 0 (`cdf_eq`, `S_step`, `S_start`, `u_step`, `u_range`).
- **Lean, [`Answer.lean`](lean/Answer.lean)**: when `bounded` holds, g_low / 10^9 <= G <= g_high / 10^9 (`bounded_is_right`). This covers the logarithm, the shape and both recursions, for any number of years and any whole numbers. `low_verdict` and `not_low_verdict` go on to the index: with the arithmetic of `verdict` in `indices_spec.ml`, "low" means that the SPI is under -1.5, and "not low" that it is not. They hold for a window with rain. For one without, `Spi.H_zero` needs no bounds.
- **Lean, [`Results.lean`](lean/Results.lean)**: the exact statements that `check.py` asks for, about the definitions that the program uses. Only the three axioms of Lean and Mathlib are allowed. `check.py` then compares the three theorems and the translated definitions, as Lean has read them, with the kept text [`Said.txt`](lean/Said.txt).
- **Vox, `gamma.ml`**: every answer of `bounds` is `bounded`. An answer without a certificate that passes is 0 and 1.
- **Vox, `gamma.ml`**: `bounds` is total. Each loop that makes a certificate has a number of steps.
- **Vox, [`handover.ml`](handover.ml)**: `side` defines the verdict of a window from the record that `../indices` reads. Its bounds are those of `Gamma.bounds` for the totals `fallen` of the past years and of the window. The contract of `Gamma.bounds` is all that is known of them. `side_is_supported` says, for every record, window and year, that these bounds are `bounded`, and which inequality the verdict rests on. These are the premises of `low_verdict` and `not_low_verdict` with rain, and of `Spi.low_is_right` and `Spi.not_low_is_right` without. `years_are` says a second time which years and days the totals are of, and `side_is_supported` that the window has the same four weeks in its own year. "Open" is only possible with rain and with bounds that leave room on both sides of the limit.

So the caller has a verdict and no certificate. What it rests on is a law, and Lean adds that "low" then means SPI < -1.5 and "not low" that it is not.

## What is not proved

- **The step from Vox to Lean.** [`translate.py`](lean/translate.py) writes `gamma_spec.ml` in Lean from the syntax tree of the compiler, and that is trusted. [`Same.lean`](lean/Same.lean) proves each definition equal to the one in `Answer.lean`, with the sums and products over any number of years. `join.py` runs both on right and changed certificates, which would show a mistake of the translator. That `supported` in `handover.ml` has the premises of `Same.low` and `Same.not_low` is joined by reading.
- **That there is an answer.** The contract also allows 0 and 1 for every window, which `../indices` calls "open", and drought reads as missing. Only the tests show that this does not happen where it should not.
- **That a gamma distribution, and Thom's shape, are right for rain.** They are the definition.

## What the tests say

- Real data: all 22,572 windows are decided, each on the same side as by the G of scipy: 423 low, 22,149 not low. The widest bounds are 6 billionths apart. All hold the number of scipy. The H nearest to the limit is 0.0000882 away.
- Made-up windows: shapes from 0.05 to 200,000, and 3 to 200 past years. Windows within a ten-millionth of the limit are decided for shapes up to 200. At the limit and at the mean the bounds are 1 billionth apart for shapes from 13,000 to 49,000.
- Open: fewer than two different wet totals, a shape over about 50,000, which needs more than 100,000 steps, and some windows near the limit after uneven years. A window without rain needs no bounds and is never open.
- **`limits.py`**: 3,521 windows for shapes from 0.15 to 80,000, with 3 to 45 past years of which 0 to 3 are dry, from a ten-thousandth of the limit to 1,000 times the mean. From a shape of 1 to 49,775 none is open, and each side is that of scipy. From 50,271 on nearly all are.
- **Small shapes.** A window near the limit can be open where the limit is under about a thousandth of the mean. Without dry years that is under a shape of about 0.31. With them it is up to 0.33 for 1 dry year of 40, 0.48 for 2 of 36, and 0.91 for 1 of 15 or 3 of 45. The rate there is down to 10^-9, and more steps do not help. Bounds by way of another window would: G(x) / G(v) is (x / v)^a times a factor that few steps give. That needs a certificate for a power, which is not made. The smallest shape in the real data is 1.95.
- In 300 made-up windows with shapes from 0.1 to 1 and no dry year 27 are open, up to a shape of 0.31. `edges.py` fails when it is more than 30 or when the shape is larger.
- `breaks.py` plants 96 mistakes in the code, the hand-over, the definitions and the check in Lean, and all are found. Four of them are texts that mean something else for Lean than for a reader or for Vox, or that say less, with proofs that fit. Among them are a window of one week beside past years of four, and a sum without the years after the 50th.

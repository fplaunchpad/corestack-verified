# What the score with a gamma distribution needs

[rule_7.md](../../experiments/coverage/images/rule_7.md) gives a second way for the score of the rain, `gamma`. No part of it is defined, proved or answered here. This page says what a proof of it needs.

## The question to decide

With H = q + (1 - q) · G(x), cut to 10^-6 and 1 - 10^-6, the answer is the largest whole k with N(e) ≤ H for e = (2k - 1) · b / (2a). A program can guess k with machine numbers. What has to be proved is N(e_k) ≤ H < N(e_{k+1}): two comparisons, each between one value of N and H. Everything but N and G in it is a fraction.

**The width.** Reason 5, "not decided", is allowed only when some N(e) is within 10^-12 of H, or when x > 0 and α is below 1 or above 10,000. When the bounds of N(e) and those of H overlap, the two numbers are no further apart than both widths together. So both together have to be at most 10^-12, for example 5 · 10^-13 each. H is as wide as G at most.

| Bounds of | Width | Range |
|---|---|---|
| N(e) | 5 · 10^-13 | each fraction e with \|e\| < 4.76. Beyond that the cuts decide, which needs N(4.753) and N(4.754) only. There is no table: `a` and `b` go up to 10^9, so e is any fraction, and with `a` / `b` = 1,000 there are about 9,500 values of k |
| G(x) | 5 · 10^-13 | α from 1 to 10,000 and each x > 0, with 2 to 200 wet years. Beyond some distance from the mean 0 or 1 is near enough |

A width alone does not make the program right. It also has to be proved that the bounds are always this narrow in that range, or the program could give reason 5 for everything.

## What is there

- **[native/gamma](../gamma/README.md)**: G between two whole numbers of billionths, with a certificate that Vox checks and Lean proves right (`bounded_is_right`) for the real gamma distribution of Mathlib and the shape of Thom, for any number of years. That is a width of 10^-9 at best, up to 6 · 10^-9 in the real data. Inside it has 60 digits, which are enough. Its README says that the narrowness is only tested, and that windows with a small rate y = α x / m stay open.
- **[native/indices](../indices/README.md)**, `lean/Spi.lean`: the definitions of N, H, the cuts and the SPI, that there is exactly one SPI, and N at one point, -1.5, to 10^-9. The way of the proof, a series for e^(-t²/2) and the bounds of π of Mathlib, serves for any e. Its bounds of 1 / √(2π) are 10^-12 wide, which is too much: they are multiplied by up to 1.26.
- **[native/zones](../zones/README.md)**: e^x to 10^-36 for \|x\| ≤ 1/2 (`powers_near`), and ln 2.
- **[native/drought_layers](../drought_layers/README.md)**: nothing for this. It has no logarithm, exponential or distribution, and only its rounding could be used.
- **Here**: the totals, the reasons 1 to 4 but for the counts of wet years, and the format can be kept for `gamma`.

## What would be proved in Lean

1. **N(e) for any fraction e.** The series of the integral, Σ (-1)^i e^(2i+1) / (2^i i! (2i+1)), with its error. At 4.76 the largest term is 2,175. 50 terms leave 8 · 10^-14 and 55 terms 3 · 10^-17. 1 / √(2π) to 10^-15 follows from the 20 digits of π in Mathlib. This is `N_bounds` with e and the number of terms as variables.
2. **Finer certificates.** `endOk`, `windowOk`, `bounded` and `bounded_is_right` with 10^13 in the place of 10^9. The proofs do not depend on this number.
3. **A small rate.** Doubling the number of steps until the bounds were 10^-13 apart gave, with 45 digits and shapes that are no whole numbers:

   | α | 1.1 | 1.1 | 1.1 | 1.1 | 5.4 | 5.4 | 100.5 | 1,000.5 | 10,000.5 |
   |---|---|---|---|---|---|---|---|---|---|
   | y | 0.1 | 0.01 | 0.001 | 0.00002 | 0.1 | 5 | 60 | 900 | 9,600 |
   | steps | 512 | 4,096 | 32,768 | 1,048,576 | 256 | 32 | 128 | 256 | 1,024 |

   So the steps grow like 30 / y, and native/gamma stops at 100,000. G is still 6 · 10^-6 at the fourth of them, so 0 is not near enough. Below about y = 0.01 another way is needed: G(x) / G(v) = (x / v)^α · e^(y(v) - y(x)) · S(x) / S(v), with S as in native/gamma and v a window for which the steps are few. This needs certificates for e^(α ln(x / v)), and a theorem for the quotient.
4. **That the bounds are always narrow enough**, for all α from 1 to 10,000: how fast both recursions close, how the rounding adds up over the steps, and that the search for the shape ends near enough.
5. **The step to the answer**: from the two comparisons to "k is the nearest whole number to z · a / b" for the z with N(z) = H. `N_strictMono` and `exists_unique_index` are there.

In Vox: the loops that make the certificates, and the contract that reason 5 is given only when it is allowed.

## An estimate

Steps 1, 2 and 5 are routine: about 300 lines of Lean, most of them step 1. Step 3 is new and bounded, about 300 lines and a second kind of certificate. **Step 4 is the hard part**, and nothing in native/gamma is a start for it. The recursion for S is easy, as each step divides the error by (α + i) / y. That for u is not: its steps shrink the error only by about 1 - 2 √(y / i), and to prove this u has to be held away from 1 first, for all α at once. A guess is 500 to 1,000 lines, as much as all of native/gamma/lean (941 lines), with a real chance that the range has to be cut at a smaller α or a larger y.

Without step 4 there is an honest smaller result: an answer k is always right, reason 5 comes with bounds that are checked to be within 10^-12 or with α outside the range, and a new reason says that the certificate did not close. That is steps 1, 2, 3 and 5, and it needs a change of the rule. How often the new reason comes would then be tested only.

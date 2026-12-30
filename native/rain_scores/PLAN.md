# The score of the rain with a gamma distribution: is it feasible?

**Yes, for the whole range of the rule, shapes from 1 to 10,000 and every rain above 0.** Step 4 of [GAMMA.md](../image_scores/GAMMA.md) is not hard with another way than that of [native/gamma](../gamma/README.md). The deciding theorem is proved in Lean: the bounds of G are never more than 10^-13 apart, and 5 · 10^-13 was asked for. No program is built yet.

## The way

Write α for the shape, r = x / m for the rain as a share of the mean, and

T(r) = 1 + rα/(α+1) · (1 + rα/(α+2) · (1 + ...)).

All terms are positive. By `S_step` of native/gamma, G(r) = (rα)^α e^(-rα) T(r) / (α Γ(α)). Divide this by the same at one far split point w. The gamma function cancels:

**G(r) = e^E · T(r) / T(w) · G(w), with E = α (ln(r / w) + w - r).**

- *Split point.* w = 7/5 + 66/α, with the lower bound of α. Then G(w) is between 1 - e^(-33) and 1, for every shape. For r ≥ w this alone is enough.
- *Small rate.* Nothing special happens. A small r makes T(r) short and near 1, and ln takes any fraction. The steps that grew like 30 / y are gone.
- *Large shape.* The terms of T halve from the place 2wα on, so 60 more leave 2^-60 of the sum. That is 28,000 terms at α = 10,000 with this simple count, and about 260 at α = 5.
- *Shape between two numbers.* rα / (α + j) grows with α, so T at both ends of α gives both bounds of T. They differ by the factor (α₂ / α₁)^n at most.
- *No subtraction*, so the relative errors of the factors only add up. This is what makes the narrowness easy.
- *No exponential.* N(e) ≤ q + (1 - q) G is asked as ln((N(e) - q) / (1 - q)) ≤ ln G. Only `ln_of` of [native/spei](../spei/README.md) is needed, with its proved error, and more doublings: T(w) has up to 952 binary digits at α = 10,000.
- *N(e)* is 1/2 + e S / (2 √(π/2) A), with the two sums S and A of native/spei. 91 terms are enough up to e = 5.

**Other ways.** The recursion for u of native/gamma needs about 30 / y steps, and nobody has a bound for all shapes. Both tails normalised by each other need that same recursion. A value of Γ needs an error bound for real shapes: Mathlib has Stirling's formula for n! only, and nothing on the incomplete gamma function. It has `integral_rpow_mul_exp_neg_mul_Ioi`, which gives the crude tail at once.

## Tested with numbers

Whole numbers over 10^60, rounded down at each step, with ln from 80 digits and its proved error added on:

| | Result |
|---|---|
| 14 shapes from 0.02 to 20,000 with 15 rains each, from 10^-24 to 200 times the mean, against closed forms with 1,000 digits or scipy | widest 5.0 · 10^-15, none outside |
| 400 made-up shapes from 1 to 10,000 | widest 5.0 · 10^-15; scipy is at most 4 · 10^-15 outside |
| N(e) by 91 terms, at five e up to 5 | off by 7 · 10^-47 at most |
| Examples 4 and 5 of [rule_7.md](../../experiments/coverage/images/rule_7.md) with `gamma`, 14 answers | all as in the rule |
| 1,314 made-up questions, shapes from 1 to 9,974 | none undecided, none against scipy |

A question took about 10 ms in Python.

## Key lemmas in Lean

They are in two scratch files, `Rain.lean` (316 lines) and `Keys.lean`, which compile with our Mathlib. P a y is `cdf (gammaMeasure a y) 1`, the G of the rule at y = α x / m. `part a y 0 n` is T with n + 1 terms.

```lean
theorem split_far (ha : 0 < a) (h : 7 / 5 * a + 66 ≤ y) : 1 - P a y ≤ exp (-33)
theorem P_quotient (ha : 0 < a) (hy : 0 < y) (hv : 0 < v) :
    P a y = exp (a * log (y / v) + (v - y)) * (T a y 0 / T a v 0) * P a v
theorem narrow (ha : 1 / 2 ≤ a) (h1 : a ≤ s) (h2 : s ≤ b) (hb : b ≤ a * (1 + 1 / 10 ^ 24))
    (hr : 0 < r) (hw : 7 / 5 + 66 / a ≤ w) (hc : c ≤ s * (log (r / w) + (w - r)))
    (hd : s * (log (r / w) + (w - r)) ≤ d) (cd : d ≤ c + 1 / 10 ^ 16) (hn : 2 * (r * b) ≤ n)
    (hm : 2 * (w * b) ≤ m) (n5 : n + 60 ≤ 10 ^ 5) (m5 : m + 60 ≤ 10 ^ 5) :
    let low := exp c * (part a (r * a) 0 (n + 60) / (part b (w * b) 0 (m + 60) * (1 + 1 / 2 ^ 60))) * (1 - exp (-33))
    let high := exp d * (part b (r * b) 0 (n + 60) * (1 + 1 / 2 ^ 60) / part a (w * a) 0 (m + 60))
    low ≤ P s (r * s) ∧ P s (r * s) ≤ min high 1 ∧ min high 1 - low ≤ 1 / 10 ^ 13
```

| | |
|---|---|
| **Proved**, with the three axioms of Lean and Mathlib only | all of the above. `tail_le`: 1 - P a y ≤ 2^a e^(-y/2). `T_le` and `part_shape`: the rest of the series, and its change with the shape. `sums_near`: the rounding of T in whole numbers costs 10^-60 of it, for any number of terms. `exponent_near`: E to 10^-17. `shape_near`: α is known as well as g is, relatively. `logs_near` and `open_near`: when neither comparison decides, N(e) and H are within 3 · 10^-13, and the rule allows 10^-12 |
| **Stated with `sorry`** | `P_is_G`, the change of scale, which `Spi.gamma_scaled` of [native/indices](../indices/README.md) proves in another form; and `normal_near`, N(e) to 10^-15, for which `sums_close`, `half_close` and `N_eq` of native/spei have the parts |
| **On paper only** | g to 10^-32 from at most 200 logarithms. As α ≤ 10,000 means g ≥ 5 · 10^-5, this gives α to 10^-27, and 10^-24 is asked for. The totals are below 10^24, so \|ln(r / w)\| < 200. An α between two numbers around 1 or 10,000 is worked out as any other, and reason 5 for the shape is given only when both are outside |

**Open**, and none of it can cut the range as far as I see: the search for the two ends of α and its proof; the case where N(e) - q is near 0 and its logarithm is far below; \|e\| above 5, where the cuts decide; the step from the comparisons to the nearest whole number.

## What would be built, and an estimate

- *Lean*: G and its narrowness 400 lines, of which about 370 exist. N(e), g, the shape, the index and the joins to the whole numbers 500 to 700, with `Parts`, `Normal`, `Edge` and `ln_of_near` of native/spei and `Spi.lean`. No step is left whose outcome I doubt.
- *Vox*: 1,000 to 1,500 lines, which is the larger part of the work: `gamma` in the question, both statements, the mean over cells, the laws. The totals, windows, refusals and format come from [native/image_scores](../image_scores/README.md), as copies with changes.
- *Tests*, planted mistakes and the second program as for native/spei, whose structure this has. The lines are a guess from these two folders.

## What the entry would count as

With both parts of entry 57 for `gamma`, that is section 2 of rule_7.md for an area and section 5 of [rule_10.md](../../experiments/coverage/images/rule_10.md) for the mean over cells, the local form is covered **in full**, beside the `deviation` of native/image_scores. The rule needs no change and no new reason "the certificate did not close". The narrowness is proved from α = 1/2 on, so the rule could also drop its exception for shapes from 1/2 to 1.

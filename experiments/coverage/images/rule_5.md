# Arithmetic of one image: the rule in words

For 9 calculations of CoRE Stack at revision `800ff992`: entries 33, 43, 61, 78, 79, 80, 174, 175 and 226. Draft of 29 December 2026. Each takes the stored numbers of one pixel of one image and gives a reflectance, an index, or the word that the pixel does not count. What is done with many images is in [rule_1.md](rule_1.md). This file is complete without it.

A line with **CHOICE** is a decision that the team should confirm. Where two answers are plausible it is an argument, with a name in `code letters`. *Code* marks what CoRE Stack does. [faults_5.md](faults_5.md) says what Earth Engine does, with a run for each fact, and what looks wrong. It is not needed to follow the rule.

## 0. What is proved already

| Entry | Finished program and call | What is missing |
|---|---|---|
| 80, NDVI, NDWI and NDMI | [native/images](../../../native/images/README.md), question `6 1 p q`, p and q in one unit | nothing for whole numbers in one unit and no masked pixel. It needs no new rule. The reason for no answer is not given |
| 61, MODIS | the same with `6 0 p q`, or `index_of` in [native/indices](../../../native/indices/README.md), which also asks for 0 to 16,000. The clear flag is `is_clear` there | a command: `is_clear` is proved, but no program takes a quality number from a file. It needs no new rule |
| 33, five of its nine figures | `6 1 p q`, as the code uses the stored numbers | SAVI, MSAVI, albedo and temperature |
| 43, 79, 174, 226 | the last step, if the line before it is left out | the line. Rounding its result first would move the index |
| 78 | only the MODIS flag above | bits of Landsat and Sentinel-2 |
| 175 | the median of the year: `3 4 50 …` of native/images | the tanh |

[native/source/season](../../../native/source/season/README.md), [native/drought_layers](../../../native/drought_layers/README.md), [native/water_use](../../../native/water_use/README.md) and [native/hazards](../../../native/hazards/README.md) take a finished index as input. [native/grids](../../../native/grids/README.md) has a slope as a gradient, decided by squares and without a root. Bounds from Lean exist for the exponential in water_use, for exponential, logarithm and root in [native/zones](../../../native/zones/README.md), and for logarithms in [native/watershed_texts](../../../native/watershed_texts/README.md). None is for a tanh. [calls.py](runs/5/calls.py) runs the calls.

Entries 79 and 226 are one calculation in two files, with the same numbers. All nine can also be asked with the four questions below, and section 7 says how.

## 1. Numbers

- Every input is a whole number or `M`. Sums, products, quotients and powers are exact fractions. An answer is rounded once, when it is given out. Nothing is rounded between a stored number and an index. The images of Landsat in 79 and 226 are not whole numbers but decimals of 32 bits. Two lines of section 3 that divide by a power of 2 give such a decimal exactly ([native/image_values](../../../native/image_values/README.md) says how). A caller can also round to millionths (`unit6`). This rounding moves an NDVI by up to about 0.000001 divided by the sum of both reflectances: 0.00001 where the sum is 0.1.
- **Nearest**(v) is the largest whole number that is at most v + 1/2. A half goes up: 2.5 gives 3 and -2.5 gives -2.
- **Missing** is written `M`. It is a sign and no number: any whole number can be an input or an answer.
- **Scale.** An answer is nearest(v · `a` / `b`), with `a` and `b` from 1 to 10^9. With `a` = 10^6 and `b` = 1 an index is in millionths.
- **Reason.** Beside each answer stands a whole number from 0 to 8, by the table. 0 says that the answer is worked out from the values. Every other reason comes with the answer `M`, but for reason 6, whose answer is said by `zero`.

| Reason | |
|---|---|
| 1 | a quality number is missing |
| 2 | a quality number is not allowed |
| 3 | a band is missing |
| 4 | a band is outside its limits |
| 5 | a band is below 0, and `below` is `none` |
| 6 | the number under the fraction is 0 |
| 7 | the number under the root is below 0 |
| 8 | the bounds of the tanh do not decide |

When several hold, the reason with the smallest number is given.

**Refusals.** A question that is refused gets one name and nothing else, the first that holds in this order: *Size*, *Test*, *Value*, *Line*, *Limits*, *Weight*, *Scale*. Each section says which it can have, and what they mean. A range holds for all of the input, also for a part that has no effect on the answer.

## 2. Is the pixel clear?

A quality number holds several marks in its binary digits. **Bit** k is the digit that counts 2^k, so bit 0 is the last one. For whole numbers v and w from 0 to 65,535, **v and w** in the sense of bits is the number that has a bit exactly where both v and w have it.

**Input.** A list of 0 to 4 tests. Each has a quality number `v`, from 0 to 65,535 or `M`; a `mask`, from 0 to 65,535; and a list `allowed` of 1 to 16 numbers from 0 to 65,535. The same number can stand twice in `allowed`, and that changes no answer. Each is counted as it is given, so 17 are refused also when two are the same.

**Rule.**

1. The *part* of a test is `v` and `mask` in the sense of bits. It is `M` when `v` is.
2. If a part is `M`, the reason is 1. Else, if a part is not one of the numbers in `allowed` of its test, it is 2. Else it is 0. Without a test it is 0.

**Answer.** The reason, and the part of each test, in the order of the tests. The pixel is *clear* when the reason is 0.

**Refused:** *Size*: the number of tests, or of the numbers in `allowed`. *Test*: a `v`, a `mask` or an allowed number outside its range.

With `allowed` = 0 alone, all bits of `mask` have to be 0. This is the case for each entry but 61.

> **CHOICE, which bits.** Bits of `QA_PIXEL` of Landsat, Collection 2: 0 fill, 1 near a cloud, 2 cirrus, 3 cloud, 4 cloud shadow, 5 snow, 6 clear, 7 water. *Code*: four sets for the same band. Bit 4 alone in 79 and 226, which keeps the clouds ([#63](https://github.com/fplaunchpad/core-stack-backend/issues/63)). Bits 3 and 4 in 174. Bits 0 to 4 for the NDMI of 80. Bits 0 to 5 in 43. None in 33 ([#51](https://github.com/fplaunchpad/core-stack-backend/issues/51)). We recommend bits 0 to 5 for all, `mask` = 63.
>
> **CHOICE, saturated bands.** Bit k - 1 of `QA_RADSAT` says that band k was too bright to measure, and bit 11 that a mountain hides the ground. *Code*: bits 3, 4 and 11 in 43, which are red, near infrared and the mountain; all bits for the NDMI of 80; no look at it in the others. We recommend the bands in use and bit 11.
>
> **CHOICE, Sentinel-2.** *Code*: bits 10 and 11 of `QA60`, cloud and cirrus. These are 0 in nearly all images from February 2022 to January 2024 ([#915](https://github.com/fplaunchpad/core-stack-backend/issues/915)). No rule on `QA60` can repair that.

## 3. The value of a band

**Input.** A stored number `x`, from -10^9 to 10^9 or `M`. A list of 0 to 3 lines. Each is `forth` or `back`, with whole numbers `m` from 1 to 10^9, `c` from -10^12 to 10^12 and `d` from 1 to 10^9. `limits`: `none`, or whole numbers `lo` and `hi` from -10^12 to 10^12 with `lo` ≤ `hi`, and `under` from 1 to 10^9.

**Rule.**

1. If `x` is `M`, the value is `M` with reason 3.
2. Begin with y = x, and take the lines in their order. `forth` puts (m · y + c) / d in the place of y. `back` puts (d · y - c) / m there. So `back` undoes `forth` with the same three numbers.
3. With `limits`, if y < lo / under or y > hi / under, the value is `M` with reason 4. A value equal to a limit stays.
4. Else the value is y with reason 0. It is not cut to the limits, and it can be below 0.

**Answer.** When asked alone: the value with its scale, and the reason. In sections 4 and 5 the value is used as the exact fraction.

**Refused:** *Size*: the number of lines. *Value*: `x`. *Line*: `m`, `c` or `d`. *Limits*: `lo`, `hi` or `under` outside its range, or `lo` > `hi`. *Scale*: `a` or `b`, only when asked alone.

**The lines of the code.** A slope s and an offset t that are given as decimals become m = s · d and c = t · d.

| Name | m, c, d | As decimals | Where |
|---|---|---|---|
| `unit4` | 1, 0, 10,000 | 0.0001 y | 78: `lulc/misc.py:17`. Sentinel-2 as stored |
| `unit6` | 1, 0, 1,000,000 | | a reflectance that is given as a decimal, taken in whole millionths |
| `reflect` | 275, -2,000,000, 10,000,000 | 0.0000275 y - 0.2 | 43: `et_downscale/gpp.py:52-53`. 174: the four hazard files, for example `rainfall_resistance_resilience.py:162-163`. Landsat Collection 2, surface reflectance |
| `heat` | 341,802, 14,900,000,000, 100,000,000 | 0.00341802 y + 149 | 33: `et_downscale/aet.py:158`. Surface temperature in kelvin |
| `oli` | by the next table | | 79: `cropping_frequency.py:26-27`. 226: `harmonized_ndvi.py:19-20`. 174: `rainfall_resistance_resilience.py:147-152` |
| `msi` | by the next table | | 79: `cropping_frequency.py:22-23`. 226: `harmonized_ndvi.py:16-17` |

`reflect` and `heat` are the numbers that the catalogue of the images gives. For `oli` and `msi` d is 100,000.

| Band | Landsat 7, 5 | Landsat 8, 9 | Sentinel-2 | `oli` m | `oli` c | `msi` m | `msi` c |
|---|---|---|---|---|---|---|---|
| blue | 1 | 2 | B2 | 103,501 | -550 | 110,601 | -1,390 |
| green | 2 | 3 | B3 | 100,921 | -80 | 99,091 | 411 |
| red | 3 | 4 | B4 | 101,991 | -210 | 105,681 | -240 |
| near infrared | 4 | 5 | B8 | 114,061 | -1,630 | 100,450 | -760 |
| shortwave infrared 1 | 5 | 6 | B11 | 104,351 | -450 | 103,611 | 411 |
| shortwave infrared 2 | 7 | 7 | B12 | 105,271 | 261 | 104,011 | 861 |

The code names tables 6 and 5 of Chastain et al. (2019), *Empirical cross sensor comparison of Sentinel-2A and 2B MSI, Landsat-8 OLI, and Landsat-7 ETM+ top of atmosphere spectral characteristics*, Remote Sensing of Environment 221, 274-285. By the comments in the code (`cropping_frequency.py:21-25`) the line gives the newer sensor from Landsat 7: value of Landsat 8 = m/d · value of Landsat 7 + c/d. The title says that the values are at the top of the atmosphere. We could not open the tables of the paper, so the numbers are those of the code. A third table of the code, for Sentinel-2 from Landsat 8, is used by nothing.

> **CHOICE, the direction.** To bring Landsat 8 or Sentinel-2 to Landsat 7 the line has to be taken `back`. *Code*: `back` in 79 and 226, `forth` in 174 ([#190](https://github.com/fplaunchpad/core-stack-backend/issues/190)). We recommend `back`.
>
> **CHOICE, the unit.** The offsets are for reflectance from 0 to 1. *Code*: 79 and 226 give Sentinel-2 as stored, from 0 to 10,000, to the line `msi`, so the offsets have almost no effect ([#182](https://github.com/fplaunchpad/core-stack-backend/issues/182)). We recommend `unit4` first.
>
> **CHOICE, top of the atmosphere or surface.** *Code*: 79 and 226 use images at the top of the atmosphere, as the paper. 174 uses the numbers for surface reflectance (question 4 of [#918](https://github.com/fplaunchpad/core-stack-backend/issues/918)). Section 9 measures what is left then.
>
> **CHOICE, `limits`.** *Code*: 0 to 1 in 43, none elsewhere. We recommend 0 to 1 for each reflectance after `reflect`, before any line between sensors.

## 4. An index of two bands

**Input.** Tests as in section 2. Two bands p and q, each as in section 3 with its own `x`, lines and `limits`. `kind`: `difference`, `soil`, `modified` or `kernel`. `below`: `none` or `use`. `zero`: `none` or `zero`. The scale.

**Rule.**

1. If the reason of section 2 is not 0, the answer is `M` with that reason.
2. If p or q is `M` with reason 3, the answer is `M` with reason 3. Else, if one is `M` with reason 4, it is `M` with reason 4. From here p and q are fractions.
3. With `below` = `none`: if p < 0 or q < 0, the answer is `M` with reason 5.
4. By `kind`:

   `difference`. If p + q = 0: reason 6. Else v = (p - q) / (p + q).

   `soil`. If p + q + 1/2 = 0: reason 6. Else v = (3/2) · (p - q) / (p + q + 1/2).

   `modified`. S = (2p + 1)² - 8(p - q). If S < 0, the answer is `M` with reason 7. Else v = (2p + 1 - √S) / 2, with the root that is not below 0. `zero` has no effect here.

   `kernel`. If p + q = 0: reason 6. Else D = (p - q) / (p + q) and v = tanh(D²).

   With reason 6 the answer is `M` for `zero` = `none`, and 0 for `zero` = `zero`. The reason 6 is given in both cases.
5. Else the answer is nearest(v · a / b) with reason 0.

**Refused:** those of sections 2 and 3 in the order of section 1, and *Scale*.

**How `modified` is decided without a root.** The answer is the largest whole number k with √S ≤ T, where T = 2p + 1 - (2k - 1) · b / a. For a given k this holds exactly when T ≥ 0 and S ≤ T². Both sides are fractions. Where the rounding turns, S = T², and k is right: a half goes up. No bound is needed. S is also (2p - 1)² + 8q, so with `below` = `none` reason 7 cannot occur.

**How `kernel` is decided.** Let q2 = D² and y = (2k - 1) · b / (2a). The answer is the largest whole number k with tanh(q2) ≥ y. For y ≤ 0 this holds, for y ≥ 1 it does not, and between them it holds exactly when e^(2 · q2) ≥ (1 + y) / (1 - y).

- When D = 0, tanh is 0 and the answer is 0 with reason 0.
- When D ≠ 0 the two sides are never equal, as the exponential of a fraction other than 0 is not a fraction (Lindemann). So the rounding never meets a tie, and bounds that are close enough always decide.
- A program that works with bounds of a fixed width can meet a case that these do not decide. It gives `M` with reason 8 then. **It may do so only when some k + 1/2, k a whole number, lies within 10^-30 of tanh(q2) · a / b.** In every other case it has to give k. Among 200,000 pairs of bands with the scale of millionths the closest that such a number came was 3 · 10^-6 ([calls.py](runs/5/calls.py)).

The answer lies from -a/b to a/b, rounded, for `difference` with `below` = `none`, and from 0 to a/b for `kernel`. In other cases it can be any whole number.

> **CHOICE, `below`.** *Code*: `none` for every index that is made with `normalizedDifference`, as Earth Engine masks a pixel with a value below 0; `use` for SAVI, MSAVI and albedo in 33; `use` in the local code of 61, where an index above 1 can come out ([#212](https://github.com/fplaunchpad/core-stack-backend/issues/212)). We recommend `none`.
>
> **CHOICE, `zero`.** *Code*: `zero` on Earth Engine, where a division by 0 gives 0, but for 43, which drops the pixel: `none`. Also `none` in the local code of 61. We recommend `none`.
>
> **CHOICE, `kernel` is the same for D and -D.** Water with -0.5 gets the answer of plants with 0.5. *Code* and publication: the same. Who needs the sign asks for `difference` too.
>
> **CHOICE, the near infrared of Sentinel-2 in HLS.** *Code*: B8 in 80, beside band 5 of Landsat. The makers of the images fit B8A to band 5, and leave B8 as it is ([fault 1](faults_5.md)). We recommend neither: in two measurements, at 6 and at 12 places, B8A was nearer to Landsat in the first and B8 in the second.

## 5. A weighted sum of bands

**Input.** Tests as in section 2. A list of 1 to 8 bands as in section 3. For each a weight w, from -10^9 to 10^9. A number `plus`, from -10^12 to 10^12, and `over`, from 1 to 10^9. `below` as in section 4. The scale.

**Rule.** Steps 1 to 3 of section 4, with all bands in the place of p and q: reason 3 before 4 before 5, whatever the order of the bands. Then v = (the sum of w · value over the bands + `plus`) / `over`, and the answer is nearest(v · a / b) with reason 0. A band with weight 0 still has to be there.

**Refused:** those of sections 2 and 3, where *Size* is also the number of bands; *Weight*: a w, `plus` or `over`; and *Scale*. The order is that of section 1.

> **CHOICE, the bands of the albedo.** *Code*: bands 1 to 5 of Landsat 8 with the weights 356, 130, 373, 85, 72, `plus` -18, `over` 1,016. The weights are those of [Liang (2001)](https://terpconnect.umd.edu/~sliang/papers/RSE.N2B.2.pdf) for bands 1, 3, 4, 5 and 7 of Landsat 7, which are bands 2, 4, 5, 6 and 7 of Landsat 8 ([#794](https://github.com/fplaunchpad/core-stack-backend/issues/794)). His constant is -0.0018, and the code has -0.018. The division by 1.016, the sum of the weights, is not his. After `reflect` the constant of the code gives an albedo that is 0.016 too low. We recommend his bands and his constant after `reflect`: weights 3,560, 1,300, 3,730, 850, 720, `plus` -18, `over` 10,000.

## 6. Before or after

- *Mask and line.* Whether a pixel is masked before or after the lines changes no answer, only which of two reasons a program sees first. The order of the reasons is that of section 1.
- *Line and index.* The index is made after all lines. An offset does not leave an index as it was, a common factor does for `difference` and `kernel`. So NDVI from stored numbers of Sentinel-2 is that of the reflectance, and NDVI from stored numbers of Landsat is not.
- *Limits.* They are looked at after all lines of the band. To limit the reflectance in front of a line between sensors, ask section 3 for it first, with the lines up to there, and leave the pixel out when the reason is 4.
- *Mean and index.* The NDMI of 80 is made from the means of the bands over all clear images, not as a mean of indices. With k images that count, `x` is the sum of their whole numbers in millionths, and the first line is 1, 0, k · 1,000,000. This goes to k = 1,000 and a sum of 10^9.

## 7. The 9 calculations

`mask n` is a test with this mask and `allowed` 0. *Stored* is no line.

| No. | Calculation | Tests | Bands and lines of the code | Question | `below`, `zero` |
|---|---|---|---|---|---|
| 33 | five indices of Landsat 8 | none | stored. NDVI 5, 4; NDWI 3, 5; NDMI 5, 6; NDBI 6, 5; NDIIB7 5, 7 | 4 `difference` | `none`, `zero` |
| | SAVI, MSAVI | none | stored, 5 and 4 | 4 `soil`, `modified` | `use`, `zero` |
| | albedo | none | stored, 1 to 5 | 5 | `use` |
| | temperature | none | thermal band 10, `heat` forth | 3 | |
| 43 | NDVI for GPP | `mask 63` of `QA_PIXEL`, `mask 2072` of `QA_RADSAT` | 5 and 4, `reflect` forth, `limits` 0, 1, 1 | 4 `difference` | `none`, `none` |
| 61 | NDVI of MODIS | none | bands 2, 1, stored; the local code takes -28,672 as missing, so the caller gives `M` for it | 4 `difference` | local `use`, `none`; Earth Engine `none`, `zero` |
| | NDWI | none | local bands 2, 6; Earth Engine 4, 2 | 4 `difference` | the same |
| | clear flag, local only | `mask 1031`, `allowed` 0 and 3 | | 2 | |
| 78 | Landsat 7 and 8 | `mask 16` | | 2 | |
| | Sentinel-2 | `mask 3072` | B4, B8 and others: stored in `cropping_frequency.py`, `unit4` in `misc.py` | 2, 3 | |
| | Landsat 8 for NDMI | `mask 31` of `QA_PIXEL`, `mask 65535` of `QA_RADSAT` | | 2 | |
| 79, 226 | Landsat 8 as Landsat 7 | `mask 16` | six bands, `unit6` forth, `oli` back | 3; the NDVI after it 4 `difference` | `none`, `zero` |
| | Sentinel-2 as Landsat 7 | `mask 3072` | six bands, stored, `msi` back | the same | the same |
| | Landsat 7 | `mask 16` | `unit6` forth | the same | the same |
| 80 | NDVI, NDWI, NDMI | those of 78, none for HLS | NDVI 8, 4 and 5, 4; NDWI 3, 8 and 3, 5; NDMI 5, 6 of the mean | 4 `difference` | `none`, `zero` |
| 174 | Landsat 8 and 9 as Landsat 7 | `mask 24` | six bands, `reflect` forth, `oli` forth | 3 | |
| | Landsat 5 and 7 | `mask 24` | six bands, `reflect` forth | 3 | |
| 175 | kNDVI | those of 174 | near infrared and red of 174 | 4 `kernel` | `none`, `zero` |

65,535 is no quality number of MODIS. Its part under 1,031 is 1,031, which is not allowed, so it is not clear.

*The year of 175.* The code takes the median over all images of a year from 1 July. That is question 3 of rule 1, a percentile 50 with all three arguments `none`, on the answers in millionths. By the rounding it moves by at most half a millionth.

*Fill values.* In the reflectance and temperature of Landsat, collection 2, level 2, a stored 0 is no data (USGS). As a number it would give the reflectance -0.2 and 149 K. Earth Engine masks such pixels as a rule; where a stored 0 comes from another source, the caller gives `M` for it.

*Where the formulas come from.* The code names a source for the lines only. As we know them: NDWI of 80 from green and near infrared is McFeeters (1996), for open water. NDWI and NDMI from near and shortwave infrared at 1.6 µm are for the water in leaves, as the NDWI of Gao (1996) is. That one takes 1.24 µm, so these are not his index but one of the same form. SAVI is Huete (1988). MSAVI is Qi et al. (1994). kNDVI is Camps-Valls et al. (2021), in the form in which its width is the mean of both bands.

## 8. Examples

Each was worked out by hand from the words and then by a program, [examples.py](runs/5/examples.py). The scale is `a` = 10^6, `b` = 1 where nothing is said. An answer stands with its reason behind it. L is a band with the line `reflect` forth.

**Bits.**

1. 24 has bits 3 and 4. `mask 16`: 8 is clear, part 0; 16 and 24 are not, part 16, reason 2. `mask 24`: 8, 16 and 24 are not clear, 7 and 32 are.
2. `mask 63`: 64 and 128 are clear, 32 is not. `mask 0`: each number is clear, `M` is not, reason 1.
3. `mask 1031`, `allowed` 0, 3: 0, 3 and 8 are clear. 1, 2, 4, 1,024, 1,027 and 65,535 are not. With `allowed` 3, 0, 3 the same.
4. Two tests: `M` with `mask 24` and 8 with `mask 24`: reason 1, parts `M`, 8. In the other order: reason 1, parts 8, `M`. No test: 0.

**Bands.**

5. L of 9,000: 0.0475, so 47,500. 20,000: 350,000. 0: -200,000.
6. L with `limits` 0, 1, 1. 7,272: -0.00002, `M` 4. 7,273: 0.0000075, so 8 (7.5 goes up). 43,636: 0.99999, so 999,990. 43,637: 1.0000175, `M` 4.
7. *On a limit.* Stored 0, `limits` 0, 1, 1: 0. Stored 1: 1,000,000. 2 and -1: `M` 4.
8. *Forth and back.* 1 with `oli` red forth: 1.01991 - 0.0021 = 1,017,810. This and then `oli` red back: 1,000,000.
9. L of 20,000 as near infrared. `oli` forth: 0.3829135, so 382,914 (a half goes up). Back: 0.3663 / 1.14061, so 321,144.
10. `heat` of 44,000: 299.39288 K. With `a` = 1,000: 299,393.
11. `M`: `M` 3, also with limits.

**Difference.**

12. 3, 1: 500,000. 1, 3: -500,000. 0, 5: -1,000,000. 2, 1: 333,333.
13. 0, 0: with `zero` 0 6, with `none` `M` 6. 3, -1: `M` 5; with `use` 2,000,000 0. 1, -1 with `use`: reason 6. `M`, -1: `M` 3.
14. 20,000, 9,000. Stored: 379,310. L: 0.3025 / 0.3975, so 761,006. This is one pixel of plants, and only the second is its NDVI.
15. L with `oli`, near infrared 20,000 and red 9,000. Forth: 784,066. Back: 736,966.
16. Sentinel-2, 400 and 500 stored, `msi` back: -85,969. With `unit4` first: -22,651. 3,000 and 500: 726,493 and 721,290.
17. *Beside the half.* With `a` = 1: 3, 1 gives 1 (0.5), 1, 3 gives 0 (-0.5), 299, 101 gives 0 (0.495), 2,999,999, 1,000,001 gives 0 (0.4999995).

**Soil and modified.**

18. `soil`. L 20,000, 9,000: 0.45375 / 0.8975, so 505,571. Stored: 568,956, which is 1.5 times the NDVI of example 14. Halves of 1, -2 and `use`: 1/2 - 1 + 1/2 = 0, reason 6.
19. `modified`. 1, 0: S = 1, so 1,000,000. 2, 1: S = 17, so 438,447. 0, 3: S = 25, so -2,000,000. L 20,000, 9,000: 507,217. Stored: 549,994.
20. *Root.* 1/2, 0: S = 0, so 1,000,000. 1/2, -1 with `use`: S = -8, `M` 7. With `none`: `M` 5.
21. *Where it turns*, `a` = 1. 0.75, 0.25: S = 2.25, v = 1/2, so 1. 0.75, 0.26: 0. 0.25, 0.75: S = 6.25, v = -1/2, so 0. 0.25, 0.76: -1.

**Kernel.**

22. 3, 1: tanh(1/4) = 0.24491866..., so 244,919. 1, 3: the same. 1, 0: tanh(1) = 0.76159415..., so 761,594. 5, 5: 0 with reason 0. 0, 0 with `zero`: 0 with reason 6.
23. L 20,000, 9,000: 522,033. `oli` forth: 547,469. Back: 495,346.
24. `a` = 1, `b` = 2. 1, 0: 0.38, so 0. 3, -1 with `use`: tanh(4) / 2 = 0.49966, so 0. 11, -9 with `use`: D² = 100, and tanh(100) / 2 is below 1/2 by e^-200. `M` with reason 8, or 0.

**Sums.**

25. Albedo of stored 9,000, 9,500, 10,000, 9,000, 20,000 with L: 0.0640852 / 1.016, so 63,076. Without L, `a` = 1: 10,211.
26. One band 5 with weight -2, `plus` 1, `over` 2, `a` = 1: -4.5, so -4. Weight 0 and the band `M`: `M` 3.
27. Bands `M` and -1, with `limits` 0, 1, 1 for the second: reason 3. Bands -1 without limits and 2 with `limits` 0, 1, 1: reason 4.

**Refusals.**

28. Five tests: *Size*. No number in `allowed`: *Size*. 17 numbers in it: *Size*. 16 times 0: accepted. `v` 65,536, or `mask` -1: *Test*.
29. Four lines: *Size*. Three: accepted. m = 0: *Line*. `lo` 1, `hi` 0: *Limits*. `lo` = `hi`: accepted. x = 10^9 + 1: *Value*. No band in a sum, or nine: *Size*. `over` 0: *Weight*. `a` 0: *Scale*. A large value: 10^9 with three lines `back` of 1, 0, 10^9 is 10^36, and with `a` = 10^9 the answer is 10^45. It is not the largest: with -1 in the place of 0 the value is 10^36 + 10^18 + 10^9 + 1, and a sum adds up to eight weighted bands. No fixed width of a number is enough without a proof of the bound.
30. *Two at once.* `v` 65,536 and five lines: *Size*. x = 10^9 + 1 and m = 0: *Value*. A pixel that is not clear with m = 0: *Line*.

## 9. What a reader of the figures has to look at

[real.py](runs/5/real.py) and [direction.py](runs/5/direction.py) print these numbers. They count images at single pixels of six places in India from July 2022 to June 2023, and places. They are no estimate for India.

**What an index can say.** That one pixel has more or fewer green leaves, or more or less water, than the same pixel at another time, seen by the same sensor and worked out in the same way. It does not say which crop grows there, how much was harvested, or why the leaves went.

1. *Clouds.* Images of Landsat 8 that a test keeps, and the median NDVI of the year:

   | Test | dry west | Chintamani | Western Ghats | Bundelkhand | Bastar | Punjab |
   |---|---|---|---|---|---|---|
   | none | 21, 0.188 | 42, 0.502 | 18, 0.764 | 37, 0.238 | 21, 0.734 | 44, 0.337 |
   | bit 4 | 21, 0.188 | 39, 0.519 | 17, 0.809 | 37, 0.238 | 19, 0.726 | 39, 0.298 |
   | bits 3 and 4 | 18, 0.188 | 27, 0.545 | 9, 0.852 | 33, 0.260 | 13, 0.751 | 28, 0.546 |
   | bits 0 to 5, red and near infrared | 18, 0.188 | 25, 0.545 | 9, 0.852 | 33, 0.260 | 13, 0.751 | 28, 0.546 |

   Bit 3 decides. In Punjab the median is 0.30 without it and 0.55 with it. The other bits changed almost nothing here. Snow and thin cirrus were hardly there.
2. *Two sensors, two values.* On the same ground HLS gave a median NDVI from B8 that was 0.020 below that of Landsat within 1.5 days, in 94 pairs of images, and one from B8A that was 0.006 above. At 12 other places, in 176 pairs, the medians were 0.009 below and 0.029 above, and at single places they went from 0.052 below to 0.086 above. A series that mixes both sensors goes up and down with the sensor, whichever band is taken.
3. *A step in 2013.* At 54 places with trees, from July 2014 to June 2015, the kNDVI of Landsat 8 was above that of Landsat 7 by a median of 0.047 without a line, 0.071 with the line `forth` as in 174, and 0.023 with it `back`. So the line of 174 makes the step larger. The right direction halves it and does not remove it, perhaps as its numbers are not for the surface. A change of a forest that is smaller than this step can be the change of the satellite.
4. *An index of stored numbers.* The median NDVI of 126 clear images of Landsat 8 was 0.527 from the reflectance and 0.224 from the stored numbers, as in 33. This is no matter of scale: 460 of 7,875 pairs of images change their order. A model that was trained on such numbers can use them. A person who reads them as NDVI cannot. SAVI and MSAVI have constants of 1 and 1/2 that vanish beside a stored number of 20,000: SAVI is then 1.5 times the NDVI of the stored numbers.
5. *kNDVI has no sign.* Open water and bare wet ground can have the value of thin plants.
6. *kNDVI is not NDVI.* An NDVI of 0.3 gives 0.09, 0.6 gives 0.35 and 0.8 gives 0.56. A loss of 0.05 in kNDVI is a larger loss of NDVI in thin forest than in dense forest.
7. *Clear says only what the mark says.* The marks are set by a program of the maker of the images, and miss clouds. A pixel without a mark is not known to be clear.

# Land cover of the years: from partial maps to a corrected history

The rule in words, for revision `d5cdc25d` of CoRE Stack. Draft of 28 December 2026. A decision that the team has to confirm is marked **CHOICE**. Where two answers are plausible, it is an argument.

The rule is for one pixel. No pixel looks at its neighbours, so a map is the rule applied to each pixel. There are three parts, and each is a result of its own:

- **C, version 4** (section 3). It makes the maps that are in use. If only one part is made, take this one.
- **A, merge** (section 4). It makes one class from partial maps. Version 2.
- **B, version 3** (section 5). It corrects the maps of version 2.

`v4/` is `computing/lulc/v4/temporal_correction/`, `basin` is `computing/lulc/river_basin_lulc/lulc_v3_river_basin_using_v2.py`.

## 1. Classes

| Class | | Kind |
|---|---|---|
| 0 | no data | 0 |
| 1 | built-up | 1 |
| 2, 3, 4 | water in kharif; in kharif and rabi; all year | 2 |
| 6 | trees | 6 |
| 7 | barren | 7 |
| 8, 9, 10, 11 | single kharif, single non-kharif, double, triple or perennial crops | 8 |
| 12 | shrubs | 12 |
| 13 | plantation, only in version 4 | 13 |

5 is not a class of a finished map. In part A it means "crops, number not known yet".

## 2. Inputs

A year is a crop year, 1 July to 30 June, named by its first year. All values are whole numbers.

| Input | For | Range |
|---|---|---|
| `y`: raw class of each year, in order, no year left out | C, B | the classes above, 0 for no data. In B not 13. C: 6 to 40 years. B: 3 to 40 |
| `crop`: crop class of each year | C, B | 8 to 11, or 0 for none |
| `built`, `water`, `bare`, `plant`: partial classes | A | {0, 1}, {0, 2, 3, 4}, {0, 7}, {0, 5, 6}, or -1 for no data |
| `crop`, `usual`: crop class, and the most frequent class of the year in Dynamic World | A | 8 to 11 or -1; 0 to 8 or -1 |

**Arguments.** The first value is what the code does.

| | Range | Meaning |
|---|---|---|
| `may` | a yes or no for each ordered pair of different kinds above 0 | C: which kinds may be corrected to which. The table in section 3 |
| `later` | 0, 1 | C: a tie between two kinds goes to the 0 earlier, 1 later one |
| `same` | 0, 1 | C: 1 also corrects a pair of odd years with the same kind |
| `again` | 0, 1 | C: 1 repeats the rule for six years until nothing changes |
| `third` | 0, 1 | B: 1 corrects the third year also in passes 1 and 3 |
| `wet` | 0, 1, 2 | B: one green year in water becomes 0 barren, 1 stays, 2 becomes water |
| `town` | 0, 1 | B: one crop year in a town makes 0 three crop years, 1 none |

**Refused.** The whole input, with no result, if a value or a number of years is out of range or the lists differ in length. Missing data is never a reason to refuse.

> **CHOICE, other numbers.** 5, 14 or 255 is refused. The code of version 4 lets such a number through unchanged, rounds fractions (3.26 becomes 3, 8.5 becomes 8), and turns 264 into 8, as only the last eight bits are kept (`v4/runner.py:158`). Fractions did occur in maps of version 3 on basin borders (`utilities/scripts/convert_lulc_to_uint8.md`), so refusing is safer.

## 3. Part C: version 4

**Result.** For each year a class and a status, 1 *final* or 0 *provisional*.

`may(A, B)`: B may be corrected to A.

| A | B |
|---|---|
| 1 built-up | 7, 8, 12, 13 |
| 2 water | 6 |
| 6 trees | 1, 2, 7, 8, 12, 13 |
| 7 barren | 1, 6, 8, 12, 13 |
| 8 crops | 1, 6, 7, 12, 13 |
| 12 shrubs | 6, 7, 8, 13 |
| 13 plantation | 1, 6, 7, 8, 12 |

0 is never corrected, and nothing becomes 0. The table is not symmetric: one water year between trees becomes trees, and one tree year between built-up years stays.

**Step 1. Kinds.** Take the kind of each year. Steps 2 and 3 look only at kinds.

**Step 2. The first six years, k1 to k6.** A year t from 2 to 5 is *single* if the years before and after it have the same kind A, year t has another kind B, and `may(A, B)`. Find all single years first. Neighbouring single years form a *run*.

1. *No single year.* Look for a *pair*: years t and t + 1, with 2 ≤ t ≤ 4, where
   - the years t - 1 and t + 2 have the same kind A,
   - neither of the two has kind A, both may be corrected to A, and they have different kinds (with `same` = 1 also equal ones),
   - year t - 2 or year t + 3 is one of the six and has kind A.

   There is at most one, and with `same` = 1 at most two, of which only the earlier is corrected. Both of its years become A. Without a pair nothing changes.
2. *A run of three or four.* The years from the one before the run to the one after it alternate, A B A B A. All of them become A, the kind of the year before the run.
3. *All runs have length one.* Each single year takes the kind of the year before it.
4. *One run of two, and nothing else.* The run and the years around it are A B A B. Count A and B in all six years. The kind that is more frequent wins. At a tie it is A, the earlier one, or B with `later` = 1. In all six years, each year with the losing kind takes the winning one.
5. *A run of two and one single year apart.* The single year takes the kind of the year before it. Then find the single years anew. If they are one run of two and nothing else, do point 4 with the kinds as they are then.

With `again` = 1, repeat step 2 on its result until it changes nothing. It ends: each round that changes something lowers the number of places where a year has another kind than the year before.

> **CHOICE, `again`.** One round can leave a single year or a pair behind: 1,152 of the 262,144 histories change in a second round. 212 of them keep a single year ([#919](https://github.com/fplaunchpad/core-stack-backend/issues/919), where the count of 212 comes from). In the published maps of Chintamani 23,421 of 14,565,716 pixels have one, and 42,318 would change in a second run. We propose 1.
>
> **CHOICE, `same`.** Trees, trees, barren, shrubs, trees, trees becomes trees in all years. With barren in both years it stays. So two years that agree count as a change, and two that do not as errors. That is plausible. The other choice hides every clearing of two years.
>
> **CHOICE, `later`.** Trees, trees, barren, trees, barren, barren is a tie and becomes trees in all six years, although the pixel is probably cleared. With 1 it becomes barren in all six. Neither gives the likely history. 3,108 histories depend on it.

**Step 3. Every later year.** Let n be the number of years. For t = 6 to n - 1, in this order: let A be the *corrected* kind of year t - 1. If the *raw* kind of year t + 1 is A, the raw kind of year t is not, and it may be corrected to A, year t becomes A. Otherwise it keeps its raw kind.

If n > 6, year n keeps its raw kind. For n = 6 it has the kind from step 2.

> **CHOICE, two methods.** The first five years are corrected with a view of six years, and each later one with a view of three. A pair is removed in 2018 to 2021 and stays in later years. With step 3 from year 2 on, 5,218 of 117,649 histories without gaps would differ in years 1 to 5. A trend across 2021 and 2022 compares two methods.

**Step 4. Back to classes.** For year t with raw class c, corrected kind K:

- K = 8: c if it is a crop class, else `crop` of the year if that is not 0, else 8.
- K = 2: c if it is a water class, else the class of year t - 1 if that is a water class, else 2. The class of year t - 1 is the *raw* one for the years of step 2, and the corrected one for step 3. In year 1 it is 2.
- any other K: the class is K.

> **CHOICE, 8 and 2.** They are guesses for "a crop, number unknown" and "water, season unknown". The result does not say that they are guesses.

**Step 5. Status.** Years 1 to n - 1 are final, and year n is provisional.

## 4. Part A: merge

The class is found in this order.

1. If `built` is -1, the class is 0.
2. Take the first of `built`, `water`, `bare`, `plant` that is above 0. If there is none, the class is 0.
3. If it is 5 and `crop` is not -1, take `crop`.
4. If it is 8 then and `usual` is 5, the class is 12.
5. If it is still 5, the class is 0.

> **CHOICE, no data in `built`.** The code then has no data for the pixel, whatever the other maps know. A gap in one of the others counts as 0.
>
> **CHOICE, shrubs.** Dynamic World turns only a single kharif crop into shrubs. Double crops stay.

**Years before 2017** (entry 95). `built`, `water`, `bare`, `plant` and `usual` are those of 2017. `crop` is the one of the year itself. So built-up land, water and trees of 2010 are those of 2017, and only the number of crops is from 2010.

*Old variant, in code that nothing calls:* take the corrected classes of 2017, 2018 and 2019. The class is the most frequent of the three, the smallest at a tie. If it is 5, take `crop` of the year. Here 5 can remain in a class only if the crop class was missing. So nearly always all years before 2017 are the same, with the number of crops of 2017 to 2019.

> **CHOICE, tie.** We did not find what Earth Engine does with it. The smallest is our choice.

## 5. Part B: version 3

**Result.** A class for each of the n years. There is no status.

**Step 1. Gaps.** For t = 2 to n - 1 in order: if year t is 0 and both neighbours are not, it takes the class of year 3 if t = 2, and otherwise that of year t - 1. Then, if year 1 is 0, it takes the class of year 2. If year n is 0, it takes that of year n - 1. Filled years count in what follows. Two gaps in a row inside stay.

> **CHOICE, missing years.** Version 3 fills gaps and version 4 never does. In the maps of version 2 a pixel can be 0, or have no data in the image. In the code no data in one year stops the correction of the pixel in all years. The rule treats both as 0.

**Step 2. Odd years.** Year t, 2 ≤ t ≤ n - 1, is odd if years t - 1 and t + 1 have the same kind A, and A with the kind B of year t is in this table:

| A | B | Year t becomes |
|---|---|---|
| 12 | 6, 8 | 12 |
| 6 | 1, 8, 12 | 6 |
| 7 | 6, 8 | 7 |
| 8 | 6, 7, 12 | `crop` of year t |
| 2 | 6, 8 | 7. With `wet` = 1 the pair is not in the table. With 2: the class of year t - 1 |
| 1 | 8 | `crop` of years t - 1, t and t + 1, each its own. With `town` = 1: 1, and only year t |
| 1 | 6 | 1, if also years t - 2 and t + 2 exist and are 1. Otherwise nothing changes |

If `crop` of a year is 0, that year keeps its class.

**Step 3. Three passes.** Let q be the number of odd years after step 1. It is not counted again. For each t of a pass, in rising order, look at the classes as they are then. If year t is odd, change it by the table.

| Pass | Done if | Years t |
|---|---|---|
| 1 | q = 1 | 2 to n - 1 |
| 2 | 2 ≤ q ≤ n - 4 | 2 to n - 2 |
| 3 | 2 ≤ q ≤ n - 4 | 2 to n - 1 |

For t = 3 only the line 1, 6 of the table applies. With `third` = 1 this holds in pass 2 only.

**Step 4. First year.** If year 1 is 1: it becomes 6 if years 2 and 3 are both 6, and `crop` of year 1 (if not 0) if both are crops.

> **CHOICE, `third`.** No reason is given, and "third" depends on the first year that is asked for ([#65](https://github.com/fplaunchpad/core-stack-backend/issues/65)). We propose 1. An older file passes the number for it.
>
> **CHOICE, `wet`.** Barren is a class that no year of the pixel had ([#68](https://github.com/fplaunchpad/core-stack-backend/issues/68)). Version 4 leaves a crop year in water, and makes a tree year water. We propose 1.
>
> **CHOICE, `town`.** One odd year becomes three ([#919](https://github.com/fplaunchpad/core-stack-backend/issues/919)). We propose 1, as in version 4.
>
> **CHOICE, q ≤ n - 4.** A pixel with more odd years is left as it is. With five years or fewer, two odd years are never corrected.

## 6. What the corrections do to a history

All counts come from running every history: 262,144 of six kinds and gaps, 823,543 of seven kinds without gaps, and for version 3 46,656 of six years and 279,936 of seven without gaps. See [runs/questions.py](runs/questions.py) and [questions2.py](runs/questions2.py).

**Does the order matter?**

*Version 4.* Among separate single years no: each takes the kind of a year that is not single, so it is not changed. In point 5, the run of two before the single year gives the same in all 212 cases. Single years before pairs does matter, in 212 other histories: 1 1 7 8 1 8 gives 1 1 7 8 8 8, and with the pair first 1 1 1 1 1 8. Backwards in time 3,136 histories end otherwise, as ties go to the earlier kind. In step 3 the order is part of the rule.

*Version 3.* Yes. With windows from the last year to the first, 2,072 of 279,936 histories end otherwise. Pass 2 is nearly without effect: without it, no history of five or six years changes, and 6 of seven.

**Does a second run change anything?**

*Version 4, step 2:* 1,152 of 262,144 histories. *Step 3 alone: never.* Proof. Let year t have been done by step 3 and be single afterwards, so A before and after it, B in it. If step 3 had changed year t, it would be A, so its raw kind is B. As it was not changed, the raw kind of year t + 1 is not A. Year t + 1 then has its raw kind or, if step 3 changed it, that of year t, which is B. Neither is A, a contradiction. So a second run finds nothing to do.

*Version 3:* 18 of 46,656 and 213 of 279,936.

**Can a class appear that no year had?**

*Version 4:* never a kind. Proof: every change copies the kind of another year. But a class inside a kind can: `crop` of the year, 8 or 2.
*Version 3:* yes, barren in water. 726 of 46,656 histories get a new kind, all in this way.

**Can a real change be hidden?** A cleared forest, trees 6 and barren 7:

| Raw | Version 4 | Version 3 |
|---|---|---|
| 6 6 6 7 7 7 7 | the same | the same |
| 6 6 6 7 6 6 6 | 6 in all years | the same |
| 6 6 7 7 6 6 | the same | the same |
| 6 6 7 12 6 6 | 6 in all years | the same |
| 6 6 7 6 7 7 | 6 in all years | 6 6 7 7 7 7 |
| 6 6 7 6 7 7 7 | 6 6 6 6 6 7 7 | 6 6 7 7 7 7 7 |

- *One change for good is never touched in version 4.* Proof: if the first years are all A and the rest all B, no year has two equal neighbours of another kind, and no pair lies between two equal kinds. In step 3 the year before is corrected as in the raw history, by induction. Version 3 changes two such histories: 1 before trees, or before crops, from year 2 on.
- *Change with one doubtful year can be hidden or moved.* In the fifth line, forest is gone in three of the last four years, and the maps show none of it. A year later the clearing appears, three years late.
- *Step 3 never hides the first of two equal years.* It changes year t only if year t + 1 has the kind of year t - 1, so not that of year t. In step 2 both of two equal neighbours can be lost, in 56 histories: of the form A A B A B B or A B A B B A. No history of seven years loses three equal years in a row.

**Does one more year change earlier years?**

*Version 4:* only the last one, the provisional year. The final years are not written again. 68,208 of 823,543 histories show another kind for year 6 when year 7 is there. In Chintamani 16.3% of the pixels of 2025 have a kind that could still become that of 2024. How many will cannot be known without 2026. For 2019 to 2024 the final maps still have 9 to 12% of such changes. A run that starts again from the raw maps can change final years ([#184](https://github.com/fplaunchpad/core-stack-backend/issues/184)).

*Version 3:* any year. The number q and its limit cover the whole range. 6 1 6 1 6 2 with one more year, 1, becomes 6 6 6 6 6 2 1, and without it stays as it is.

## 7. Examples

Worked out by [runs/examples.py](runs/examples.py). Arguments are those of the code, unless said.

**C, six years**, `crop` is 9 in each year.

1. *Single.* 8 8 1 8 8 8: 8 8 9 8 8 8. With `crop` 0: 8 in all years.
2. *Not allowed.* 3 3 8 3 3 3: no change.
3. *Water.* 3 4 6 3 3 3: 3 4 4 3 3 3. And 6 6 3 6 6 6: 6 in all years.
4. *Two singles.* 6 7 6 12 6 6: 6 in all years.
5. *Run of two.* 6 7 6 7 7 7: 7 in all years. *Tie:* 6 7 6 7 12 12: 6 6 6 6 12 12, and with `later` 7 7 7 7 12 12. *A loser outside the run:* 6 6 7 6 7 7: 6 in all years.
6. *Run of three.* 6 7 6 7 6 8: 6 6 6 6 6 8. *Of four:* 6 7 6 7 6 7: 6 in all years.
7. *Run of two and a single.* 6 7 6 7 12 7: year 5 becomes 7, then 7 wins by four to two: 7 in all years.
8. *Pair.* 6 6 7 12 6 6: 6 in all years. 6 6 7 7 6 6: no change, with `same` 6 in all years. 6 7 7 6 6 7 has two pairs with `same`: 6 6 6 6 6 7. 12 6 7 1 6 12: no change, as no third 6 is next to it. 1 1 7 8 1 8: 1 1 7 8 9 8, as the single year goes first.
9. *Again.* 6 7 6 7 8 6: 6 6 6 6 8 6, with `again` 6 in all years. 1 7 1 8 7 1: 1 1 1 8 7 1, with `again` 1 in all years.
10. *Water unknown.* 6 3 6 3 3 3: 2 3 3 3 3 3. Year 1 has no year before it.
11. *Gaps.* 0 8 0 8 8 8: no change. All 0: all 0.

**C, more years.** The last year is provisional.

12. 6 6 6 6 6 7: no change. With 6 after it: 6 in all seven years. With 7 after it: no change.
13. 6 6 6 6 6 7 6 7: 6 in the first seven years, then 7. Year 7 compares year 6 as corrected.
14. 4 4 4 4 3 6 2: 4 4 4 4 3 3 2.
15. 6 6 6 6 6 7 12 6: no change. The same pair in years 3 and 4 of six is corrected.
16. 8 8 8 8 8 0 8: no change.

**A.** `built`, `water`, `bare`, `plant`, `crop`, `usual`.

17. 1 3 7 5 10 4: 1. With `built` 0: 3. With `water` 0 too: 7. 0 0 0 6 10 5: 6.
18. 0 0 0 5 10 5: 10. 0 0 0 5 8 5: 12. With `usual` -1: 8. With `crop` -1: 0.
19. 0 -1 -1 5 8 4: 8. 0 0 0 -1 8 4: 0. -1 3 7 5 8 4: 0.
20. Old variant: 9 9 8 gives 9. 10 8 9 gives 8. 5 5 8 with `crop` 11 gives 11.

**B**, `crop` is 9 10 11 8 9 10 11.

21. *Gaps only.* 8 0 6 8 8: 8 6 6 8 8. 8 6 0 8 8: 8 6 6 8 8. 0 0 8 8 0: 0 0 8 8 8. 8 0 0 8 0: 8 0 0 8 8. 0 6 0 8 0: 6 6 6 8 8.
22. 8 8 8 12 8 8 8: 8 in all years. With `crop` of year 4 0: no change. 8 8 12 8 8 8 8: no change, and with `third` 8 8 11 8 8 8 8.
23. 3 3 3 8 3 3 3: 3 3 3 7 3 3 3. With `wet` 1 no change, with 2: 3 in all years.
24. 1 1 1 8 1 1 1: 1 1 11 8 9 1 1. With `town` 1: 1 in all years.
25. 1 1 1 6 1 1 1: 1 in all years. 1 6 1 1 1 1 1: no change.
26. 6 12 6 8 6 1 6, three odd years: 6 in all years. 6 8 6 8 6 8 6, five: no change. 6 12 6 8 6: no change, as 2 > 5 - 4.
27. 1 6 6 6 6 6 6: 6 in all years. 1 9 8 8 8 8 8: 9 9 8 8 8 8 8.
28. *Three years.* 8 12 8: 8 10 8. 1 8 9: 9 8 9.

## 8. Points that a reader could ask

1. In part C, points 1 to 5 of step 2 are all cases. Four places for single years allow no run of three with another run, and no two runs of two.
2. Counting in point 4 looks at the six years only, also if there are more.
3. In a run of two or more, both `may(A, B)` and `may(B, A)` hold, as both are in the condition of a single year. A run of three or four never has a third kind.
4. In step 4, the class of year t - 1 is used even if its corrected kind is not water. In step 2 it is the raw class, and in step 3 the corrected one. With n > 6, step 3 makes year 6: 3 3 6 3 6 6 3 gives 3 in all years.
5. `crop` is used only in a year that becomes a crop. A crop year keeps its own class also if `crop` is another one.
6. In part B, the kinds of the neighbours are compared: 8 and 11 on both sides are the same kind. The filled class of step 1 is a class and not a kind.
7. In part B, a line of the table that changes nothing (1, 6 without built-up two years away, or t = 3) still counts in q.
8. In part B with n = 3, year 3 is the last, so t = 2 only. There t - 2 and t + 2 do not exist, and the line 1, 6 does nothing.
9. Refused comes first, before any result.

## 9. Settled readings

Questions that came up when a second program was written from these words ([reference](../../../reference/land_cover_years/README.md)).

1. **Old variant for years before 2017**: 0 votes like any other value. So 0, 0, 8 gives 0, and 0, 8, 9 is a tie that gives 0. A 5 without a crop class gives 0. It accepts the classes of version 3, and 5.
2. **An argument out of range** refuses the input, as a value does. So does a pair in `may` with kind 0, with two equal kinds, or with a number that is no kind.
3. **The crop class of 2017** is no input for a year before it, so a wrong one there refuses nothing.
4. **The five maps of the year itself** are no input for a year before 2017, so a value out of range there refuses nothing. Each still has to be a whole number.
5. **The maps of 2017** are no input for 2017 and later years in the same way: such a year uses only its own five maps. For 2017 itself both are the same maps.

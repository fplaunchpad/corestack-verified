# The figures in the texts of the village and planning reports: what looks wrong in CoRE Stack

At `d5cdc25d`. "Not known" means found neither in `reference/findings/findings.csv` nor in the 596 issues of our fork on 29 December 2026, searched by words in titles and texts. All runs are of the project's own functions on made-up data: [runs/faults.py](runs/2/faults.py). None was seen in published data. Nothing was reported.

## Not known before

### 1. One work without a date stops the sheet of works

`stats_generator/utils.py:2759-2776`. The date is read with `strptime`, and only `ValueError` is caught. A blank date gives `TypeError`. Works counted, of three:

```
                               per watershed    per village
three with a full date         3                3
one of them without a date     TypeError        2
one with an empty text         2                2
three with 2019-07-05 only     no sheet         3
```

The last line is a second fault: the sheet for watersheds reads only dates with a clock time. *Tried to refute.* All 84,891 works in the layer of Chintamani have a full date, so neither shows there. A layer of another tehsil was not looked at.

### 2. A blank fortnight stops the seasonal sheet

`stats_generator/utils.py:3198-3252`. Two fortnights in one kharif:

```
10 and 20      30
10 and null    TypeError
10 and NaN     nan
```

*Tried to refute.* We do not know whether the layer can have a `null`: that depends on how the fortnights are made. Near [#74](https://github.com/fplaunchpad/core-stack-backend/issues/74), where a whole year without data is 0.

### 3. The tehsil report names the wrong years for the works

`dpr/gen_tehsil_report.py:2536-2538`. The first year is fixed as 2005, and the last follows from the number of columns. With a sheet for 2017 to 2022 the report says `2005-2010`. *Tried to refute.* The years are right when the sheet begins in 2005. The first year of the sheet comes from the record of the layer, so this holds as long as that says 2005. The published list of columns ([`get_tehsil_data.json`](https://github.com/fplaunchpad/core-stack-backend/blob/800ff992/public_api/data_dictionary/get_tehsil_data.json#L3930)) begins with 2005, so the report is right today, and no issue was made.

### 4. Water that falls for four years does not count as falling

`dpr/gen_tehsil_report.py:2805-2819`. Below three known years the watershed passes. With three or four the test can never find a fall, as its smallest p is above 0.05.

```
water area by year       score   good for fish
100 80 60 40 20          0.67    no
100 50 10 1              1.00    yes
one known year           1.00    yes
```

*Tried to refute.* The yearly water layers begin in 2017, so it needs blanks or a short layer. Near [#16](https://github.com/fplaunchpad/core-stack-backend/issues/16), on years that a trend leaves out.

### 5. A village without a known school distance gets a class

`dpr/gen_village_report.py:858-910`. A missing distance counts as 999 km, and one to higher education gives red.

```
schools (km)     higher (km)    class     score
1 1 unknown      3              yellow    0.66
1 1 unknown      9              red       0.33
1 1 1            unknown        red       0.33
no line at all                  none, and 0.33 in the mean
```

*Tried to refute.* In the layers looked at for [#885](https://github.com/fplaunchpad/core-stack-backend/issues/885) no distance is missing. Near [#461](https://github.com/fplaunchpad/core-stack-backend/issues/461), which leaves the education map out.

### 6. A blank number of households reads as none

`dpr/utils.py:100-140`. 5 households of one group and a blank for another give "Single Caste Group". The text `none` for the first group gives the same, as any text that is no number counts as present. *Tried to refute.* The form may fill in 0 by itself. We have no form here.

### 7. A watershed listed twice has one stress twice

`dpr/tehsil_report.py:282-307`. A pattern with the watersheds `1_1, 1_1` gives `['P', 'R', 'R']`. *Tried to refute.* We have not seen a list with a repeated watershed.

## Small

- `dpr/services.py:193-200`: 1 ha is 2.47105 acres. The exact factor is 2.4710538. The error is 15 m² in 1,000 ha. It is seen only in the fourth decimal, which is given out. `1,5` with a comma gives nothing, and -1 gives -2.471.
- `dpr/tehsil_report.py:165-210`: shares that add up to 120% are shown without a word. The mix of a single watershed (`_build_mix`) does not show what is left: 30% and 50% stand alone.
- `dpr/gen_dpr.py:822-842`: `Asha` and `asha` are two settlements.

## Known already, seen again

| Issue | Seen in the runs |
|---|---|
| [#70](https://github.com/fplaunchpad/core-stack-backend/issues/70) | 140 mm from 30 June goes to the zaid before |
| [#112](https://github.com/fplaunchpad/core-stack-backend/issues/112) | a well in a watershed without a settlement has `N/A`, and so has one on a shared border |
| [#447](https://github.com/fplaunchpad/core-stack-backend/issues/447) | a watershed without any work is not one of few works |
| [#461](https://github.com/fplaunchpad/core-stack-backend/issues/461) | an unknown or misspelt class is red, "Low" and 0.33 |
| [#603](https://github.com/fplaunchpad/core-stack-backend/issues/603) | a village in two lines has its people twice in the text on groups |

## Looked wrong, and is not

- **Submitted works.** 3 submitted and 2 approved give 5 in the tracking of all plans and 3 on the page of the plan. The API guide says both. A reader of the two pages will still be surprised.
- **Limits of 17 and 33 percent.** Exactly 17 and 33 do not pass, as "above" says.
- **0.34 + 0.33 + 0.33** is exactly 1.0 in floating point, so the comparison with 1.0 holds.
- **The class of irrigation at 0.33 and 0.66** is medium in the text and on the map alike.

### 8. A watershed that is dry in most years is good for fish

`dpr/gen_tehsil_report.py:2758`, `2782` at revision 800ff992. A year without any water is left out of the mean shares ([#1028](https://github.com/fplaunchpad/core-stack-backend/issues/1028), [runs/2/fish_dry.py](runs/2/fish_dry.py)).

```
water in 9 years         score   good for fish
5 5 5 5 5 5 5 5 5        1.00    yes
0 0 0 0 5 0 0 0 0        1.00    yes
```

In Chintamani 109 of 132 watersheds are good, 40 of them with such a year. *Tried to refute.* The trend test does not catch it. Our rule in section 7 takes the shares as given, so it has the same gap.

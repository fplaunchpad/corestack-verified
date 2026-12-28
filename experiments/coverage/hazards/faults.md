# Rain, fire, wind and drought in a forest: what looks wrong in CoRE Stack

Revision `d5cdc25d`. "New" means found neither in `reference/findings/findings.csv` nor in the issues of our fork on 28 December 2026, searched by words. Paths are below `computing/hazards/`. All runs are in [runs/faults.py](runs/faults.py), on a stand-in for Earth Engine.

## New

**1. A fire in the dry season is judged by the greenness from before it.** Reported as [#1006](https://github.com/fplaunchpad/core-stack-backend/issues/1006). `forestfire_sensitivity/forest_fire_resistance_resilience.py:187-218` and `266-289`. A fire belongs to its crop year, July to June. The greenness of that year is the median of all clear images from July to June. Forest fires in India come mostly from February to May (from memory), so most images are older than the fire. A forest that loses 60% of its greenness, and has it back after a year, with a clear image each month from October to May:

```
day of the fire   year   resistance class   resilience class
2014-10-01        2014   1                  4
2014-12-20        2014   1                  4
2015-02-15        2014   3                  0
2015-03-15        2014   3                  0
2015-04-15        2014   3                  0
```

Class 3 is "no loss". As there is no loss, the recovery is not worked out either, and the bad year 2015-16 is never looked at. It is not marked as an event, so it also counts as a normal year. *Tried to refute.* The docstring states the window, so it is meant as a convention, and it fits the monsoon, when the heavy rain comes at the start of the year. Nothing says what it does to fire. With more than half of the clear images after the fire the result is right. Cyclones in May have the same problem. How many fires are affected needs the dates of MODIS. A question to the team, and in our view the most important one here. The rule keeps to the code, as `green` is an input.

**2. Where it burns in more than half of the years, burning is normal.** Reported as [#1007](https://github.com/fplaunchpad/core-stack-backend/issues/1007). `forest_fire_resistance_resilience.py:245` and `export_fire_index.py:180-183`. A year is an event if z > 1, and normal if -1 < z < 1. With a fire of the same strength in k of the 21 years:

```
years with fire   z with   z without   class of the fire years   mean of the normal years
             10   1.05     -0.95       1                         0.50
             11   0.95     -1.05       -                         0.35
```

The greenness is 0.50 without fire and 0.35 with it. The code does not store the baseline, so the last column is from our rule, which gives the same results as the code. From 11 fire years on there is no event, and the baseline is made of the fire years *only*: the years without fire are below -1 and are left out. A related case is more common: a weak fire beside a strong one is a normal year. With fires of 300, 40 and 40 MW the weak years have z 0.34, no class, and are in the baseline, although the greenness fell by 40%. *Tried to refute.* "Non-anomalous" is what the comments say, and for rain two sides make sense. For fire a year without fire cannot be abnormal. How many pixels burn so often was not checked. A question of method.

**3. Forest that never burnt before 2025 gets no fire score after it.** `forestfire_sensitivity/export_fire_index.py:183`. The z-score is masked where the spread from 2004 to 2024 is 0, for all years. Two forests with the same fire of 500 MW in 2025:

```
no fire before              z in 2025 -
one of 40 MW in 2010        z in 2025 58.47
```

*Tried to refute.* The division has to be guarded. But a mask reads as "no data", and downstream as "no event". It changes nothing up to 2024: a pixel without spread has no fire then. It starts with the fire index for 2025, and in the classes once the greenness of 2026-27 is complete. The same holds for rain, where it hardly happens.

**4. The PET of four months jumps by a third in leap years.** Reported as [#1008](https://github.com/fplaunchpad/core-stack-backend/issues/1008). `generate_spei/download_base_datasets.py:108-110`. The PET of a month is the sum of the 8-day images that start in it. A month has three or four of them, and the dates move by a day in leap years. With 4 mm on every day, in mm:

```
month    Jan  Feb  Mar  Apr  May  Jun  Jul  Aug  Sep  Oct  Nov  Dec
right    124  112  124  120  124  120  124  124  120  124  120  124
2023     128  128  128   96  128  128  128  128  128   96  128  116
2024     128  128  128  128   96  128  128  128  128  128   96  120
```

SPEI compares each month with the same month of other years, so a constant error cancels. This one does not: April and October look too dry in 2004, 2008, ..., 2024, and May and November too wet. *Tried to refute.* The sums of January to March, April to June and so on have the same number of images in all years, so SPEI-3 and SPEI-12 are hardly touched, and the drought years of the forest, which use July to September, are right. Only SPEI-1, which is written for every month, is wrong. How much was not run, as R is not here. #55 is another fault, in `et_downscale/pet.py`. Alternative: give each image to the months by its days.

**5. A later end year takes away figures of earlier years.** `hybrid_tree_mask.py:213-236`. The period has to reach the last year. Forest that is cut in July 2023:

```
end year 2024    length 21, 2004 to 2024
end year 2025    length 0
```

All classes of 2004 to 2024 of this pixel go when 2025 is added. The hazard code has a frozen baseline so that "already-published" figures do not drift. *Tried to refute.* The cause is [#282](https://github.com/fplaunchpad/core-stack-backend/issues/282), which does not name this result. Best as a comment there. It also changes the baseline of rain while the end year is before 2024, as the forest period ends with the end year (read, not run).

**6. One year of trees in five is a forest without a break.** `hybrid_tree_mask.py:195-210`. The correction takes "trees" from two years on each side and never takes any away.

```
the maps say trees in             forest period
2004, 2009, 2014, 2019, 2024      2004 to 2024
2015 to 2024                      2012 to 2024
2024                              2022 to 2024
```

The third year before 2015 comes from the land cover map of 2015, which also counts for 2014-15. So the baseline of a plantation has up to three years of the land before it. *Tried to refute.* The window is documented, and #282 names its effect at the end. Its effects on noise and at the start are not described anywhere. A question. `fill` 1 in the rule is an alternative.

**7. The README names Terra and Aqua, the code uses Terra only.** `computing/forest_fire/README.md:3`, `25`, `computing/forest_fire/forest_fire_utils.py:19`, against `forestfire_sensitivity/export_fire_index.py:100`, where only MOD14A1 is read. Code read, not run. Aqua passes at about 13:30, when most fires burn (from memory). Small.

## Questions, no error shown

- The next year may be an event of the same hazard, or of another one, and still measures the recovery.
- z is interpolated between cells. Where nothing burnt from 2004 to 2024 the cell has no z. If Earth Engine gives nothing next to such a cell, a burnt cell that stands alone loses most of its pixels. We could not run this.
- The mean of the classes 1 and 4 is 3.
- One normal year is enough for a baseline.

## Refuted

- *The baseline contains the event.* For the greenness it does not. For z it does, which is usual and lowers z.
- *The last year has no next year.* The code fetches one more year and refuses if it is not over.
- *Zero distance to the baseline divides by 0.* There is a floor of 10⁻⁶, and the classes do not use it.
- *Population or sample deviation changes the events.* Only for z from 1 to 1.025.
- *A band without a name shifts the years by one.* Documented, and tested in the project.
- *`length` overflows a byte.* At most some 20 years.
- *Fire figures lose years without data.* The index has 0 there, never a gap.

## Known, seen again

| Fault | Line | Issue |
|---|---|---|
| Event without a clear image, or without a baseline, gets class 1. All 9,145 such cases in our run | `rainfall_sensitivity/rainfall_resistance_resilience.py:277`, `334-342` | 192 |
| Baseline of wind and drought from years without forest | `drought_sensitivity/drought_resistance_resilience.py:224` | 264 |
| Lost forest is left out | `hybrid_tree_mask.py:213` | 282 |
| Correction of Landsat 8 goes the wrong way | `rainfall_resistance_resilience.py:183` | 190, 918 |
| Largest fire is a yearly sum, mean is a yearly total | `computing/forest_fire/forest_fire_utils.py:50` | 268, 235 |
| Areas on a sphere | `computing/local_compute_helper.py:1027` | 155 |
| Layers are not extended | `drought_resistance_resilience.py:64` | 369 |

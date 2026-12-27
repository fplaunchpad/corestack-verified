# Weekly drought classes

CoRE Stack's reading of the [Manual for Drought Management](https://vedas.sac.gov.in/static/pdf/Drought%20Manual-2020.pdf), updated to December 2020: 0 none, 1 mild, 2 moderate, 3 severe, for each week of the season. It is not the printed rule:

- The manual has no mild class. Mild is CoRE Stack's name for a week with too little rain whose indicators do not make a moderate drought. The manual calls it normal.
- The manual's own rule can give a milder class when things get worse. Two moderate indicators and a normal one are moderate, but two severe ones and a normal one are normal. Here both are moderate.
- The manual gives a class to an area for a season, after a check in the field. Labels for single weeks are CoRE Stack's.

[DroughtManual.lean](../../spec/Envspec/DroughtManual.lean) states the printed rules and proves all the differences between the classes.

Weeks before the onset get 0 here. CoRE Stack's code gives them no class, so a caller has to tell them apart by the onset.

```
python3 drought/breaks.py    # 30 deliberate mistakes, each has to be rejected
python3 drought/test.py      # 20,000 seasons against exact arithmetic in Python
```

`drought_spec.ml` has the definitions, `drought_laws.ml` facts about them, `drought_kernel.ml` the code that ships, and `drought_entry.ml` the function `run` for other programs.

Weeks are counted from 0 at the first week of the season, which is standard week 19 in CoRE Stack. Windows are four weeks and have the number of their first week. Rain is in micrometres for each week, VCI and MAI in hundredths of a percent, SPI in thousandths. -1 is a missing value, and -1,000,000 a missing SPI.

Sown land is given as two numbers in one unit, the area and the usual area. The limits of 75% and 85% are then exact. A share that is rounded first can fall on the wrong side of one of them. To use the kharif area of `../crops` with the mean of 8 years, pass 8 times the area and the sum of the 8 years.

## What is proved

Vox: the class of every week and window, and the longest dry spell, equal the definitions in `drought_spec.ml`. Worse indicators never give a milder class. A missing VCI or MAI can only make a class milder. Greener or moister land, or more sown land, never has a worse level. There is no drought before the onset. A week is at least as bad as every window that holds it, and has the class of one of them. There is one label for each week.

Lean ([WeeklyDrought.lean](../../spec/Envspec/WeeklyDrought.lean)): these definitions in whole numbers equal those of [Drought.lean](../../spec/Envspec/Drought.lean) in exact fractions, for the class of a window, the label of a week and the dry spell. That the last is the longest run is `hasRun_iff` in `Runs.lean`.

## What is not proved

- The definitions are written in OCaml and Lean, and kept equal by hand.
- The inputs. SPI, VCI, MAI, normal rain and the week of the onset come from elsewhere, and so does their rounding: a VCI of 39.996% that is passed as 4000 is no longer severe.
- The caller has to give the onset as a week of the season. An onset before the season is week 0.
- That `drought_entry.ml` accepts every good input, passes each array in the right place and returns the right list. This is tested.
- A missing week of rain is not dry. So gaps in the rain hide droughts. That is the rule, and not a fault of the program.

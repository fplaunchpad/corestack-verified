# Water balance of a watershed

Change of storage = rain - runoff - evapotranspiration, for each period, and the running total. Rain and runoff are given for each day and evapotranspiration for each period, all in micrometres. -1 is a missing value. A change and a storage can be negative, so each has a flag that says whether it is known, and is 0 when it is not.

```
python3 balance/breaks.py    # 23 deliberate mistakes, each has to be rejected
python3 balance/test.py      # 6,003 cases against exact arithmetic in Python
```

`balance_spec.ml` has the definitions, `balance_laws.ml` facts about them, `balance_kernel.ml` the code that ships, and `balance_entry.ml` the function `run` for other programs.

## The days at the end

A period lasts `len` days and the last one ends with the series. A year has 26 fortnights and one more period of one day, or of two days in a leap year. That period needs its own evapotranspiration. The input is refused when `et` does not have one value for each period. CoRE Stack instead lets fortnights run on from 1 July 2017 over the end of a year. For that, pass all years as one series. If the days do not fill the last fortnight, it is a shorter period and needs its own evapotranspiration.

For yearly figures, call it for one year with `len` at 366.

## What is proved

Vox, for the periods that the program returns:

- each day of the series is in exactly one period;
- the rain of the periods adds up to the rain of all days, and so for runoff. The evapotranspiration adds up to that of the periods;
- one missing day makes the sum of its period missing, and with it the change. No storage is known from that period on;
- the storage after each period is the storage at the start with all changes so far added. When every period is known, the changes add up to all rain less all runoff less all evapotranspiration;
- nothing overflows for up to 40,000 days of up to 10 m.

Lean ([Balance.lean](../../spec/Envspec/Balance.lean)): the periods, one after the other, are the days of the series in order. The whole-number sums and changes are those of exact numbers with explicit missing values (`Envspec.total`).

## What is not proved

- The definitions are written in OCaml and Lean, and kept equal by hand.
- The laws are about whole periods. How evapotranspiration for a day is shared between two periods is the caller's work.
- That `balance_entry.ml` accepts every good input and passes each array and the start in the right place. This is tested.
- Water that flows in from other watersheds, irrigation and pumping are not in this balance. Neither is the depth of the water table, which needs the yield of the aquifer.

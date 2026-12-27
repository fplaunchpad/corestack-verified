# Runoff of a day, for a land unit and for a watershed

From daily rain and land units (land cover, soil group, slope) to daily runoff by the curve number method, with the rules that the CoRE Stack's local code documents. The five days before a day decide whether the ground is dry, average or wet.

```
make -C native runoff          # needs the Vox compiler in .tools/vox and z3
make -C native runoff-breaks   # 34 deliberate mistakes, each has to be rejected
make -C native runoff-check    # against exact fractions; needs Lean for the list of retentions
```

Depths are whole micrometres. Rain is 0 to 2 m a day, or -1 when it is missing. Areas can be in any one unit, with a total of at most 2 * 10^12: 200 km² in square centimetres.

## Files

| File | What it holds |
|---|---|
| `arith.ml` | Product as repeated addition, quotient as repeated subtraction, and code for both that is proved equal. |
| `day.ml` | Runoff of one day: definition, bounds and code. The [Vox and Lean trial](../voxlean/README.md) replaces this file by a Lean function. |
| `spec.ml` | The definition: five days before, wetness, mean of a watershed, whole series, lookup in the table. |
| `laws.ml` | Bounds: runoff is never below 0 or above the rain, and nothing overflows. |
| `kernel.ml` | The code that ships. It keeps a running total of five days. Its types say that it equals the definition. |
| `runoff_entry.ml` | The functions for callers outside Vox. They check every number. |
| `table.ml` | Retentions, written by Lean from `../../spec/RetentionMain.lean`. |
| `run.ml`, `check.py` | A program that reads requests, and the comparison. |
| `breaks.py` | The deliberate mistakes. |
| `../../spec/Envspec/WholeRunoff.lean`, `RetentionTable.lean` | The exact definition in whole micrometres, and the table. |
| `../../spec/Envspec/VoxRunoff.lean`, `VoxTable.lean` | `arith.ml`, `day.ml`, `spec.ml` and `table.ml` in Lean, written by `../lean/vox2lean.py`. |
| `../../spec/Envspec/VoxLink.lean`, `VoxLookup.lean` | Proofs that these are the definition and the table. |
| [`../../equations`](../../equations/README.md) | The printed equation over the real numbers, and the proof that the program computes it. |

## What is proved

Vox checks each time the code is compiled:

- the running total is the rain of the five days before the day, and the day itself is not in it;
- up to 35 mm is dry, up to 52.5 mm average, and more is wet;
- the runoff of a day is the formula in `day.ml`, rounded down;
- the result is missing exactly when the rain of the day or of one of the five days before is missing. So the first five days of a series are always missing;
- the runoff of a watershed is the sum of the runoff of each unit times its area, divided by the total area and rounded down;
- both lie between 0 and the rain of the day;
- no sum or product overflows, no index is out of range, no divisor is 0, and the loops end;
- `refused = 0` exactly when all numbers are in range, so the code cannot refuse good input;
- the lookup of a retention reads the three numbers of its cover, soil and bin.

Lean proves:

- `day.ml` and `spec.ml` with 63-bit numbers are the exact definition below, for all input that is accepted (`VoxLink.lean`);
- all 7,272 numbers of `table.ml` are those of the formula, and every cover, soil and slope finds its row (`VoxLookup.lean`);
- the result is the printed equation over the real numbers, to within the rounding below ([equations](../../equations/README.md));
- the whole-number formula is the exact definition rounded down, and more rain or a smaller retention never gives less runoff;
- the retentions in the table are within half a micrometre of the formula. With them, the runoff of a day is less than 1.6 micrometres too low and at most 0.6 too high (`runoff_error`). The mean of a watershed can be one micrometre lower still (`mean_error`);
- in the table wetter ground never holds more, and water and flooded land hold nothing on any soil and slope;
- a slope in a bin gives a runoff between those of the two ends of the bin (`bin_error`).

## The choice about water

`retentions water_runs_off ...` makes the choice of [#15](https://github.com/fplaunchpad/core-stack-backend/issues/15) explicit. With `true`, all rain on water and flooded land runs off, as in the local code. With `false`, none does, as in the Earth Engine code: these units get a retention of 10 m, and `Laws.holds_all` proves that the runoff is then 0 for any rain. The area of the water stays in the mean in both cases.

## What is not proved

- **The translation to Lean.** `../lean/vox2lean.py` reads the compiler's syntax tree and stops at anything that it does not know. It is trusted.
- **`run.ml`.** The program that reads requests for the tests.
- **The slope bins.** They are 0.005 wide. The rounding above does not include them. For crops, two neighbouring bins differ by at most 2.9 mm on a day with 295 mm of rain, and for trees by 4.1 mm. A caller with exact retentions can pass those instead.
- **The definition itself.** No hydrologist has read it. Neither the curve numbers nor the result were compared with measured runoff.
- **The caller.** Which pixels make a unit, the order of the arrays, and the dates of the days.
- **The tools.** The Vox compiler, Z3, Lean and the run-time system are trusted.

## Products in Vox

Vox knows nothing about the product of two variables, not even that it is 0 when both are 0. `arith.ml` therefore does not use the machine's multiplication or division for them. It doubles and halves, and that is proved. Nothing extra is trusted for this.

## Tests

`check.py` compares with exact fractions in Python: 4,202 series of units (122,235 days) and 1,489 of watersheds, with days at 35 and 52.5 mm and next to them, retention 0, gaps, and the largest numbers allowed. All days are equal. 17 bad inputs are refused.

Nine years of days for 1,000 units, with rain on one day in four, take 0.08 s on an Apple silicon Mac mini.

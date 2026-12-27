# The runoff equation, from print to program

The equation of the curve number method over the real numbers, as the sources print it, and proofs that the program in [native/runoff](../native/runoff) computes it.

```
printed equation, real numbers          Equations/Paper.lean
   | proved in Lean (Runoff.lean, Program.lean)
specification in whole micrometres      ../spec/Envspec/VoxRunoff.lean, VoxTable.lean
   | written by a program (../native/lean/vox2lean.py)
specification in Vox                    ../native/runoff/spec.ml, day.ml, arith.ml, table.ml
   | proved in Vox when the code is compiled
the code that runs                      ../native/runoff/kernel.ml, runoff_entry.ml
```

In the [Vox and Lean trial](../native/voxlean/README.md), the runoff of a day is a Lean function that is compiled into the program. `scs_paper` proves that this function is the printed equation, rounded down, and `compiled_unit` and `compiled_watershed` that the series are the same (`Equations/Compiled.lean`).

No formula is kept equal by hand. One step is read and not proved: that the conditions of the theorems are what the types in `runoff_entry.ml` say when `refused = 0`.

## What is proved

For any land cover, soil group, slope and daily rain that the program accepts:

- `program_unit`: the runoff of a land unit is missing on the same days as in the equation. On other days it is less than 1.6 micrometres too low and at most 0.6 too high.
- `program_watershed`: the runoff of a watershed is the mean of the equation over its units, weighted by area, and missing on the same days. It is less than 2.6 micrometres too low and at most 0.6 too high.

Both bounds have a further 10^-9 of a micrometre, for the exponential. `expo_error` bounds it: the 61 terms that wrote the table are within 10^-25 of the real exponential.

**The slope is rounded first.** The program takes slopes in bins of 0.005, so the theorems are about the equation at the middle of the bin. This is within 0.0025 of the given slope (`slopeUsed_error`). Slopes of 0.5 and more are taken as 0.5. On a day with 295 mm of rain, two neighbouring bins can differ by 4.1 mm of runoff. That is far more than the rounding above.

## Where the equations come from

CoRE Stack cites Mishra, Jain, Pandey and Singh 2005, [Hydrological Processes 19, 2701-2718](https://doi.org/10.1002/hyp.5736), model 2 of table I. That model is the equation proved here. For the rain of the days before, the paper refers to the handbook (NEH-4). It gives neither the limits in millimetres nor the formulas for dry and wet ground.

The paper compares six models on 234 watersheds in the USA. Model 2 is the existing method, and the paper finds that it generally does worse than the others. It recommends model 6 for practical use: no initial loss, and moisture that follows the rain of the five days before without jumps. CoRE Stack uses model 2.

| Equation | Source | Seen |
|---|---|---|
| Q = (P - Ia)² / ((P - Ia) + S), 0 for P ≤ Ia | Mishra et al. 2005, eq. 4; [National Engineering Handbook, part 650, chapter 2](https://directives.nrcs.usda.gov/sites/default/files2/1712930818/31754.pdf) (2021), eqs. 2-1a and 2-1b; [Baltas et al. 2007](https://hess.copernicus.org/articles/11/1825/2007/hess-11-1825-2007.pdf), eq. 1 | yes |
| Ia = 0.2 S | Mishra et al., eq. 3 and table I; the handbook, eq. 2-2; Baltas et al., eq. 2 | yes |
| S = 25400 / CN - 254 | Mishra et al., eq. 5; the handbook, eq. 2-4, as CN = 1000 / (10 + S) in inches | yes |
| Curve numbers for dry and wet ground | Chow, Maidment and Mays 1988 | no |
| Slope correction | Sharpley and Williams 1990; [SWAT+ manual](https://swatplus.gitbook.io/io-docs/theoretical-documentation/section-2-hydrology/chapter-2-1-surface-runoff/2-1.1-runoff-volume-scs-curve-number-procedure/2-1.1.1-scs-curve-number/2-1.1.1.4-slope-adjustments) | in the manual |
| CN for wet ground inside the slope correction | the code of CoRE Stack | no |
| 35 and 52.5 mm in five days | the code of CoRE Stack | no |
| Curve number of each land cover and soil | the code of CoRE Stack | no |

The 2021 handbook has no classes by five-day rain. It says that the condition of the ground varies from storm to storm and refers to state supplements.

## What is not proved

- That the equation predicts runoff in India. This needs gauges, not proofs.
- Anything about CoRE Stack's own code. The program is ours.
- With `water_runs_off = false`, water and flooded land give no runoff. That is a choice of the Earth Engine code, not part of the equation.
- The caller: which pixels make a unit, and the order of the arrays.
- The tools: Lean, Mathlib, the Vox compiler, Z3, and `vox2lean.py`. It reads names as they are spelled, and stops at code where a name could mean something else (`test_vox2lean.py`).

## Build

```
make -C native link          # writes the Lean form of the specification
make -C native link-check    # fails when it is out of date, or when a proof fails
make -C native link-breaks   # 15 changes to the specification, each has to break a proof
cd equations && lake exe cache get && lake build     # downloads Mathlib
```

`#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.

# Change in well depth of a watershed

Write a Lean 4 specification of this calculation, with proofs of the properties you think a hydrologist would expect of it, and a program that runs it.

## The calculation

A watershed gains or loses groundwater over a year. This is `DeltaG`, in millimetres of water spread over the whole watershed; it is negative for a loss. The change in the water level in wells is larger than `DeltaG`, because water fills only the pores of the rock. The specific yield is the fraction of the rock's volume that releases water, for example 0.03. The change in well depth, in metres, is `DeltaG / (specific yield * 1000)`.

A watershed can lie over several aquifers. The specific yield of the watershed is the average of the yields of its aquifers, weighted by area.

## The data

* The watershed's total area.
* A list of aquifer pieces inside the watershed. Each has an area and a yield. The yield in the source map is text such as "Upto 3%"; it has been turned into a fraction. For some pieces the source has "-", a blank or "Not Explored".
* The aquifer map does not cover every place, so the pieces need not add up to the watershed's area.
* `DeltaG` for the year. It can be missing.

## The program

`.lake/build/bin/welldepth FILE` reads one watershed a line:

    AREA DELTAG PIECE PIECE ...

`PIECE` is `AREA:YIELD`. Numbers are fractions `n/d`, `DELTAG` can be negative (`-n/d`), and `-` stands for a value that is missing or not known. There can be no pieces. It prints one line for each watershed: the change in well depth as `n/d`, or `-` when you decide there is no answer.

## What to hand over

1. The specification, proofs and program, building with `lake build` and without `sorry` or new axioms.
2. `NOTES.md`, at most a page: every decision that this description leaves open, what you chose and why; the properties you proved; and anything that got in your way.

## The library

`Envspec/` is a small library of definitions for environmental calculations. Use what fits and ignore the rest. Change it only if you must, and list any change in `NOTES.md`.

# Review: groundwater figures for each micro-watershed

Working from DESCRIPTION.md and general knowledge only. "MWS" is micro-watershed; "unit" is a national assessment area (block, mandal, taluk or similar). Statements about the national data are from memory and are marked "to check". All numbers below are invented, apart from those of the worked example.

## Overall view

The arithmetic is simple and the worked example is right. The risk is in what readers take the figures to mean. The sheet is headed by an MWS and its area in hectares, but six of its eight yearly columns are volumes for a whole unit that may be a hundred times larger. The workbook does not say so, does not name the unit, and omits the share that would show how weak the match is. I would not sign it off until decisions 1 to 5 are settled.

## Worked example, checked

- 620 / 1,000 = 62%. Correct.
- 0.2163 + 0.0254 = 0.2417. Correct.
- 0.4140 - 0.0414 = 0.3726, so availability is recharge less natural discharge. Correct.
- 0.2417 / 0.3726 = 64.87%. The stage agrees and "Safe" is right.
- From the rounded row: 0.22 + 0.03 = 0.25, but the row says 0.24. A reader who adds the row finds an error that is only rounding.
- The 62% appears in the text but in none of the workbook's columns.

## Inputs

- **"Availability".** The stage is defined over the annual extractable resource; the input is called "availability". In the example they agree. National tables also carry "net availability for future use", which is what remains after allocations (to check). If a year's file supplies that instead, a unit with recharge 0.414, discharge 0.0414 and extraction 0.2417 would show about 0.13 rather than 0.3726. The meaning must be confirmed for each year.
- **Method.** The national method changed between the 2013 and 2017 assessments (to check). Earlier classes also used the water-level trend, so a unit at 85% could be classed differently from the limits given here. The description gives one set of limits for all years.
- **Units of volume.** National tables are often in hectare-metres. 1 bcm = 100,000 ha-m. A year read in the wrong unit would be out by that factor, and nothing here would notice.
- **Units change over time.** They are split, merged and renamed, and some states change the kind of unit used.
- **Area.** It may be supplied or calculated. The overlap is always calculated. The two can disagree.

## Steps, tried by hand

### Choosing the unit (step 3)

1. **Near tie.** MWS of 1,000 ha: A 510 ha at 65% (Safe), B 490 ha at 140% (Over-Exploited). It gets 65%, Safe. A small redrawing of a boundary gives 140%, Over-Exploited. Weighting the two stages by area gives 0.51 x 65 + 0.49 x 140 = 101.75%, a figure nobody assessed. I would keep one real unit, since the class is an official label of a unit, but show that the match is split.
2. **Three or more units.** 40, 35 and 25%. The winner covers less than half.
3. **Sliver.** An MWS at the edge of the mapped area overlaps a unit by 3 ha of 1,000. It gets that unit's stage and class with a share of 0.3%. At 0 ha it would say "No Data". The step from 0 to 3 ha changes the answer entirely, on what is probably boundary error.
4. **Uncovered majority.** A covers 30%, and 70% is unmapped. A is chosen. Largest overlap ignores the uncovered part.
5. **Unit in several pieces.** A in two polygons, 300 + 300 ha; B in one, 400 ha. By polygon B wins; by unit A wins with 600. The description does not say which. By unit is the evident intent.
6. **Exact tie.** 500 and 500. Nothing is said; the result could depend on file order and change between years or runs.
7. **Saline or lake unit.** A saline unit covers 60%, a fresh unit at 95% covers 40%. The class is Saline, which is a fair statement about the larger part. The stage is whatever the file holds. If that is 0 it reads as "no extraction", the best possible value, where no stage was assessed.

### Area and share (steps 2 and 3)

Supplied area 900 ha, calculated 1,000 ha, fully inside one unit: share = 1,000 / 900 = 111%. In reverse, supplied 1,100 ha: 91%, though it is wholly covered. Both areas in a share should come from the same geometry.

### Copying (step 4)

- Ten MWSs in a unit extracting 0.2417 bcm each show 0.2417. Adding the column gives 2.417, ten times the truth. Tehsil totals are an obvious use of a workbook.
- For one MWS of 1,000 ha, 0.2417 bcm is a depth of 24.17 m of water in a year. This is plainly impossible, which shows how the row misleads if read as the MWS's own.
- Scaling by area, for a unit of 100,000 ha, gives 0.002417 bcm (241.7 mm). That is a reasonable depth but assumes extraction is uniform, which it is not (canal command, hard rock, towns). I would keep the unit's figures and label them. If a local estimate is wanted, it should be a separate, named column.
- Stage, being a ratio, survives copying better than volumes, but is still the unit's average.
- **Copied class and stage may disagree**, through an error in the file or the older method. Example: stage 104, class "Safe". The description passes it on silently. I agree with not overwriting an official class, but a disagreement should be flagged.

### Missing values (step 5)

- -9999 as a stage: the mean of 60, 80 and -9999 is -3,286. A map ramp or a "less than 70" filter treats it as very safe. The workbook also uses blanks for absent years, so it has two marks for "no number".
- "No Data" is used both for no unit found and for a unit whose class is missing. In the second case the stage may be good. The workbook has no share column to tell them apart, though the other figures often will.
- Whether 0 in a source file is a real zero or an unassessed value is not addressed.

### A year with no units (step 1)

One year's file has a gap over the tehsil. The run stops, so the user loses the other seven years as well. Yet if a single MWS touches a unit, all the other rows are quietly "No Data". The treatment is much harsher for a slightly larger gap. I would report the year as unavailable, visibly, and go on. A file that is missing or unreadable should still be an error.

### Joining years (step 6)

- MWS found in 2011 with 1,000 ha and in 2020, after redrawing, with 800 ha. The row shows 1,000 ha for both. The identifier may no longer mean the same place. The MWSs should be one fixed set for all years; then absence cannot arise.
- An identifier that occurs twice in each of two years gives 2 x 2 = 4 rows after a join. Duplicates should be reported, not joined.

### Trend across years

An MWS split 55/45 between A and B stays with A in 2017 at 65%. In 2020 A's boundary is redrawn and B wins at 120%. The row reads as a rise of 55 points. No water use has changed. Without the unit's name nobody can see this. The columns side by side invite exactly this comparison. The change of method has the same effect for every unit.

### Rounding (step 7)

- 0.01 bcm is 10 million cubic metres. Domestic use of 0.004 bcm becomes 0.00, which reads as none. 0.0254 becomes 0.03, an error of 18%. Four decimals would suit volumes.
- Stage 70.004 is Semi-Critical and is shown as 70.00, which the stated limits call Safe. This is rare. Classes should be read from the unrounded stage; a note is enough.
- Share 0.004% is shown as 0.00 beside real figures.

## Outputs

- The unit's name, code, district and state are not listed in either output. This is the one addition that would let a user check a row against the published report.
- Share and overlap are only on the map layers. A workbook user cannot see a weak match.
- The dictionary lists fixed years. If a year is dropped or added, columns and dictionary must still agree; columns should be headed by year.

## What I agree with

- Taking a unit's stage and class together from one unit, not mixing them.
- Copying the official stage and class, not recalculating.
- An equal-area projection for area. The overlap should use the same projection; the description does not quite say so.
- Keeping an MWS that has data in only some years.
- A unit that only touches the boundary has zero overlap and gives no figures.

## Smaller points, not in DECISIONS.md

- Units of volume should be confirmed for each file; check that extraction / availability reproduces the stage.
- An MWS with zero or invalid area gives no share; report it.
- Whether identifiers sort as numbers or text is of little consequence.
- The assessment year is not the publication year; the dictionary should say which it lists.

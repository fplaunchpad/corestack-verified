# Review of the groundwater figures

## Verdict

The basic choice, copying the official figures of the assessment area that covers most of the micro-watershed, is defensible. I would not sign off the outputs as presented. A workbook reader sees block totals that look like micro-watershed amounts, cannot see how good the match was or which block was used, and meets -9999 among real numbers.

I had only the description. Remarks on how the national assessments were made are from general knowledge and need checking against the sources.

## Inputs

- **Area is optional.** A supplied area may not agree with the boundary. The overlap always comes from the boundary, so the two should not be mixed in one ratio. A supplied area of zero or less should count as not supplied.
- **Identifier.** Uniqueness is not stated. If an identifier occurs twice in two yearly tables, joining gives four rows. I would combine pieces of the same micro-watershed before the overlay, and stop if duplicates remain. Identifiers must be treated as text and never rounded: 12.341 and 12.342 would both become 12.34.
- **Units.** The bcm unit is assumed for every year. Groundwater reports also use hectare-metres (1 bcm = 100,000 ha m). Confirm each file's unit.
- **Availability** is not defined. See the arithmetic below.
- **Classes.** The bands leave no gaps: 70 is Safe, 90 Semi-Critical, 100 Critical. Saline, Lake and Hilly Area do not depend on stage. An unexpected or differently spelt class should be reported, not passed through silently.
- **Year.** Say whether the label is the assessment year or the period the data describe. I would keep the assessment year and say so. The years are unevenly spaced (2011, 2013, 2017, 2020, 2022 to 2025); gaps should not be filled in.

## Steps

**1. Years.** A tehsil lying outside one year's map stops the run, but a single micro-watershed outside it just gets "No Data". The same situation deserves the same treatment. A missing or broken file is different and should stop the run.

**2. Area.** An equal-area projection is right. Overlaps must be measured in the same one; the description does not say so.

**3. Choice.** Cases tried, for a 1,000 ha micro-watershed:

| Overlaps (ha) | Result now | Comment |
|---|---|---|
| A 1,000 | A, 100% | Right |
| A 510 Safe, B 490 Over-Exploited | A, 51%, Safe | B leaves no trace |
| A 350 Safe, B 330 and C 320 both Critical | A, 35%, Safe | 65% of the land is Critical |
| A 10, the rest unmapped | A, 1% | Too little evidence |
| A 500, B 500 | Not stated | Needs a fixed rule |
| A in pieces of 300 and 300, B 400 | Not stated | A should win with 60% |
| Boundary touches A only | Overlap 0 | Should be "No Data" |

- In the third case I would still choose A but flag it. Choosing the class that covers most land would leave no single source for the stage and bcm figures.
- The coverage test should use the total over all areas. The third case is fully covered although A has only 35%. The 50% limit is a judgement.
- For a tie I would take the higher stage, as the cautious choice, then the lowest area code, and flag it. The result must not depend on the order of the file.
- Overlapping assessment areas in a source map could make total coverage exceed 100%. This should be reported.
- Supplied area 900 ha and overlap 950 ha gives 950 / 900 = 105.6%.

**4. Copying.** Take area A's extraction of 0.2417 bcm, which is 241.7 million cubic metres. Spread over the example's 1,000 ha (10 million square metres), that is a depth of 24 metres of water in a year, so it plainly cannot be the micro-watershed's own. If 30 micro-watersheds take A's figures, adding the column gives 7.25 bcm, 30 times the truth.

I would not scale by land area as the default: recharge and pumping are uneven within a block. A scaled figure, if wanted, should be a separate, clearly labelled estimate. Stage and class are likewise block averages, not measurements of the micro-watershed.

Stage and class can disagree in the source, through error or because a past method used more than stage. Copying is right; silence about a conflict is not.

**5. Missing values.** One micro-watershed at 60 and one missing average (60 - 9999) / 2 = -4969.5. "Stage below 70" would also select every missing one as if safe. A true zero must stay zero. An overlap of 0 when nothing overlaps is a real zero and is right. If only some figures are missing, the others should stay.

Four situations now blur together: outside the map, class not reported, a class with no assessment (such as a lake), and absent from that year's table.

**6. Joining.** Step 5 gives every micro-watershed a record each year, so a blank should arise only if the set of micro-watersheds differs between years. Three different signs (-9999, "No Data", blank) then need explaining. I would use one current set for all years.

"Area comes from the earliest year" does not say what happens to a micro-watershed first found later. It should be the earliest year in which it is present, never blank. If its boundary changed, one area cannot match all the yearly shares: 1,000 ha in 2011 and 800 ha in 2020 would make a full 800 ha overlap look like 80%. Using one set of boundaries removes the problem.

A block changing from A (65%, Safe) in 2020 to a newly drawn B (95%, Critical) in 2022 looks like a 30-point deterioration. The reader needs the block's name to see otherwise. A change of assessment method can have the same effect.

**7. Rounding.** Two decimals suit stage, share and hectares. For bcm the step is 10 million cubic metres, too coarse for small uses: 0.0254 becomes 0.03 and 0.004 becomes 0.00. A stage of 70.004, Semi-Critical, shows as 70.00, which the bands call Safe. Any class check must therefore use the unrounded stage. Rounding should come last.

## Outputs

- The workbook omits the overlap and share that the map has. The share matters most there, where there is no map to look at.
- Neither output names the chosen assessment area.
- The heading should say "figures of the assessment area containing most of this micro-watershed".
- The year columns should follow the data dictionary's list. A listed year that was not processed should be visibly marked, not quietly missing.

## The worked example, checked

- Share: 620 / 1,000 = 62%. Correct.
- Irrigation plus domestic and industrial: 0.2163 + 0.0254 = 0.2417. Correct.
- Recharge minus natural discharge: 0.4140 - 0.0414 = 0.3726, equal to availability. So here availability means the extractable resource, not what is left for future use (at most 0.3726 - 0.2417 = 0.1309).
- Stage: 0.2417 / 0.3726 = 64.868%, against 64.869 shown. The difference is within the rounding of the bcm inputs. The class, Safe, is right.
- From the rounded row: 0.22 + 0.03 = 0.25, not 0.24. A careful reader would suspect an error.
- The example does not say what B's class is, and does not show that the share is lost in the workbook.

The same three relations (parts add to the total, recharge less discharge gives availability, total over availability gives stage) are useful checks on every source record. Failures should be flagged and not corrected.

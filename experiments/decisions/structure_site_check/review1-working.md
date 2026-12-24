# Review working

Statements about field practice are from general knowledge, not checked against a source. They are marked "practice".

## 1. Inputs

- **Coordinates.** Only missing or non-numeric values are caught. Swapped latitude and longitude, or a point outside the maps, gives four missing measures, all read as 0. The user sees "Not Recommended" with invented reasons, not "no data here". I would return a message.
- **Land cover class.** A supplied class replaces the worked-out class with no comparison. The outputs list only the supplied class, so when none is supplied the reader may not see which class decided the result. How the class is worked out (year, radius, method by structure) is not described, and I cannot review it.
- **Elevation.** SRTM cells are about 30 m. A 30 m circle holds only a few cells, and the elevation error is several metres, so slopes near 1% or 3% are uncertain. Ranges starting at 1% or 3% are at the limit of the data.

## 2. Measures

- **Slope.** Converting each cell and then averaging is sound. Cells of 0 and 20 degrees give (0 + 36.40)/2 = 18.20%; converting the mean angle would give 17.63%. The order matters little but is properly stated. For a check dam the useful slope is along the stream bed. The mean around the point includes the banks: a bed at 2% between banks at 30% can average above 15% and fail a good narrow site.
- **Catchment area.** Taking the largest nearby value makes sense for a structure in a channel, because it corrects a slightly misplaced point. It does not for a pond or trench beside a channel. A pond draining 1.5 ha with a stream cell of 80 ha 25 m away is judged on 80 ha and fails.
- **Stream order.** Read at the exact point, while catchment uses a 30 m search. If the order layer has values only on stream cells (the description does not say), a point off the line gets 0, which is in no list, so it fails.
- **Distance.** No line within 10,000 m gives a missing value, then 0, then "10 m or less". The furthest sites are described as the closest. The verdict is right under the present ranges, but the reason is the opposite of the truth.

## 3. Missing values taken as 0

| Missing measure | check_dam | farm_pond | 30_40 | boulder | cct |
|---|---|---|---|---|---|
| Slope | accepted | accepted | not accepted | not accepted | not accepted |
| Catchment | not accepted | not accepted | not accepted | not accepted | not accepted |
| Order | not accepted | not accepted | not accepted | not accepted | not accepted |
| Distance | not accepted | not accepted | not accepted | not accepted | not accepted |

So a check dam or farm pond with no slope data can be "Recommended" with slope "accepted". Elsewhere a gap in the map becomes a reason to reject. Neither is honest.

## 4. Small examples

1. **Check dam on its stream.** Slope 4%, 30 ha, order 2, distance 0 m, Croplands. Everything passes except distance: "Not Recommended". A check dam is built across the stream, so this is the ideal position. The table itself says 0 to 60 is accepted.
2. **Same dam moved 45 m away.** Distance passes. But 45 m is beyond the 30 m catchment search, so the catchment probably describes the hillside, and stream order may be 0. The three rules pull against each other. Only a narrow strip, more than 10 m from the line but still in or beside a stream cell, can pass.
3. **Farm pond.** Slope 2%, 1.5 ha, order 1, distance 50 m, Croplands. Fails because order 1 is in no list. A place with order 2 or more normally drains much more than 2 ha, so passing both rules is almost impossible with commonly used channel thresholds. Order 1, the least risky stream, fails while order 6, a river, passes.
4. **Contour trenches on a barren hillside.** Slope 8%, 4 ha, 300 m from any stream. Fails for distance and possibly order. Trenches treat hillsides above the streams, so distance is a reason in favour.
5. **Contour trenches at 18% slope.** Fails. In practice trenches are mostly used on steeper non-arable land, roughly 10 to 25% or more, with bunds on gentle land. The range 1 to 10 looks like a bund range.
6. **Loose boulder structure at 8% slope.** In both 1 to 10 and 6 to 20. Accepted is tried first, so it is accepted, and partial really means above 10 to 20. One of the two ends is probably a mistake. At 0.5% it is not accepted, although the not-accepted column says only ">20".
7. **"Built up" (no hyphen), other measures good.** Not in any list, so not evaluated, so "Recommended" on built-up land. "Water" and a failed land cover lookup behave the same.
8. **30-40 model on "Croplands".** Not in any list for this structure, although every single and double cropping class is accepted. Not evaluated, and still "Recommended". Probably an omission.
9. **Farm pond, everything good except slope 6.01%.** Not accepted. At 6.004 it rounds to 6.00 and passes. The rounding is harmless compared with map error; I would keep it. The 10 m cut also acts on the rounded value.
10. **Four partial measures.** Check dam, 95 ha, order 6, 149 m, Barren lands: "Recommended", the same word as a site accepted on everything.
11. **Check dam, 40 ha.** In both ranges; accepted first. Clear and fine. 100 is partial, 100.01 is not accepted.
12. **Check dam, order 5.** Partial by order, but order 4 to 6 streams normally drain far more than 100 ha, so the catchment rule rejects them anyway. The partial list has little effect.
13. **Five failures.** The comment lists slope, catchment and order. The user fixes these and then learns of distance and land cover.
14. **Check dam in a forest stream.** Not accepted. Drainage treatment in forest is common, and loose boulder structures are accepted there. It may be a permission question and not a technical one. Water classes are also refused, although the best stream cell may well be mapped as seasonal water.

## 5. Worked example

100 × tan(5°) = 8.75, correct. The categories and result follow the steps. The example is physically odd: at 45 m from the line and with a 30 m search, the 55 ha would not normally come from the channel, and order 2 at the point needs explaining. The closing remark, that moving to 8 m makes the check dam unsuitable, is what a field engineer would question first.

## 6. Outputs

- "Recommended" will be read as advice to build. The check does not see rainfall or runoff, soil and foundation, existing structures nearby, land ownership, or whether another structure suits better. It is a screening.
- One failed measure rejects the site regardless of the others. That is reasonable for a screening, provided that missing data does not count as failure.
- The special 10 m rule should be shown as the reason when it decides. Otherwise the output shows value 8, rule "0 to 60 accepted" and category "not accepted".
- Both catchment extremes are reported, which is useful, but the decision should say it used the largest.

## 7. Smaller points not carried to the decisions

- The two-decimal rounding before comparison: keep.
- Shared range ends: accepted wins; keep.
- The check dam slope has no partial band, so 15.00 passes and 15.01 fails: acceptable, though a band would be kinder.
- Farm pond on "Triple cropping" refused: presumably because water is already sufficient. Plausible; the reason should be recorded.
- The check dam slope measured around the point and not along the bed: worth improving later.
- Out-of-coverage and swapped coordinates: covered by the missing-value decision.

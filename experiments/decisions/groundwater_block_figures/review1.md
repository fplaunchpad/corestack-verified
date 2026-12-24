# Decisions to confirm or change

1. **Whose water are the bcm figures?** Now: whole assessment-area totals appear on each micro-watershed's row. Keep them unscaled, but label every column "whole assessment area; do not add up". Otherwise readers take them as the micro-watershed's own and sum them, counting one block many times.

2. **Should one area represent a divided micro-watershed?** Now: the largest overlap wins and other areas are ignored. Keep this, because class is an official label that cannot be averaged. But flag cases where another substantial overlap has a different class: 51% Safe and 49% Over-Exploited reads simply "Safe".

3. **Is any overlap, however small, enough?** Now: yes; a 1% overlap gives a full set of figures. Require total coverage by all assessment areas of at least 50%; below that, report "No Data" and keep the share. A boundary sliver is not evidence about the micro-watershed.

4. **Should workbook users see the share?** Now: overlap and share are only in the map layers. Add the share for each year to the workbook. Without it, a class resting on 35% of the land looks as certain as one resting on 100%.

5. **How is a missing number shown?** Now: -9999, a number that enters averages and sorts below every real stage. Use blanks in the workbook and a declared no-data value in maps. The average of 60 and -9999 is -4969.5, which is meaningless.

6. **Should the chosen area be named?** Now: neither output identifies it. Add its name or code for each year. Boundaries are redrawn, so the choice may switch between years; users would then read a change of block as a change in groundwater, and cannot trace any figure to its source.

7. **Are the years comparable as a trend?** Now: they stand side by side without comment. To my knowledge, national assessments changed method around 2017 (GEC-1997 to GEC-2015). Confirm this, then mark the break and advise against trends across it, since a change may be methodological.

8. **What if class and stage disagree?** Now: both are copied, unchecked. Keep the published values but flag conflicts, such as stage 95 labelled "Safe". Do not reclassify: older assessments may also have used water-level trends, so the stated thresholds may not explain every published class.

9. **What does "availability" mean?** Now: undefined. The example implies recharge minus natural discharge, the annual extractable resource. Define it so and check every year's source field. It could instead mean what remains for future use, which would make stage look wrong.

10. **Should reasons for absent figures be distinguished?** Now: "No Data" covers both no overlap and a missing class in the source. Use separate reasons: "outside mapped areas" and "not reported". The first may be a boundary problem; the second is a gap in the assessment.

11. **What if a Lake, Hilly Area or Saline area is chosen?** Now: treated like any other; missing figures become -9999. Keep the class, show figures only if published, and say "not assessed" otherwise. Never borrow the runner-up's figures or imply that extraction is low.

12. **Should one uncovered year stop everything?** Now: a year with no assessment areas meeting the tehsil stops the run. Mark that year "No Data", warn, and deliver the others. Stop only if the year's file is missing or unreadable, which is a fault rather than a finding.

13. **Are two decimals enough for bcm?** Now: all numbers have two. Use four for bcm. 0.01 bcm is 10 million cubic metres; 0.0254 becomes 0.03 (18% high), 0.004 becomes zero, and the example's rounded parts give 0.25 against a total of 0.24.

14. **Which area divides the overlap?** Now: the supplied area if present, although overlap is measured from boundaries. Always use the boundary-calculated area for the share, and warn if the supplied one differs noticeably. Supplied 900 ha with overlap 950 ha gives an impossible 105.6%.

15. **Are separate pieces of one assessment area added together?** Now: unstated. Add them before choosing. If A overlaps in pieces of 300 and 300 ha and B in one of 400 ha, A covers more land, yet comparing pieces separately would choose B and understate A's share.

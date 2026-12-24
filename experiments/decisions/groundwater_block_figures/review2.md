# Decisions to confirm or change

1. **Whose volumes are these?** Whole-assessment-area bcm figures are copied unscaled into each micro-watershed's row. Keep them unscaled, but name each column "whole assessment area" and warn against summing. Otherwise ten micro-watersheds in one area appear to extract ten times its total.

2. **Is any overlap enough?** The largest overlap wins, however small. Require at least half the micro-watershed to be covered by mapped areas; otherwise report "No Data". A 3 ha sliver of 1,000 ha is probably boundary error, yet currently supplies a full set of figures.

3. **How should split micro-watersheds be represented?** One area supplies everything; others are ignored. Keep this, since class is an official label, but flag shares below a set level, say 75%. At 51/49, Safe could hide an almost equal Over-Exploited part.

4. **Should the workbook show match quality?** Overlap and share appear only on map layers. Add the share for every year to the workbook, because its users otherwise cannot distinguish a 100% match from a 30% one.

5. **Should the chosen assessment area be identified?** Neither output lists its name or code. Add both for each year, so that users can check the published source and see which micro-watersheds share the same figures.

6. **May years be compared as a trend?** Years sit side by side without caution. Flag changes of chosen area or boundary, and mark assessment-method changes (I recall one between 2013 and 2017). Otherwise reassignment or a new method looks like changed groundwater use.

7. **How should missing numbers appear?** They are -9999, while absent years are blank. Use blanks in the workbook and true no-data on maps. Averages, filters and colour scales would treat -9999 as a real, very low stage.

8. **What stage should Saline, Lake and Hilly areas show?** Whatever the source holds is copied. Where no stage was assessed, show "not assessed", never 0, because zero reads as no extraction and the safest condition.

9. **What if stage and class disagree?** Both are copied without checking. Keep the official values but flag disagreements with that year's published criteria. A 104% area marked Safe needs investigation, though older assessments may legitimately have used additional criteria such as water-level trends.

10. **What precisely is "availability"?** It is undefined. Define it as annual extractable resource, recharge minus natural discharge, as the example implies, and confirm this for every year. "Availability for future use" is a different, smaller quantity and would contradict the stage.

11. **How precise should volumes be?** All numbers are rounded to 2 decimals. Use at least 4 for bcm: 0.01 bcm is 10 million cubic metres, so domestic use of 0.004 becomes zero, and the example's rounded components do not add up.

12. **What if one year has no assessment areas here?** The whole run stops. Mark that year "No Data", report it prominently, and produce the others. One coverage gap should not withhold good years; an unreadable or missing file should still stop the run.

13. **Is overlap totalled by assessment area or by polygon?** The description does not say. Total all pieces of the same area before choosing. Otherwise an area with two 300 ha pieces loses to one with a single 400 ha piece.

14. **Which micro-watershed area is the share's denominator?** The supplied area is used where present, but overlap is calculated from boundaries. Calculate both from the same boundaries and projection. A supplied 900 ha against a calculated 1,000 ha gives 111%.

15. **What if micro-watershed boundaries differ between years?** Rows join on identifier and show the earliest area. Use one current boundary set for every year. Otherwise one identifier may describe different land, and the displayed area may not match later figures.

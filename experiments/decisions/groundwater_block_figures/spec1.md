# Decisions to confirm

1. **What do the bcm figures on a micro-watershed mean?** At present: whole-area totals, unscaled and not said to be so. Keep them unscaled, but name the assessment area beside them and label them as its totals. Otherwise users will add them across micro-watersheds and count the same water many times.

2. **How much overlap justifies using an area's figures?** At present: any overlap, even 1%. Require more than half of the micro-watershed; otherwise show the area and share but no figures. A sliver says little about the place, and a majority also rules out ties.

3. **Should workbook users see the share?** At present only the map layers carry it. Add the share to each year's columns. Without it, a 51% match and a 100% match look the same in the workbook.

4. **How many decimals should volumes have?** At present 2 decimals of bcm, so steps of 10 million cubic metres. Use 4. The example's 0.0254 becomes 0.03, 18% too high, its parts no longer add up, and volumes below 0.005 show as zero.

5. **How is a missing figure shown?** At present as -9999, or blank when the micro-watershed is absent that year. Leave every missing figure blank, on maps too. A number like -9999 enters averages, charts and colour scales unnoticed.

6. **What if the published class, stage and volumes disagree?** At present they are copied unchecked. Still copy them, since they are the official figures, but report each disagreement for review. Older classes may also have used water-level trends, so a mismatch is not always an error.

7. **Should one area represent a micro-watershed that spans several?** At present the largest overlap supplies everything. Keep this. An area-weighted stage would be a figure nobody published and could contradict the class. The cost is that a 48% neighbour is ignored, which the share reveals.

8. **Is a stage shown for Saline, Lake and Hilly Area?** At present any stage in the source is copied. Leave it blank for these classes. They are not defined by a stage, and a 0 there would read as safe.

9. **Can the years be compared?** At present they sit side by side without comment. Mark 2011 and 2013 as using the 1997 assessment method and 2017 onwards the 2015 method. Otherwise a change of method or boundaries can look like a change in groundwater.

10. **What if one year has no matching assessment areas?** At present the run stops, so every year is lost. Continue, give that year as "No Data", and report it prominently. One gap in the national maps should not withhold the other years, but it may signal a faulty file.

11. **Which area divides the overlap?** At present the supplied area where there is one. Always use the area calculated from the boundary. The overlap is measured from that boundary, so a different supplied area could give a wrong share, even above 100%.

12. **What area is shown for a micro-watershed missing from the earliest year?** At present "the earliest year" supplies it, which could leave a blank. Use the earliest year in which that micro-watershed appears, so every row has an area.

13. **What is "availability"?** At present it is undefined, though the example equals recharge less natural discharge. Define it as the annual extractable resource, the divisor of stage. Assessments also publish availability for future use, a different quantity. Confirm the source column in every year.

14. **How is an assessment area mapped as several polygons compared?** At present unstated; polygons might compete separately. Add the overlaps of all its polygons first. Otherwise an area covering 60% in two pieces could lose to one covering 40% in one piece.

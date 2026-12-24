# Decisions to confirm

`Calc.lean` specifies the recommendations below as `Policy.adopted`. `Policy.described` follows the description on decisions 1 to 5, and reproduces its worked example.

1. **Can a small overlap decide a micro-watershed's figures?** At present the largest overlap wins, even at 1%. I would give figures only when one area covers more than half, and otherwise "No Data" with the overlap and share. A sliver says little about the micro-watershed.

2. **Whose volumes are the bcm figures?** At present they are the whole assessment area's, repeated on every micro-watershed. I would keep them unscaled but publish the source area's name beside them. Otherwise readers will take them as local volumes, or sum them and count one area many times.

3. **How should a missing number appear in the workbook?** At present it is -9999, which would corrupt any average or sum. I would leave the cell blank, with class "No Data", and keep -9999 only as the map layer's no-data value.

4. **How many decimals should bcm figures have?** At present 2, so one step is 10 million cubic metres. The example's 0.0254 becomes 0.03, and 0.22 + 0.03 no longer gives 0.24. I would use 4 decimals, as in the example's source figures.

5. **Should workbook readers see the share?** At present only the map layers carry it. I would add it to each year's columns, after the eight described. Without it, a reader cannot tell a 51% match from a 100% one, or see why a figure is missing.

6. **Are classes comparable across years?** At present one set of stage ranges is given for all years. As I recall, the 2011 and 2013 assessments also used water-level trends. I would copy the official class, and compare it with the stage only from 2017 onwards.

7. **What does "availability" mean?** The description does not define it. I take it as the annual extractable resource, recharge less natural discharge, which fits the example and its stage. The assessments also publish availability for future use, a different figure. The source column should be confirmed.

8. **What if the source contradicts itself?** At present stage and class are copied without checks. I would still copy the official figures, but report areas whose class, stage, total extraction or availability disagrees with their other figures. Recalculating silently would depart from the published assessment.

9. **Should one year without assessment areas stop everything?** At present the run stops with an error. I would report that year as failed, leave its columns blank and publish the others. It should not become "No Data", because a wrong or missing map is the likelier cause.

10. **Which area is the share divided by?** At present it is the supplied area, if there is one. I would always use the area measured from the boundary, as the overlap is. A supplied area that differs could give shares above 100%. The supplied area would still be published.

11. **How is an assessment area drawn as several polygons treated?** The description does not say. I would add its pieces' overlaps before comparing areas. Otherwise an area covering 60% in two halves loses to one covering 40%.

12. **Which year gives the workbook area when the earliest lacks the micro-watershed?** "The earliest year" could mean the first year of all, leaving a blank. I take it as the first year in which that micro-watershed appears, so every row has an area.

13. **What if an identifier occurs twice in a year?** The description does not say. Joining on it would multiply rows or mix two micro-watersheds. I would treat a repeated micro-watershed or assessment-area identifier as an error for that year.

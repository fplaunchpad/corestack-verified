# Decisions to confirm

1. **Is a missing value zero?** At present an empty cell, absent micro-watershed or absent column gives 0, which reads as "no rain" or "no crops" outside surface water. It should be shown as "-": the report must not state a measurement that nobody made.

2. **Must all figures describe the same year?** At present each quantity takes its own latest column, so one table, or even one sum, can mix years. Use the latest year common to all quantities that have data; otherwise rainfall and cropping are not comparable.

3. **Is surface water in hectares or per cent?** The column names and table heading say hectares; the data dictionary says percentage of water availability. I assume hectares, as the names say. The data producer must confirm; if they are percentages, the heading is wrong.

4. **What is a cropped area when one of its classes is missing?** At present the missing class counts as 0 and the sum is shown. The sum should be "-": otherwise it understates the area with no sign that it is incomplete.

5. **How is a surface water figure of zero shown?** At present as "-", the same as an unreadable sheet. A measured zero should be 0.0, as in the other columns: a season without surface water is an important finding, not a gap.

6. **May the latest year be unfinished?** At present the latest column is used whatever the date. Use only agricultural years that have ended (30 June); before that, rabi and zaid figures would be partial but look low.

7. **What do the surface water rows mean?** The dictionary makes "rabi" water present in kharif and rabi, and "zaid" water present in all three. I keep that meaning and flag figures that increase from kharif to zaid, which it rules out. The row labels should explain it.

8. **Should the table show its year?** At present it does not. It should: the figures describe one particular year, the workbook changes over time, and a saved PDF cannot otherwise be interpreted.

9. **Does a single crop outside kharif belong to rabi?** At present all of it is counted in rabi, though some may be grown in zaid. I keep this, since the data do not separate them, but the report should state it as an assumption.

10. **Which seasons do double-cropped areas occupy?** At present always kharif and rabi. I keep this as the usual pattern, but kharif-zaid and rabi-zaid pairs would be misplaced, understating zaid. Confirm against how the cropping classes were mapped.

11. **Do annual and perennial crops count in every season?** At present they share a class with triple cropping and count in all three. I keep this because they occupy the land all year. Zaid "cropping" may then be mostly plantations or sugarcane, which a note should say.

12. **What if a micro-watershed has several rows?** At present the first is used. If the rows agree, use the value; if they disagree, show "-". The order of rows gives no reason to prefer one, and a disagreement signals a data error.

13. **What about negative or non-numeric values?** The description has no rule for negatives, so they would be shown or added. Areas and depths cannot be negative, so such a cell (often a no-data code such as -9999) should count as missing.

14. **Which months are the seasons?** The description does not say. I assume July-October, November-February and March-June in all three sheets. If the sheets use different calendars, the rows of the table are not comparable.

15. **How is a small positive value shown?** At present a surface water value below 0.005 ha becomes "-", and other quantities show 0.0. I show 0.0 throughout: the value is known and is zero at the table's precision.

# Decisions to confirm or change

1. **Is surface water in hectares or percent?** At present: shown as hectares, though the data dictionary says percentage. Should: confirm with the data producer and correct the heading or convert. Until then, withhold the column, because 60 % read as 60 ha is seriously wrong.

2. **What do the rabi and zaid surface water columns measure?** At present: shown as single-season values, though the dictionary says "kharif and rabi" and "kharif, rabi and zaid". Should: confirm whether they mean water persisting through those seasons or a running total, then label or convert accordingly.

3. **What is shown when a value is missing?** At present: an empty cell, absent row or absent column becomes 0. Should: show "-", because "no data" is not "no rain" or "no crops". Treat empty as zero only if the producer confirms it.

4. **How is a measured zero of surface water shown?** At present: "-", the same mark as an unreadable sheet. Should: show 0.0, as in other columns. A dry season is a key finding, and the reader must be able to tell it from missing data.

5. **Must all figures describe the same year?** At present: each quantity takes its own latest year, so one sum or row can mix years. Should: use the latest year available for all quantities, because readers compare rainfall, water and crops across the table.

6. **Is the year shown to the reader?** At present: the table omits it. Should: state the agricultural year in the title or a note. A saved PDF cannot otherwise be dated or compared with another report.

7. **May an unfinished year be used?** At present: the latest column is used, whether or not its year is over. Should: use the latest complete agricultural year. Partial rabi or zaid totals would look like a real shortage.

8. **What if one part of a cropping sum is missing?** At present: it counts as 0, and the smaller sum appears as the total. Should: show "-" for each season that needs that part, because an understated area is indistinguishable from a true one.

9. **In which seasons does double-cropped land count?** At present: always kharif and rabi. Should: keep this as the usual pattern, but confirm that the source means it and note the assumption. Rabi-zaid land would inflate kharif and be missing from zaid.

10. **In which season does land cropped once outside kharif count?** At present: always rabi. Should: keep rabi if the source confirms that zaid-only crops are negligible. Otherwise split it at source, or label it "rabi or zaid", because summer crops are misplaced.

11. **Do annual and perennial crops count in every season?** At present: yes, together with triple-cropped land. Should: keep this, but say that the column means land under crop, not land sown. Otherwise orchards or sugarcane in zaid will be read as summer sowing.

12. **Which months form each season?** At present: not stated. Should: state the months and confirm that all three sheets use the same ones, for example July-October, November-February and March-June. Otherwise a row compares rainfall and crops from different periods.

13. **Does the table show one year or typical conditions?** At present: only the latest year. Should: keep it, labelled as one year, and preferably add a multi-year average for rainfall and water. One drought or wet year can mislead someone planning works.

14. **What if a micro-watershed has several rows?** At present: the first is used silently. Should: accept identical rows, but show "-" and report the fault if they differ. The first row has no better claim to be right, and may cover only part of the area.

15. **What happens to impossible values?** At present: no check is described, so negative rainfall or a cropped area larger than the micro-watershed would be shown. Should: show "-" and report them, because a reader cannot recognise a faulty source value.

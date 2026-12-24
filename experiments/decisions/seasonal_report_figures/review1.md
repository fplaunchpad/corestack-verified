# Decisions to confirm or change

1. **Are surface water values hectares or percentages?** At present they are shown as hectares, though the data dictionary says percentages. Confirm with the data producer; if percentages, multiply by total water-body area. Otherwise 60% appears as 60 ha.

2. **Are the surface water classes nested or exclusive?** At present each is shown unchanged as one season's figure. That is right only if "kharif" includes water lasting longer. If the classes are exclusive, add them: kharif = all three, rabi = last two.

3. **What should missing data show?** At present an empty cell, row or column becomes 0, so absent rainfall data reads as no rain. Show "-": unknown is not zero.

4. **How should a measured zero of surface water appear?** At present as "-", the same as an unreadable sheet. Show 0.0: a pond that dries up in zaid is a finding, and "-" should mean only "no data".

5. **Must all figures come from the same year?** At present each quantity uses its own latest year, so one sum or table can mix years. Use the latest year available for every quantity; seasons and columns are read together.

6. **May an incomplete year be used?** At present the latest column is taken whether or not the year has finished. Use only complete agricultural years; otherwise later seasons look falsely dry or uncropped.

7. **Should the reader be told the year?** At present the table does not show it. Print the agricultural year with the table: a saved PDF cannot be interpreted or compared without it.

8. **What if one part of a cropping sum is missing?** At present it counts as 0 and the sum looks complete. Show "-" for every season using that part, because an unmarked undercount misleads.

9. **Which season gets land cropped once outside kharif?** At present all goes to rabi, although it may include summer crops. Keep rabi if the data producer confirms that it dominates, and state the assumption under the table.

10. **Which seasons does double-cropped land occupy?** At present always kharif and rabi. Keep this as the usual pattern, but state it: kharif-zaid or rabi-zaid land is otherwise misplaced, and zaid area understated.

11. **Do annual and perennial crops count in every season?** At present yes, through the triple class. Keep it, since they occupy the land all year, but describe the figure as area under crops, not area sown that season.

12. **What if a micro-watershed has several rows?** At present the first is used silently. Accept identical rows; if they differ, show "-" and report the fault, because row order gives no reason to prefer one.

13. **Which months form each season?** At present this is not stated. Fix one set of dates for all three sheets and print it; moving June between zaid and kharif changes rainfall greatly.

14. **Does the table describe a typical year or the latest one?** At present only the latest, without comment. Keep the latest but say so, preferably beside a multi-year average, because one drought or flood year can mislead planning.

15. **Do hectares cover the whole micro-watershed?** At present one tehsil's workbook is read; whether it holds only that tehsil's part is unstated. Report the whole watershed, or label the figure as partial, since readers will assume the whole.

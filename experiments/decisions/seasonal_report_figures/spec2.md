# Decisions to confirm

1. **Are the surface water values hectares or percentages?** At present: headed ha, though the dictionary says percentage. Proposed: resolve it with the data producer. Print only values known to be hectares, and withhold percentages, because the inputs hold no base area to convert them.

2. **What should a missing value become?** At present: an empty cell, missing row or missing column gives 0. Proposed: show "-" with the reason. "No data" read as "no crop" or "no rain" can misdirect planning.

3. **Must all figures be from one year?** At present: each quantity uses its own latest column, so a table, or even one cropping sum, can mix years. Proposed: use the latest year that all readable sheets cover, since readers compare across the row.

4. **How should zero surface water be shown?** At present: "-", the same as an unreadable sheet. Proposed: 0.0. A dry season is an important finding and must differ from missing data.

5. **Do the surface water seasons nest?** At present: values are copied; the dictionary suggests kharif, kharif-and-rabi, and all three. Proposed: read each as water present in that season, a subset of the previous one. Withhold values that increase, since they contradict this reading.

6. **Should the table state its year?** At present: it does not. Proposed: show it, for example 2024-2025. Rainfall and cropping vary greatly by year, and a saved PDF outlives the data.

7. **In which season is "single non-kharif" land cropped?** At present: all in rabi. Proposed: keep, with a footnote. The class also admits a zaid-only crop, so rabi may be overstated and zaid understated; the data cannot separate them.

8. **In which seasons is double-cropped land cropped?** At present: kharif and rabi. Proposed: keep, with a footnote. Kharif-zaid and rabi-zaid pairs exist, for example with irrigated summer crops, and are miscounted; separating them needs another input class.

9. **Do annual and perennial crops count in every season?** At present: yes, together with triple cropping. Proposed: keep, because the land is occupied all year. Say so beside the zaid figure, which readers may otherwise take as irrigated summer crops.

10. **May an incomplete latest year be used?** At present: yes, for whichever quantities have it. Proposed: skip a year lacking columns the sheet has in other years. A column filled before its season ended cannot be detected here; the producer should confirm completeness.

11. **What if a cropping sum lacks one class?** At present: the class counts as 0 and the sum is shown. Proposed: withhold the sum. A partial sum looks complete but understates the cropped area.

12. **What if a micro-watershed has several rows?** At present: the first is used. Proposed: accept rows that agree and withhold the figure if they differ. Row order carries no meaning, so picking the first is arbitrary.

13. **What should happen to negative values?** At present: they are shown or added like any other. Proposed: withhold them. No area, rainfall, ET or runoff here can be negative; such values are usually no-data codes or errors.

14. **Do the hydrology and cropping seasons span the same months?** At present: assumed, not stated. Proposed: confirm one calendar for all sheets and print it. Otherwise a row compares crops with rain from different months. The specification assumes that they match.

15. **How should a positive amount below 0.005 be shown?** At present: "-" for water, 0.0 elsewhere. Proposed: "<0.01", so that a displayed zero always means exactly zero.

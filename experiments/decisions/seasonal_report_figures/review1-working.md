# Review: seasonal water availability and cropping area

Verdict: do not sign off yet. The arithmetic of the worked example is right, but two things can make figures wrong for every micro-watershed (the unit and the season meaning of surface water), and missing data is presented as a measured zero.

This review uses only the description. I have not seen the workbook, the data dictionary or the code. Points marked "to check" need them.

## Inputs

**Location.** The identifiers pick a tehsil workbook and a micro-watershed. A watershed can cross a tehsil boundary. If the workbook holds only the part inside the tehsil, the hectares are for that part, while the reader takes them for the whole. Depths in mm are less affected. To check.

**Cropping (ha).** The four classes look mutually exclusive: once in kharif, once outside kharif, twice, triple/annual/perennial. If so, each hectare enters a season at most once and the three sums are sound in form. Three assumptions remain:

- "Once outside kharif" is all put in rabi. The class as named also includes a single summer crop.
- "Twice" is put in kharif and rabi. Kharif + zaid and rabi + zaid are also possible.
- "Triple" includes annual and perennial crops. An orchard or sugarcane occupies land in zaid, so counting it is right for "area under crop", but wrong for "area sown in this season" or "a third crop was grown".

**Surface water.** Two separate problems.

- *Unit.* Column names say hectares, the dictionary says percentage. Both cannot be right. With 40 ha of water bodies, a value of 60 means 60 ha (impossible) or 60%, which is 24 ha. The table would print "60" under "ha". Quick check: see whether the kharif value can exceed 100, and whether it exceeds the total water-body area.
- *Season meaning.* The dictionary describes "kharif", "kharif and rabi", "kharif, rabi and zaid". These are durations, not seasons. They can be read as nested (the first contains the second, which contains the third) or as exclusive classes (water in kharif only; in kharif and rabi only; in all three). See the example below.

"Availability" also suggests a volume; what is measured is an extent of water. No depth is known, so hectares cannot be read as a quantity of water.

**Hydrology (mm).** Depths over the micro-watershed for each season. They are ready to display. ET is for all land in the watershed, not only for crops; a reader who sees it beside cropped area may think otherwise.

**Season dates.** Not stated. Rainfall depends on them heavily: June rain falls in zaid if kharif starts on 1 July, and in kharif if it starts on 1 June. All three sheets must use the same dates. To check.

## Steps

**1. Latest year.** It is chosen "for each quantity". Suppose double cropping has a 2024-2025 column but triple stops at 2023-2024. Kharif cropped area then adds two different years, and nobody is told. The same can happen between sheets: 2024-2025 rainfall beside 2023-2024 cropping. The latest year may also be unfinished: with data to December, zaid shows 0 mm of ET, which is really "not yet". Finally, one year may be a drought or a flood, so it should not be read as typical.

**2. Reading the value.** Four unlike cases become 0: a measured zero, an empty cell, no row, and no column. Only the first is a zero. Taking the first of several rows hides a data fault: if the rows agree, it is harmless; if they are parts of the watershed, hectares should be added; if they conflict, neither is trustworthy.

**3. Sums.** See the cropping remarks. An empty component is counted as 0, so the sum is an undercount that looks complete. The three season figures must not be added to get land area: the total is gross cropped area. A useful check: the four classes together must not exceed the watershed's area.

**5. Rounding.** Rounding after adding is right. A true 0.004 ha is shown as "-" for surface water and as 0.0 elsewhere; "<0.01" would be honest, though this rarely matters.

**6. Surface water dash.** A pond that dries up in zaid is a real and important finding, but it is shown with the same sign as "the sheet could not be read". In the other columns the reverse occurs: missing data appears as 0.0. So neither "-" nor "0.0" has one meaning across the table.

**7. Unreadable sheet.** Showing "-" and keeping the other sheets is right. But it is inconsistent with step 2: a missing sheet gives "-", a missing column in a readable sheet gives 0.0.

## Examples tried by hand

1. **Worked example.** 40.256 + 30.11 + 5.4 = 75.766, shown 75.77. 12.5 + 30.11 + 5.4 = 48.01. Zaid 5.4. All agree. In the surface water values the empty zaid cell gives "-", which is what I want, but only by accident: a measured 0 would give the same.
2. **Micro-watershed absent from the hydrology sheet.** Shown: rainfall 0.0, ET 0.0, runoff 0.0 in all seasons. A reader sees a year with no rain in kharif. Expected: "-" throughout.
3. **Empty double-crop cell.** Single kharif 40, double empty, triple 5: shown 45 ha. If double was really 30, the truth is 75. Expected: "-".
4. **Surface water 10, 6, 2 in total.** If nested: kharif 10, rabi 6, zaid 2, and showing the values unchanged is right. If exclusive: kharif 10 + 6 + 2 = 18, rabi 6 + 2 = 8, zaid 2, and the table understates kharif and rabi.
   One row with a later value larger than an earlier one (say 2, 6, 1) would rule out nesting, unless it is a data error.
5. **Only orchards, 20 ha.** Shown 20 ha in each season. Right for land under crop. Adding the column gives 60 ha for 20 ha of land.
6. **Only a summer crop, 8 ha.** It falls in "once outside kharif": shown rabi 8, zaid 0.0. The reader expects rabi 0, zaid 8. The data cannot tell; a note must say so.
7. **Two rows for one watershed, single kharif 30 and 12.** Shown 30. It could be 42, 30 or 12. The code cannot know, so it should not choose silently.
8. **Dry pond.** Surface water 3, 1, 0, all measured. Shown "-" for zaid. Expected 0.0.

## Outputs

The table does not show the year, so a saved PDF cannot be interpreted or compared later. I would put the agricultural year in the heading, and short notes on the cropping assumptions, on "-" and on surface water being an extent.

## What I would choose

- Settle the surface water unit and season meaning from the producer of the data before release. If percentages, convert to ha with the matching total water-body area; if the area is unavailable, head the column "%".
- One year for the whole table: the latest complete year that all sheets have. Print it.
- "-" always and only means "no data"; 0.0 always means a measured zero. A sum with a missing part is "-".
- Conflicting duplicate rows give "-" and are reported to the data maintainers.
- Keep the cropping sums, rounding after adding, and the independence of sheets. State the cropping assumptions under the table.

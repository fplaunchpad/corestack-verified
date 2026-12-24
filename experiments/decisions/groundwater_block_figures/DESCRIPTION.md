# Groundwater figures for each micro-watershed

**Purpose.** Each micro-watershed in a tehsil gets a set of groundwater figures for each assessment year. They appear as one map layer per year and as one sheet of the tehsil's statistics workbook, for users of the maps and the workbook. Stage of extraction is annual groundwater extraction as a ratio of the annual extractable resource.

## Inputs

- **Micro-watersheds:** boundaries, identifier and, where present, area (hectares).
- **National groundwater assessment maps** (Central Ground Water Board), one file per year. Each mapped assessment area carries its stage of extraction (percent), its class, and these figures in billion cubic metres (bcm): extraction for irrigation, extraction for domestic and industrial use, total extraction, recharge, natural discharge and availability.

The classes are Safe (up to 70%), Semi-Critical (above 70% to 90%), Critical (above 90% to 100%), Over-Exploited (above 100%), Saline, Lake and Hilly Area.

## Steps and rules

1. Each year is processed separately, using the assessment areas that meet the tehsil's micro-watersheds. If a year has none, the run stops with an error.
2. Micro-watershed areas that are not supplied are calculated from the boundaries in an equal-area projection.
3. Each micro-watershed is overlaid on the assessment areas, and the one with the largest overlap (hectares) is chosen, whatever the size of that overlap. Its share is the overlap divided by the micro-watershed's area, times 100.
4. The micro-watershed receives the chosen area's stage, class and bcm figures as they stand. The bcm figures are for the whole assessment area and are not scaled to the micro-watershed. Stage and class are copied, not recalculated.
5. With no overlap, the overlap and share are 0, the class is "No Data" and the other groundwater figures are -9999. A figure missing from the chosen area is also -9999, and a missing class is "No Data".
6. For the workbook, the yearly tables are joined on the identifier. A micro-watershed found in any year has a row, with blanks for years in which it is absent. The area comes from the earliest year.
7. Rows are sorted by identifier and numbers are rounded to 2 decimals.

## Outputs

- **Yearly map layers:** the figures above, with the overlap (hectares) and share (percent).
- **Workbook sheet:** one row per micro-watershed, starting with identifier and area (hectares). Eight columns follow for each year, oldest year first, in the order of the table below. The data dictionary lists 2011, 2013, 2017, 2020 and 2022 to 2025.

## Worked example (invented numbers)

A micro-watershed of 1,000 ha overlaps area A by 620 ha and area B by 380 ha in 2020. A is chosen, with a share of 620 / 1,000 × 100 = 62%. B's figures are not used.

| 2020 column | Area A | Workbook row |
|---|---|---|
| Stage of extraction (percent) | 64.869 | 64.87 |
| Class | Safe | Safe |
| Irrigation extraction (bcm) | 0.2163 | 0.22 |
| Domestic and industrial extraction (bcm) | 0.0254 | 0.03 |
| Total extraction (bcm) | 0.2417 | 0.24 |
| Recharge (bcm) | 0.4140 | 0.41 |
| Natural discharge (bcm) | 0.0414 | 0.04 |
| Availability (bcm) | 0.3726 | 0.37 |

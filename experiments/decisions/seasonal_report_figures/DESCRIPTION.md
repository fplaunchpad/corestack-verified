# Seasonal water availability and cropping area

**Purpose and readers.** The result fills one table in the Micro-Watershed Data Analysis Report, a web page that can be saved as PDF. A reader of the report sees, for one micro-watershed, the cropped area, surface water, rainfall, evapotranspiration (ET) and runoff in the kharif, rabi and zaid seasons.

**Inputs.** The state, district, tehsil and micro-watershed identifier select one tehsil workbook and one micro-watershed in it. Three sheets are used. Each has one column per quantity and agricultural year (the data dictionary lists 2017-2018 to 2024-2025).

- Cropping, in hectares: area cropped once in kharif; area cropped once outside kharif; area cropped twice; area under triple, annual or perennial crops ("triple" below).
- Surface water, one column per season. The column names give hectares. The data dictionary describes the values as the percentage of water availability in kharif, in kharif and rabi, and in kharif, rabi and zaid respectively.
- Hydrology, in mm: precipitation, ET and runoff, each for kharif, rabi and zaid.

**Steps and rules.**

1. For each quantity, the code takes the column with the latest year.
2. It reads that column in the row of the micro-watershed. If there is more than one such row, the first is used. The value is 0 if the cell is empty, the micro-watershed has no row in the sheet, or the sheet has no column for the quantity.
3. Cropped area is a sum of the values read:
   - kharif = single kharif + double + triple
   - rabi = single non-kharif + double + triple
   - zaid = triple
4. Surface water, rainfall, ET and runoff are the values read, with no conversion or combination.
5. Every result is rounded to two decimals; the cropping sums are rounded after adding.
6. A surface water figure that is 0 after rounding is shown as "-". A zero in the other columns is shown as 0.0.
7. If a sheet cannot be read or processed, all figures from that sheet are shown as "-", and the other sheets are still used.

**Outputs.** Fifteen figures, in three rows (kharif, rabi, zaid) and five columns: cropping area (ha), surface water availability (headed ha), rainfall (mm), ET (mm) and runoff (mm). The table does not show the year.

**Worked example** (invented numbers). The latest columns are for 2024-2025. The cropping values are single kharif 40.256 ha, single non-kharif 12.5 ha, double 30.11 ha and triple 5.4 ha.

- Kharif: 40.256 + 30.11 + 5.4 = 75.766, shown as 75.77 ha
- Rabi: 12.5 + 30.11 + 5.4 = 48.01 ha
- Zaid: 5.4 ha

The surface water values are 3.218, 1.5 and an empty cell; the table shows 3.22, 1.5 and "-". The rainfall values are 812.347, 46.2 and 0 mm; the table shows 812.35, 46.2 and 0.0.

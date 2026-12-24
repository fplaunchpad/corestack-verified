# Review of "Seasonal water availability and cropping area"

This review uses only `DESCRIPTION.md` and general knowledge. All numbers in the examples are invented. Statements about the source data that the description does not settle are marked "to confirm".

## Verdict

I would not sign it off yet. The arithmetic is simple and the worked example adds up. The problems are in what the numbers mean:

- The unit of surface water is contradictory, and its columns may not be plain seasonal values.
- Missing data becomes a zero that looks like a measurement, while a measured zero for surface water looks like missing data.
- The figures may come from different years, and the table does not name any year.

## Inputs

**Identifiers.** The micro-watershed (MWS) is looked up in one tehsil workbook. A wrong or absent identifier does not fail. It gives zeros for crops, rain, ET and runoff, and "-" for surface water. A report that says "no rain, no crops" is plausible enough to be believed in a dry place.

**Cropping.** The four classes should be disjoint: each field is in exactly one. If so, the sums do not count land twice within a season. The names hide three things:

- "Single non-kharif" is land cropped once outside kharif. That is mostly rabi, but may include a zaid-only crop.
- "Double" is two crops in the year. The usual pair is kharif and rabi, but rabi and zaid (irrigated land) or kharif and zaid are possible.
- "Triple" also includes annual and perennial crops such as sugarcane and orchards. These occupy land in all seasons, so counting them in each is right for "land under crop", but not for "land sown".

**Surface water.** The column names say hectares. The dictionary says percentages. Both cannot hold. The dictionary also says the three columns are for kharif, for "kharif and rabi", and for "kharif, rabi and zaid". There are at least two readings:

- Persistence: water present in kharif; water present in both kharif and rabi; water present in all three. Then the values cannot increase from one season to the next, and each approximates that season's water if water bodies only shrink after the monsoon. The worked example (3.218, 1.5, empty) fits this reading but does not prove it.
- Running total: each column adds a season. Then the values cannot decrease, and the rabi value is not rabi water at all.

The label "rabi" is nearly right under the first reading and wrong under the second. Under the first it still misses water present in rabi but not in kharif, such as a tank filled by a canal in winter.

**Hydrology.** Values are depths in mm over the MWS. ET is presumably from all land, not only crops (to confirm). It can exceed rainfall in rabi and zaid because crops and trees use stored soil water, groundwater and irrigation. The season must cover the same months here as in the other sheets, and the description does not list the months. The common choice is kharif July to October, rabi November to February, zaid March to June.

## Steps

**Step 1, latest year.** "For each quantity" means that every column is chosen separately. Suppose single kharif goes up to 2024-2025 but triple stops at 2023-2024. Then the kharif sum mixes two years and describes neither. In the same way, rain of 2024-2025 could stand beside crops of 2023-2024, inviting a comparison that is not valid.

The latest column may also cover an unfinished year. If the workbook was made in January 2025, 2024-2025 has a full kharif, a partial rabi and no zaid. The report would show low rabi rain and zero zaid.

One year is also a weak picture of "water availability". With kharif rain of 900, 850 and 420 mm in three years, the table shows only 420, with no sign that it was a drought. The purpose does not say whether the reader wants the current state or the typical state. The dictionary's eight years would allow either. I would keep the latest complete year, label it, and leave the average as an addition.

**Step 2, reading.** The three different cases all give 0:

| Case | What is true | Shown now (crops, hydrology) | Should be shown |
|---|---|---|---|
| Cell contains 0 | measured zero | 0.0 | 0.0 |
| Cell is empty | unknown, unless the producer writes empty for zero | 0.0 | "-" |
| No row for the MWS | unknown | 0.0 | "-" |
| No column for the quantity | unknown | 0.0 | "-" |

Duplicate rows: if an MWS has two rows, 12 ha and 7 ha, the first is shown. If the rows are repeats, that is harmless. If the MWS was split into parts, areas should be added and depths averaged by area. If they conflict, neither is trustworthy. The code cannot tell which case it is, so only identical rows are safe.

Values that cannot be right are not checked: a negative area or rainfall, text, or cropped area larger than the MWS. Runoff needs a separate check against rainfall. Runoff somewhat larger than seasonal rain is not always an error, so I would not reject it automatically.

**Step 3, sums.** The example is right: 75.766, 48.01, 5.4.

- Missing component: single kharif 40, double empty, triple 5. The table shows 45. If the true double is 30, the answer is 75. The 45 is a lower bound presented as the total.
- Zaid-only crop: single non-kharif 10, all of it summer paddy. The table shows rabi 10 and zaid 0. The truth is rabi 0 and zaid 10.
- Rabi and zaid double crop of 20 ha: the table shows kharif 20, rabi 20, zaid 0. The truth is kharif 0, rabi 20, zaid 20.
- Zaid therefore is a lower bound for zaid cropping if such land exists. The four classes cannot repair that. It needs a note, or seasonal data from the source.
- The three rows must not be added to get a cropped extent. Kharif + rabi + zaid = 129.176 ha in the example is gross cropped area, while the net area is 88.266 ha. (Check: 40.256 + 12.5 + 30.11 + 5.4 = 88.266, and 40.256 + 12.5 + 2 × 30.11 + 3 × 5.4 = 129.176.) The table does not add them, so this is only a caution.

**Step 4, no conversion.** Rain, ET and runoff in mm cannot be compared directly with surface water in hectares. 100 mm over a 500 ha MWS is 500,000 cubic metres; 3.22 ha of water has no volume without a depth. The surface water column is therefore an extent, not "availability".

**Step 5, rounding.** Rounding after adding is right. Two decimals (0.01 ha = 100 square metres, about one satellite pixel; 0.01 mm of rain) suggest more precision than such data normally has. This is a display matter and changes no conclusion.

**Step 6, zero shown as "-".** For surface water, a dry tank in zaid is important information, probably the most important in the table. It is shown with the same mark as a failed sheet in step 7. In the other direction, an MWS missing from the rainfall sheet is shown as 0.0, like a truly dry season. A value of 0.004 ha is also shown as "-", because the test is after rounding. The convention for "-" is thus the opposite of helpful in both places.

**Step 7, failed sheet.** Using the other sheets is right, and "-" is right. But one bad cell (such as text in the triple column) may blank the whole sheet, including good values, while a wholly absent column gives 0. The smaller fault has the bigger visible effect. A failure should blank only the figures that need the bad value.

## Outputs

The table has no year, so a saved PDF read in 2027 cannot be dated. "Surface water availability (ha)" needs the right unit and meaning. "ET" next to "cropping area" invites the reader to think that it is crop water use. A short note below the table can cover the year, the months of the seasons and the meaning of "-".

## Awkward cases tried by hand

| Case | Table now | A user expects |
|---|---|---|
| Example as given | rabi 48.01, zaid water "-" for an empty cell | rabi 48.01, "-" correct for the empty cell |
| Zaid water recorded as 0 | "-" | 0.0 |
| MWS not in any sheet | zeros, and "-" for water | "-" everywhere, or a message |
| Workbook has triple only to 2023-2024 | sums of two years | one year for all, stated |
| Surface water 60, 25, 5 meaning percent | 60 ha, 25 ha, 5 ha | 60 %, 25 %, 5 %, or a conversion with a stated base |
| Year in progress, zaid not yet begun | rain 0.0 | last complete year |
| Rain cell empty | 0.0 | "-" |
| Surface water 0.004 ha | "-" | 0.0 or "<0.01" |

## Questions that need the data producer

1. Is surface water in hectares or percent, and if percent, of what?
2. Are the three surface water columns persistence classes, running totals or separate seasons?
3. Does an empty cell ever mean zero?
4. Can "double" include zaid, and "single non-kharif" a zaid-only crop?
5. Which months are used for each season in each sheet?
6. Is ET over the whole MWS?

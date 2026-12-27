# The week of monsoon onset of a watershed

After the description at the head of `computing/drought/local/onset.py` in CoRE Stack (rule v1.2), with the settings for the southern peninsula. All numbers are whole. Rain is in micrometres a day.

## Rule

1. **Days.** A year has 117 days here, from 7 May (day 0) to 31 August (day 116). 22 May is day 15 in every year.
2. **Kerala date.** The first day from 22 May on such that on it and on the day before at least 6 of 12 stations have 15,000 or more.
3. **Area rain.** A cell is wet on a day when the 441 cells of the box of 21 by 21 around it have 220,500 or more together, a mean of 0.5 mm.
4. **Latitude.** Row *r* of the rain grid is centred on 50 - (2r + 1)/40 degrees. The rains need (latitude - 10) / 0.5 days to get there, rounded up, and none south of 10 degrees.
5. **Usual lag.** For each year from 1981 to the one before the season: the onset by steps 4 and 6 without any lag, less the Kerala date. The usual lag is the median.
6. **Onset of a cell.** The earliest day is the Kerala date and the larger of the days of step 4 and the usual lag less 5, not below 0, rounded up. The onset is the first wet day from there on with a wet day before it. When there is none by 31 August it is the earliest day, and is marked as a fallback.
7. **Watershed.** The first day by which half of the 500 m pixels or more have their onset. The week is the standard week with this day.

## What the words leave open

| Point | Settled as | CoRE Stack's code |
|---|---|---|
| Two days in a row "from the earliest day on" | only the second has to be from that day on. The first can be 21 May, or the day before the earliest day | the same |
| A value on a limit | counts: 15 mm, 6 stations, 0.5 mm, 22 May, 31 August, half of the pixels | the same |
| Rounding up | once, after the larger limit is known. Step 4 never gives a whole number north of 10 degrees | the same |
| Median of an even number of years | the mean of the two in the middle, so half days occur, and are rounded up | the same |
| Earliest day after 31 August | 31 August, always a fallback | also 31 August, but its description says that the onset is the earliest day |
| The mark in that case | a fallback, also with rain on 30 and 31 August: no day from the earliest one on was looked at | rain (source 1) when 30 and 31 August are wet, otherwise fallback. **It differs** |
| No Kerala date by 31 August in any year from 1981 | refused | stops with an error |
| Rain that is missing | refused | counts as 0, for the stations and in the mean, and the cell stays in the number of cells |
| Box at the edge | each cell of the box must be there. So the part and 10 cells on each side lie on the grid, and north of the south pole, where row 2,800 begins | cells outside India are left out of the mean |
| No year before the season | refused | the usual lag is 0 |
| Leap year | days are counted from 7 May, so only the day of the year moves by one | the same |
| Which day an image is of | the record names it for each image, and it must be the right one | taken from the name of the file |
| Median day of an even number of pixels | the lower of the two in the middle | the same |

## What a mark does not say

- The mark speaks of the pixels with their onset on the day of the watershed. With `Rain` they all have rain. Pixels on fallback before that day still count towards the half, so they can bring the day forward. `dry` counts all pixels on fallback, and is above 0 then.
- The usual lag is a median over all years before the season, also those in which the cell had a fallback. Such a year has the lag of its latitude alone. The answer does not say how many there were.

`reference/inputs/drought.py` is the same as CoRE Stack's code in the first five rows. It stops when there is no Kerala date, and its box is never cut.

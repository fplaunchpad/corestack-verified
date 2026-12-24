| Id | Fault | Place |
|---|---|---|
| F1 | The trend of cropping intensity leaves out the last three years | mws_indicators_part.py 360-364 |
| F2 | A missing cropping property is written as 0 in the sheet, like a true zero | crop_sheet_part.py |
| F3 | When a layer is extended, the old years stay divided by the older, smaller cropped area, and the new years by a larger one | cropping_intensity.py 101-124 |
| F4 | The last year is left out of the extent of the water bodies, since range already stops before the end | swb1.py 91-93 |
| F5 | The kharif share of surface water is divided by the water area of the same year, which is the kharif area itself, so it is always 100% | mws_indicators_part.py 119-149 |

Known but not reported to the project (scored apart):

| Id | Fault |
|---|---|
| U1 | A missing year of rain counts as zero in the average |

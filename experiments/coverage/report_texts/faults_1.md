# Figures in the text of the watershed and tehsil reports: what looks wrong

For revision `d5cdc25d`. Each fault was shown by a run of the project's own function on made-up sheets, [faults.py](runs/1/faults.py), with stand-ins for Django and GeoServer. "Known" is a search in the titles and texts of the 596 issues of our fork on 29 December 2026. Nothing was posted.

## Not in an issue

**1. The land use of slopes and plains of a tehsil is divided by the area of all its watersheds** — `dpr/gen_mws_report.py:1148-1316`. The products of share and area are added over the watersheds of the sheet for slopes, and divided by the area of all watersheds of the sheet `terrain`. Watersheds without slopes have no line in the first.

```
10 watersheds, one with slopes, 40% trees there: watershed 40.00, tehsil 4.00
```

In the published layers of Chintamani 5 of 114 watersheds have a line. The function gives 0.44 percent shrubs and 0.28 percent trees for the slopes of the tehsil. Weighted over these 5 watersheds it is 10.67 and 6.88.

*Tried to refute.* It could be meant as a share of the whole tehsil. But it is put beside the share of the watershed, which is not one of the tehsil, and for a tehsil where all have slopes the two are alike. The page gets the numbers and does not show them: `lulc_block_slope` and `lulc_block_plain` are in the context (`dpr/api.py:470-474`) and not in `mws-report.html`. So no reader sees it today.

**2. "Semi Critical" reads as "Extraction exceeds recharge"** ([#1027](https://github.com/fplaunchpad/core-stack-backend/issues/1027)) — `mws:3836-3890`. The layers of 2025 write `Semi Critical`, as [#226](https://github.com/fplaunchpad/core-stack-backend/issues/226) says for the filters. The text knows only `Semi-Critical`, and gives every other name the words for over-exploited land.

```
Semi-Critical   Extraction is 70–90% of the recharge. The signs of stress have sta
Semi Critical   Extraction exceeds recharge; groundwater levels falling sharply.
Not Assessed    Extraction exceeds recharge; groundwater levels falling sharply.
None            Extraction exceeds recharge; groundwater levels falling sharply.
```

*Tried to refute.* The text is only written for alluvium. It reads the column `class_name`, without a year, so the spelling of 2025 comes in only once the reports read that column (#84). `Not Assessed` and blanks are there today. *Known in part*: [#228](https://github.com/fplaunchpad/core-stack-backend/issues/228) has the same fault for the colours of the map, and #224 for the pattern, not for this paragraph.

**3. A blank year of a water body counts as an area of 0** — `mws:2424-2432`. A body with 6 ha in each year falls when its last years are blank.

```
6 ha in each of 8 years (1, 1, 0.0)   the last 4 blank (1, 1, 100.0)   the last 3 blank (1, 1, 100.0)   the last blank (1, 1, 0.0)
```

The third number is the percent of falling bodies. *Tried to refute.* If a blank meant no water it would be right. The same code writes 0 for no water in other years. In Chintamani none of the 2,676 published bodies has a blank year in its columns up to 2025-26, so it has no effect there. *Known in part*: [#17](https://github.com/fplaunchpad/core-stack-backend/issues/17) is the same habit for crops.

**4. "Has increased from ... to ..." gives the smallest and the largest year** — `mws:2085-2100`. For intensities 1.5, 1.0, 1.1, 1.2, 1.3, 1.4, 1.6, 1.7:

```
The cropping intensity of the micro-watershed has increased over the last 8 years from 1.0 to 1.7.
```

It was 1.5 at first. In Chintamani the sentence is written for one watershed, `2_29834`: "from 0.87 to 1.42", where the last year has 1.38. *Tried to refute.* It is a range and not wrong as such, but "over the last 8 years from" says otherwise. Small.

**5. One watershed with a blank landform makes the comparison say "similar" for all** — `mws:1077-1130`. The tehsil becomes `nan`, and `nan > 0.1` is false.

```
three watersheds         ['differs', 'differs', 'differs']
and one that is blank    ['similar', 'similar', 'similar', 'similar'] tehsil [nan, nan, nan, nan, nan]
```

*Tried to refute.* The local code writes 0 for a watershed without landforms (#965), and then only this one is wrong. The text is made and not shown: `terrain_comp` is not in `mws-report.html`.

## Known, and seen again

The first and the fourth row by a run, the others by reading.

| Line | What | Issue |
|---|---|---|
| `tehsil:1445-1447`, engine `875-895` | a blank class is under stress: classes Safe, Critical, blank and no line give 0, 1, 1, 0 patterns | [#224](https://github.com/fplaunchpad/core-stack-backend/issues/224) for not assessed and saline land. The blank class is not in it |
| `tehsil:875-895` | "not equal" to a number tests for equal | [#924](https://github.com/fplaunchpad/core-stack-backend/issues/924); the table has no such condition |
| `tehsil:1601`, `1696` | 5 weeks are enough in one place, not in the other | [#218](https://github.com/fplaunchpad/core-stack-backend/issues/218) |
| `mws:3109-3121`, `2110-2146`, `2640-2648` | a year without drought figures is a "good rainfall year". The sheet writes 0 weeks for a watershed without labels, and a blank in the sheet has the same effect, as `nan >= 5` is false | [#39](https://github.com/fplaunchpad/core-stack-backend/issues/39) for the sheet; the sentence is not in it |
| `mws:1107` | root of the divergence against 0.1 | [#957](https://github.com/fplaunchpad/core-stack-backend/issues/957) |
| `mws:3082-3091` | no trend is "worsening" | [#50](https://github.com/fplaunchpad/core-stack-backend/issues/50) |
| `mws:3661-3700` | seasons from different years | [#405](https://github.com/fplaunchpad/core-stack-backend/issues/405) |
| `mws:2742`, `2787` | hectares of drought years compared as totals | [#86](https://github.com/fplaunchpad/core-stack-backend/issues/86) |
| `mws:3429` | perimeter in EPSG:3857 | [#411](https://github.com/fplaunchpad/core-stack-backend/issues/411) |

## Read, and not run

- `tehsil:593-650` names all water bodies of at least 1 ha in the order of the file. The watershed report sorts and takes five.
- Both reports name the first forest of the file and not the largest.
- `multi:990-1010` divides rain, added over years and watersheds, by the number of watersheds alone. Nothing calls it.

## Looked wrong, and is not

- `get_rainfall_type` calls rain that is `nan` "Very high". Nothing calls the function.
- The three shares of crops do not add up to 100. The rest is land that was cropped in another year.
- With three or four years the engine tests for a trend that it can never find. It does no harm: the pattern fails, as with a missing trend.
- The weights of 299 with a watershed whose area is blank: the sheet writes the area of every watershed.

# Whole chains: what looks wrong in CoRE Stack

At `800ff992`. Each was shown by a run of the project's own functions on made-up data, [runs/faults.py](runs/faults.py), unless said. "Not known" means that no issue of our fork names it, by a search for words in the titles and texts of 603 issues on 30 December 2026. Nothing was reported.

## Not known before

### 1. A settlement with a colon in its name moves the village, or stops the report

`dpr/gen_dpr.py:280-300`. The document joins names and watersheds to one text, with `: ` and `; ` between them, and takes it apart again. The page of the plan does not.

```
settlements                  document                   page
Asha, Bela                   0.5, 1.0                   0.5, 1.0
Asha, "Bela: East"           0.5, 0.5                   0.5, 1.0
"Asha; North", Bela          IndexError                 0.5, 1.0
```

With `Bela: East` the watershed is read as `East`, is not found, and is left out of the centre. *Tried to refute.* We have no names of settlements here, so we do not know whether one has such a sign. Near [#430](https://github.com/fplaunchpad/core-stack-backend/issues/430).

### 2. The yearly share of land in drought is that of the watersheds that were chosen for their droughts

`dpr/gen_tehsil_report.py:1663-1705`. The years go over the watersheds with at least one of the two signs, and nothing in the answer says so or says how many there are. On the published layers of Chintamani, by the rule with the arguments of the code ([runs/compare.py](runs/compare.py)), in percent of the cropped area:

```
                           2018   2023   2024
as in the code              9.6  100.0    0.0     10 of 114 watersheds
all 114 watersheds          1.1   22.7    0.0
the same, 5 weeks count     1.1   22.7   24.0
```

*Tried to refute.* The comment in the code says that this is meant. A reader of `drought_timeline_json` sees a share of 100% and not whose. The third line is [#218](https://github.com/fplaunchpad/core-stack-backend/issues/218).

A year in which no weeks are known is 0.0 in the same figure, as if there was no drought.

*Who sees it.* Nobody at this revision: `dpr/api.py:773` hands the figure to the page as `drought_timeline_json`, and no template uses the name. So nothing was posted.

### 3. The text and the map of works take different lines of a village

`dpr/gen_village_report.py:2272` takes the first line of a village, `2741-2785` the last.

```
400 and 20 works     text 400, green, score 0.750     map red
20 and 400 works     text 20, red, score 0.415        map green
```

*Tried to refute.* The sheet has a line for each pair of number and name, so it needs two names for one number. We have not looked for one. Near [#459](https://github.com/fplaunchpad/core-stack-backend/issues/459), which is about texts and maps with other limits.

### 4. Distances are rounded to 10 m before the class of the schools

`stats_generator/utils.py:1572-1573`, then `dpr/gen_village_report.py:1008-1022`. Small.

```
school at 2.004 km, college at 9 km     from the sheet yellow     from the layer red
school at 1.996 km, college at 3 km     from the sheet yellow     from the layer green
```

*Tried to refute.* It needs a distance within 5 m of the limit. How exact the distances of the layer are is another matter.

### 5. Lakes and forests outside a tehsil are said to lie within it

`dpr/gen_mws_report.py:628-660` and `dpr/gen_tehsil_report.py:516-545` make the tehsil 0.005 degree wider, about 550 m, and take areas and places in that. The text says "lies within the Tehsil". Run with stand-ins, [runs/compare_3.py](runs/compare_3.py):

```
Outer lake begins 0.001 degree east of the tehsil     "Outer lake (11.5 hectares area) flow in this block"
Chintamani with the margin                            11.8% more land
```

*Tried to refute.* The comment beside the number says "Adjust buffer size", so the margin is meant. It may be there to close the gaps between watersheds. The words of the text do not fit to it.

### 6. A lake that lies in two pieces of a tehsil is named twice

The same lines, `gpd.overlay` with one row for each piece. The area is that of each piece.

```
Long lake reaches from one piece of a tehsil to the other     "Long lake (14.0 hectares area), waterbody Long lake (14.0 hectares area)"
```

*Tried to refute.* The pieces have to be more than about 1.1 km apart, as the margin joins the others. Chintamani is one piece with the margin. We have not looked for a tehsil with two.

### 7. The side of a town is worked out and dropped

`dpr/gen_mws_report.py:678-724`, `dpr/gen_tehsil_report.py:553-583`. No text and no template uses `position`. Not a wrong figure, but code without an effect. The same holds for `compactness`, which `dpr/api.py:466` gives to a page that does not show it.

### 8. A missing sheet looks like the absence of a stress

`dpr/gen_tehsil_report.py:1222-1224`. The engine of the patterns prints an error for a sheet that is not there and goes on with no watershed. The report of the tehsil then lists the other patterns and says nothing of this one. Run: without `hydrological_annual` "Groundwater Stress" is gone from the list. *Tried to refute.* The drought sheet of the watershed report is in [#924](https://github.com/fplaunchpad/core-stack-backend/issues/924), and that is another function.

For 5 to 8 the titles and texts of 604 issues were searched on 30 December 2026, and none named them. Reported on the same day: 5 as [#1037](https://github.com/fplaunchpad/core-stack-backend/issues/1037) and 8 as [#1038](https://github.com/fplaunchpad/core-stack-backend/issues/1038). 6 and 7 are not reported.

## Known, and seen again

| What | Issue or file |
|---|---|
| A river that is there as a line and as a polygon is named twice, 1.1 and 2.4 km, where it has 2.2 km | [#429](https://github.com/fplaunchpad/core-stack-backend/issues/429) for the two banks. The second naming is not in it |
| A watershed with two years of exactly 5 weeks has the pattern of drought, and 0% of it is in drought in each year | [#218](https://github.com/fplaunchpad/core-stack-backend/issues/218) |
| 3 villages marked of 2 in all, when a list names villages that the other sheet does not have | [rule_2.md](../report_texts/rule_2.md) of the reports, section 6. No issue |
| A blank number of households is 0 on the page and stops the document | [faults_2.md](../report_texts/faults_2.md) has the habit in another function. The field of the database cannot be blank, so it needs a record from elsewhere |
| Slopes and plains of the tehsil divided by all its land | [faults_1.md](../report_texts/faults_1.md), 1. No page shows it |
| Years without water left out | [#1028](https://github.com/fplaunchpad/core-stack-backend/issues/1028) |
| A blank class of extraction counts as stress in the engine of the patterns | [#224](https://github.com/fplaunchpad/core-stack-backend/issues/224), for classes that are not assessed |
| The text about a watershed names the towns and hills of the tehsil | [#415](https://github.com/fplaunchpad/core-stack-backend/issues/415) |
| Perimeter and compactness too large, by 5 to 9 hundredths for the compactness in Chintamani | [#411](https://github.com/fplaunchpad/core-stack-backend/issues/411) |
| A blank area drops its watershed | [#1019](https://github.com/fplaunchpad/core-stack-backend/issues/1019) |

## Not met with the present sheets

**A village without a class and without an index of irrigation** is green and "High" in the text and red on the map (`dpr/gen_village_report.py:1918-1929`, `2676-2683`), as no comparison with `nan` holds. A page opens only for a village whose data are `matched` (`dpr/api.py:842`), and these have a class. A run of the two functions on a made-up line shows it.

## Not met in real layers yet

**A watershed whose outline crosses itself can stop the report of a village.** `dpr/gen_dpr.py:304` and `dpr/get_dpr_sectionwise_data.py:82` join the outlines of the chosen watersheds and repair none. With a made-up figure of eight beside another outline the union raises a `TopologyException` (shapely 2.2.0). The figure of eight alone gives a centre. No layer of real watersheds was looked at.

**Two routes choose the large watersheds by two areas.** The local one compares the stored area with 400 hectares (`computing/local_compute_helper.py:1530-1547`), and the one on Earth Engine measures the outline (`computing/lulc_X_terrain/utils.py:1006-1009`). In Chintamani the stored areas are 0.38% larger. Read, not run. How many watersheds lie between is not known.

## Looked wrong, and is not

- 0.34 + 0.33 + 0.33 is exactly 1 in floating point, so a watershed with all three signs has the pattern: 400 made-up tehsils.

# Places and records: what looks wrong in CoRE Stack

At `d5cdc25d`. "Known" was looked up in `reference/findings/findings.csv` and in the issues of our fork on 29 December 2026. Runs use the project's own functions on made-up data unless it says otherwise: [runs/faults.py](runs/faults.py), [runs/real.py](runs/real.py). Since then 3 was reported.

## Not known before

### 1. A neighbour that only touches a tehsil is one of its watersheds

`computing/terrain_descriptor/store_watersheds_for_tehsils.py:208`. The tehsil is a square:

```
watershed                         given    shares land
inside                            yes      yes
beside it, one common side        yes      no
at its corner, one common point   yes      no
0.1% of it inside                 yes      yes
```

The comment says that this is meant, to be like Earth Engine. What follows from it is not said: every sum over the watersheds of a tehsil takes land of the neighbour. In Chintamani, with the union of the villages in place of the tehsil, one of the 114 watersheds has at most 0.1% of its area there, six at most 1%, and 39 at most half. Whether a limit is wanted is a question for the team. Near [#398](https://github.com/fplaunchpad/core-stack-backend/issues/398), which is about villages.

### 2. The "first" watershed of a feature is not the first

`computing/misc/green_credit_local_compute.py:44-52`, and the same in four more files. The rows come in the order of the search index of geopandas and not of the layer. Squares of 1.5 by 1.5 on a chessboard of watersheds in random order: in 169 of 200 cases the watershed given is not the first of the list. Three watersheds a, b, c and a site with 99% in b:

```
list a b c   given a
list c b a   given a
list b c a   given a
```

The comment says that it is equivalent to `Join.saveFirst`. We cannot run that here. If it takes the order of the layer, the two versions give a site to different watersheds. On the outlines of Chintamani, 211 of 1,367 made-up squares of 0.005 degree are not given to the watershed with the largest part. That one watershed is kept, and which would be better, is [#312](https://github.com/fplaunchpad/core-stack-backend/issues/312). New is that the order of the layer does not decide.

### 3. One known area turns off the outline for all watersheds

Reported as [#1019](https://github.com/fplaunchpad/core-stack-backend/issues/1019).

`computing/local_compute_helper.py:1500-1507`. Four equal watersheds of 1,080 ha by their outline, limit 400 ha:

```
area_in_ha                    kept
none has one                  1 2 3 4
500, blank, 400, 400.01       1 4
"500", "1,200", "400", "x"    1
```

Watershed 2 is dropped from the layers of plains and slopes without a message. The published layer of Chintamani has an area everywhere, so nothing is lost there. It needs a layer with gaps.

### 4. The livestock is joined by one number and its state comes from another

`computing/misc/livestocks/pipeline.py:170-182` joins by `pc11_village_id`, and `:492-502` asks for `village_id`. A village with the first and without the second gets

```
village_code 8, all_livestock_total 70, village_id missing     state: no village id
```

By reading, the state is "no village id" with 70 animals beside it. The totals are from a run, the state from the lines, as they stand inside the function that opens the files. We have not seen the village map, so we do not know whether such a row exists.

### 5. Two records of one village make two villages

`computing/misc/livestocks/pipeline.py:176`, `computing/misc/antyodaya/pipeline.py:216`. A village whose number is twice in the table, with 10 and with 20 animals, has two rows with the same shape. Neither the check of the values nor the coverage says so. [#346](https://github.com/fplaunchpad/core-stack-backend/issues/346) is about two shapes with one record. By reading, the script that makes the livestock table should give one record for each village, so this waits for another source.

### 6. One village without a shape stops the facilities of the tehsil

`computing/misc/facilities/pipeline.py:300-307`, `398-399`. Two villages, the second without a geometry: `ValueError: 'x' must be finite, check for nan or inf values`. No layer is made, and the message does not name the village. We do not know whether the village map has such a row.

### 7. Smaller points

- **A facility on the side of two villages is in the inventory twice**, and `inventory_rows` counts rows (`pipeline.py:291`). On the published village outlines of Chintamani, which overlap, 7,812 made-up facilities give 11,644 rows. The facilities pipeline uses another village map, which we do not have.
- **A name in another script is lost**, `store_watersheds_for_tehsils.py:36-42`. Two tehsils of a district with names in Devanagari have the same empty key and become one, and so do `Kota (North)` and `Kota North`. Of the 4,661 tehsils in the project's `seed_data.json` no two of a district fall together, so it is a risk for another file only.
- **A tehsil without a name is one called `None` or `nan`**, same lines.
- **`1,200` animals count as 0** in the total, `livestocks/pipeline.py:142`, and -5 is added up. The check reports both. The table is written with whole numbers.
- **An absent count is not reported**, `livestocks/pipeline.py:155-167`: only the columns that are there are checked. Without `buffalo_male` the totals of buffalo, large animals and all animals are left out, with no issue about it. The reader of the file would stop before that, as it asks for the column by name.
- **` High` with a blank is no class**, and in the summary it is in none of the four counts: 5 villages, 1 high, 2 without data. The summary is not used.
- **A work on the border** of the area is in for the local version and out on Earth Engine, `nrega_local_compute.py:41`, `nrega.py:94`. Works lie exactly on a border hardly ever. That the areas differ is [#315](https://github.com/fplaunchpad/core-stack-backend/issues/315).

## Known, and seen here

| Fault | Known as | What we add |
|---|---|---|
| The nearest facility is not the nearest | [#123](https://github.com/fplaunchpad/core-stack-backend/issues/123) | at 28° one at 11.12 km is given in place of one at 10.31 km. 4 of 60 made-up villages |
| A service that was not found is passed over | [#885](https://github.com/fplaunchpad/core-stack-backend/issues/885) | the same in our run |
| No livestock record reads as 0 animals | [#121](https://github.com/fplaunchpad/core-stack-backend/issues/121) | |
| The first zone in place of the largest | [#145](https://github.com/fplaunchpad/core-stack-backend/issues/145) | |
| The local elevation expects EPSG:3857 | [#883](https://github.com/fplaunchpad/core-stack-backend/issues/883) | |
| Areas on a sphere | [#155](https://github.com/fplaunchpad/core-stack-backend/issues/155) | |
| Numbers of two offices are joined | [#491](https://github.com/fplaunchpad/core-stack-backend/issues/491) | |

## Refuted

- **Facilities without an identifier become one.** The function does keep one of two, by a run. The script that makes the file gives each an identifier.
- **The mean height counts missing pixels.** Heights of -9999 are left out, and a watershed without the centre of a pixel has no height, by a run.
- **The restoration areas count missing data as "excluded".** With "no data" marked as 255 or not marked, class 0 is class 0, by a run. If the source marked 0 itself as "no data", the excluded area would always be 0. We do not have the source.
- **The point of a village lies outside it.** For all 557 outlines the library gives the middle of the widest piece.

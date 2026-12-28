# Zones: what looks wrong in CoRE Stack

At `d5cdc25d`. "Known" was looked up in `reference/findings/findings.csv` and in the issues of our fork. The issues upstream were not searched. Unless it says otherwise, the runs used the project's own functions, taken from the checkout, or the published layer of Chintamani with 2,676 water bodies.

## Not known before

Posted: 1 as [#994](https://github.com/fplaunchpad/core-stack-backend/issues/994), 2 as [#995](https://github.com/fplaunchpad/core-stack-backend/issues/995), 3 as [#998](https://github.com/fplaunchpad/core-stack-backend/issues/998) with a fix (#1000), and 4 as [#997](https://github.com/fplaunchpad/core-stack-backend/issues/997) with a fix (#999).

### 1. A water body of more than 615 ha gets a zone that is smaller than itself

`computing/zoi_layers/zoi_local.py:193-199`, `zoi1.py:88-112`, `waterrejuvenation/utils.py:758-782`. The radius grows with the logarithm of the area and the zone is a circle around the centre, water included.

```
body ha    radius m   zone ha
   100        1145      412
   600        1396      612
  1000        1467      676
 10000        1789     1006
```

For a large reservoir the zone is mostly or only water, so its cropping intensity says little about the fields around it. Refuted for small tehsils: the largest body in Chintamani has 103 ha, and there at most 25% of a zone is the body itself. Projects do have large ones: [#896](https://github.com/fplaunchpad/core-stack-backend/issues/896) names Khadakwasla. The code gives no range for the formula, so this is a question for the team.

### 2. The published stream order and catchment of a water body contradict each other

`computing/surface_water_bodies/swb3_local.py:69-87` takes the largest value of two maps. A stream of order 5 has at least 16 sources, so at least 16 pixels of 0.09 ha, 1.44 ha, drain into it. The data dictionary (`public_api/data_dictionary/waterbody_api.json:150`) gives the catchment in ha, and the smallest value in the layer is 0.09.

```
UID       order   catchment ha
5830080       5           0.09
5828999       5           0.09
5830271       5           0.09
bodies below the least possible catchment: 278 of 2676, below a quarter of it: 68
order 5 or 6 and less than 1 ha: 87 of 369
```

Tried to refute: both values are the largest over the same pixels, so a stream pixel brings its own catchment with it. Another unit or a small shift of the limit does not help, as the values go down to one pixel. So the two maps come from different flow directions or do not lie on each other. The maps are not here, so the cause is open. The code calculates as it says.

### 3. A water body outside the tehsil that touches its border is kept, with its whole area

`computing/surface_water_bodies/clip_swb_local.py:64-71` keeps what intersects the tehsil and drops only empty shapes. A body that shares a side or a corner with the tehsil becomes a line or a point. `zoi_local.py:213-236` then draws a zone around it. Two bodies of 10 ha outside, one of 1 ha inside:

```
['LineString', 'Point', 'Polygon']
touch    zoi 823   zoi_area 212.79
corner   zoi 823   zoi_area 212.79
in       zoi 507   zoi_area  80.75
```

It needs a border that runs exactly along the pixels. The published layer of Chintamani has no line or point, so it did not happen there. Near to [#99](https://github.com/fplaunchpad/core-stack-backend/issues/99), which is about bodies that are partly inside.

### 4. A river without name and number makes the water body lose its river

`swb3_local.py:148-154`. The code takes the nearest river first and drops it when `rivname` and `objectid` are both missing. A body with such a river (it has a `ripcode`) at 100 m, a named river at 200 m and a canal at 300 m:

```
waterbody_type 'canal', waterbody_type_name 'C'
```

The Earth Engine code (`swb3.py:103-117`) calls it a river. The catalogue notes that the two differ. Whether the river layer has such lines is not known, as it is not here.

### 5. Earth Engine and the local code take the stream order from different pixels

`swb3_local.py:84` takes every 30 m pixel that the body touches. `computing/utils.py:867-884` uses `reduceRegion` with `max`, which, as we understand its documentation, takes pixels by their centre, and turns "none" into 0. On the 30 m grid of the streams, 648 of the 2,676 bodies hold no centre. They would get order 0 and catchment 0 on Earth Engine, and get 1 to 6 in the published layer. Not run on Earth Engine.

### 6. A larger water body can get a smaller zone

`zoi_local.py:199`, `zoi1.py:108-112`: only the second of the two terms is rounded.

```
0.193175 ha   245.365 m
0.193409 ha   244.856 m
```

This is so for 463 of 2,676 bodies, by at most 0.51 m, and for no area by more than 0.58 m. Small, and it goes away when the sum is rounded. The catalogue asks whether the whole sum was meant.

### 7. Smaller points

- **A stored area of `inf`, or a layer in which all shapes are empty, stops the zones.** `build_zoi_rings` ends with `ValueError: NaN or None values are not allowed.` Only made-up input.
- **A shape without area gets a zone of 3.59 m**, and the test for a radius above 0 (`zoi_local.py:221`, `zoi1.py:80`) never leaves a body out, as the function is above 0 for every area.
- **A date wins over a year without a message.** `zoi.py:23-26`: `start_date` 2019-07-01 and `end_date` 2020-06-30 with `start_year` 2015 and `end_year` 2016 gives 2019 to 2019. Line 49 can never be true.
- **"unknown" is probably never given on Earth Engine.** `swb3.py:35-44` catches an error when it names the collection, but Earth Engine reads it later. Read only.

## In code that nothing calls

[#893](https://github.com/fplaunchpad/core-stack-backend/issues/893) asks whether it can go. These add reasons.

- **The nearest water pixel can be a place without water.** `computing/water_rejuvenation/water_rejuventation.py:109-134` joins all pixels at the smallest distance that touch, and takes the centre of the group. With water on all four sides of a point, that is the point itself, at distance 0. We rebuilt these steps with arrays, not on Earth Engine: for 26 of 3,922 random land points in Chintamani the answer is not a water pixel, and for 80 the distance is off by more than 0.5 m, at most 28 m.
- **The farthest corner is looked for in the first part only.** Same file, `337-341`. For 370 of the 601 bodies with several parts another part has a farther corner, by up to 724 m. Own calculation on the published shapes.
- **The year of a layer is decided by the order of the bodies.** Same file, `388-390`. 985 of 2,676 bodies share the top score of 100%, with all seven years among them.

## Known, and seen here

| Fault | Known as | What we saw |
|---|---|---|
| The union leaves out the last year (`swb1.py:92`) | [#22](https://github.com/fplaunchpad/core-stack-backend/issues/22) | 384,685 wet pixels in place of 394,026 with nine years |
| Zones off centre at the border | [#99](https://github.com/fplaunchpad/core-stack-backend/issues/99) | 21 bodies with a stored area more than 10% above the shape |
| Pixels counted as 100 m² | [#286](https://github.com/fplaunchpad/core-stack-backend/issues/286) | near 0.2 ha, 3% more area is about 10 m more radius |
| Nearest water is three times too far, and not the nearest | [#685](https://github.com/fplaunchpad/core-stack-backend/issues/685) | read again only |

## Refuted

- **Centres in degrees are wrong.** For watersheds they are at most 0.67 m from those on an equal-area map.
- **The centre of a watershed can lie outside it.** For none of the 114.
- **The radius suffers from rounding errors, or `numpy` and Earth Engine round halves apart.** The error is below 10^-12 m, and no area among 22,676 comes to a half.
- **Distances in one UTM zone are wrong.** For a tehsil, 495 m becomes at most 495.5 m. Only a layer that spans 13 degrees gives 500.7 m.
- **A body that only touches a drainage line, or one with a line in a hole, is flagged wrongly.** `add_on_drainage_flag` says true and false, as it should.
- **The circle is drawn too small.** With 64 corners it has up to 0.9% less area than `zoi_area`. That is what a drawn circle has.

# Recharge, soil and sites: what looks wrong in CoRE Stack

At `d5cdc25d`. "Known" was looked up in `reference/findings/findings.csv` and in the issues of our fork on 28 December 2026. Runs use the project's own functions on made-up data unless it says otherwise. Reported so far: 1 ([#1016](https://github.com/fplaunchpad/core-stack-backend/issues/1016)).

## Not known before

### 1. The steepest pixel of a tehsil decides the CLART map

`computing/clart/clart.py:166-215`. The slope limits are 20%, 25% and 30% of the steepest slope of the tehsil, and not fixed slopes. In Chintamani, on the SRTM heights, the steepest pixel has 313% (302% in Earth Engine's own slope map). So land up to a slope of 63% can be "good recharge", and 99.88% of the 1.6 million pixels are below the first limit. The slope plays almost no part.

`clart_layer` on a stand-in for Earth Engine, three pixels with lineaments:

```
slopes 5%, 60%, 100%    classes 1 5 5
slopes 5%, 60%, 313%    classes 1 1 5
```

Tried to refute: the second steepest pixels have 306, 275 and 272%, so it is not one wrong pixel. A division by the 99.9th percentile (65%) would put 2.1% of the land above the last limit. Near [#69](https://github.com/fplaunchpad/core-stack-backend/issues/69), which is about the gap between 20% and 25%. Whether shares of the maximum are meant is a question for the team.

### 2. A rock and an aquifer match because both have no name

`computing/clart/lithology.py:78-94`. `str()` turns a missing text into the word `None` or `nan`, and this word is then found in the missing text of an aquifer. Rock without `GROUP_NAME`, named QX, with two aquifers, one of them without `Principal_`, called Rock, and with a factor of 20:

```
QX, group missing     factor 20, class 1
QX, group GG          no class
```

So a rock that fits nothing gets the class that lets most water in. It needs a missing name on both sides. In a column where all names are missing it did not happen, as one side then became `None` and the other `nan`. The shapefiles of the states are not here. [#252](https://github.com/fplaunchpad/core-stack-backend/issues/252) is about "and", and its fix does not change this.

### 3. A pixel on a common border gets the watershed that is later in the list

`computing/clart/rasterize_vector.py:30-37`, `all_touched=True`. Two shapes that meet in the middle of a pixel give 1 2 2 2 or 1 1 2 2, by their order. On the 114 watersheds of Chintamani a reversed list changes 33,455 of 1.52 million pixels, 2.2%. The same function draws the rocks. Small in area. The CLART class changes only where the two values lead to different ones.

### 4. Stream lengths are up to 2% off

`computing/misc/drainage_density_local_compute.py:64-83`, `clart/drainage_density.py:143-168`. EPSG:7755 has one scale for all India. A line of 1 km to the north is 1.018 km at 8°, 0.997 at 13.5°, 0.981 at 24° and 1.007 at 37°. The area comes from an attribute and has another error (+0.37% in Chintamani), so they do not cancel. Small beside what a map of streams leaves out.

### 5. A stream along a common side counts in both watersheds

Same lines. 1.1 km along the side of two squares gives a density of 0.92 in both. Real outlines follow the ridges, so this should be rare.

### 6. A class name that is not known is passed over

`computing/plantation/utils/process_profile.py:313-316`. `coarse`, and `Coarse,Medium` without a blank, give the labels 0,0,0, so all land is unsuitable for this variable. No message. Whether the form can send such a text was not looked at. [#318](https://github.com/fplaunchpad/core-stack-backend/issues/318) is about the empty field.

### 7. Smaller points

- **A tehsil that is flat everywhere gets class 4**: `[4, 4]` for slope 0 and high potential. SRTM hardly gives such a tehsil.
- **A shape narrower than 0.000278° ends with** `ValueError: width and height must be > 0`, `rasterize_vector.py:26-27`. Up to one pixel is cut off in the east and south.
- **The comment says metres for a side in degrees**, `rasterize_vector.py:11`.
- **A rock whose chosen aquifer has no factor has no class**, and the next aquifer is not asked. By a run.
- **An area of 0** is not looked at in `drainage_density.py:158-171`, while entry 32 does. Read only.
- **No soil is averaged in as 0 in a site**, `site_properties.py:39-50`, if the assets on Earth Engine have 0 there as the local files do. pH 6.4 on 40% of a site would give 2.56. Read only. The maps of Chintamani have no 0.
- **A mean of exactly 0 gives `None`** in place of "Excessively drained", `site_properties.py:135-137`, as we understand `ee.Algorithms.If`. Read only.

## Known, and seen here

| Fault | Known as | What we add |
|---|---|---|
| Slopes between 20% and 25% have no class | [#69](https://github.com/fplaunchpad/core-stack-backend/issues/69) | the same in our run |
| "and" is found in "sandstone" | [#252](https://github.com/fplaunchpad/core-stack-backend/issues/252) | so is "sand": a rock *Sand* gets *Sandstone*, class 2, and not the aquifer *Sand*, class 1, that is later in the list. The fix leaves this |
| The weighted density is 100 times too large | [#314](https://github.com/fplaunchpad/core-stack-backend/issues/314) | the CLART map does not change with it |
| Ranges of yield are read as their top | [#898](https://github.com/fplaunchpad/core-stack-backend/issues/898) | |
| The direction of a site is a plain mean | [#117](https://github.com/fplaunchpad/core-stack-backend/issues/117) | the issue says that sites which do not face north are fine. On squares of 5 by 5 pixels in Chintamani the mean is the most frequent sector for only 29%, and for 12% no pixel has it |
| Soil classes of a site are averaged codes | [#334](https://github.com/fplaunchpad/core-stack-backend/issues/334) | |
| A missing distance is 0 m | [#913](https://github.com/fplaunchpad/core-stack-backend/issues/913) | |
| Coarse and fine are exchanged | [#114](https://github.com/fplaunchpad/core-stack-backend/issues/114) | |
| Drainage names look reversed; land without soil is "excessively drained" | [#116](https://github.com/fplaunchpad/core-stack-backend/issues/116), [#332](https://github.com/fplaunchpad/core-stack-backend/issues/332) | 0, 0, 4 gives "Excessively drained" |
| A KML without heights loses all sites | [#330](https://github.com/fplaunchpad/core-stack-backend/issues/330) | entry 238 is fine for a polygon with heights |

## Refuted

- **The background 0 of the density map sets the smallest density.** The region is the union of the watersheds, and a pixel whose centre is in it is always touched by one of them. A watershed without streams has a true 0.
- **Equal densities everywhere divide by zero.** Earth Engine is documented to give 0, so all get the best score.
- **Some product of the scores has no class.** 1, 2, 3, 4, 6, 9 and ten times these are all that can come out, and all are listed.
- **The three yield tables differ.** They have the same 37 texts and numbers.
- **A rock without a class stops the map.** It gives 0, and then CLART 0.
- **A later step of `clart.py` undoes an earlier one.** For 4,762 random pixels the map is that of the rule.

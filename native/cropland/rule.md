# The rule: cropland pixels of the 500 m images

`second.py` is written from this file and not from the Vox code.

## In words

A pixel of the 500 m images is cropland when, on the average of the crop years 2017 to 2024, at least as much of its land has a crop in the rainy season (kharif, June to October) as belongs to any other class of the land cover maps. So kharif is the most common class, or level with it. That is not most of the land: with many classes a tenth can be enough. The drought stage takes the mean of its vegetation and moisture indices over these pixels.

## In numbers

**Classes.** The maps have one byte for each pixel of 10 m. 1 to 12 are classes: 1 built-up, 2 to 4 water, 5 cropland whose season is not known, 6 trees, 7 bare land, 8 one crop, in kharif, 9 one crop, later, 10 two crops, 11 three crops, 12 shrubs. 13 is plantation and counts as 6. Every other value is no data. Kharif is 8, 10 and 11 together. The other nine classes stay apart.

**Place.** A map pixel belongs to the image pixel that holds its centre, and counts whole. The centre is half a pixel from the west and north side of the map pixel, in degrees, exactly as the numbers of the file say. It is projected to the sinusoidal grid of MODIS by the rule of [`source/season`](../source/season/README.md): a sphere of 6,371,007.181 m, *y* = the latitude, *x* = the longitude times the first twelve terms of the cosine of the latitude, both rounded down to 10^-15 m.

**Shares.** In year *j* let *v* be the number of map pixels with data in an image pixel, and *n(k)* the number of class *k*. The share of *k* is *n(k) / v*. The usual share is the mean of the shares over the years with *v* > 0.

**Answer.** Cropland when the usual share of kharif is above 0 and at least as large as the usual share of each other class. With it come the number of years with *v* > 0, and the sum of *v* over the years.

## Points that the words leave open

| Point | Settled as | Why |
|---|---|---|
| Class 5, cropland whose season is not known | a class of its own, against kharif | both programs do so. Chintamani has none in these pixels |
| A centre just on the line between two image pixels | it belongs to the pixel to the east, and to the south | what rounding down gives, in our Python and in CoRE Stack |
| Kharif exactly level with another class | cropland | "at least as large" in both programs. "Most common" does not say it |
| The three kharif classes | added up before they are compared; the others are never added up | description of CoRE Stack |
| A year without data in the pixel | left out of the mean | a share of 0 would be a claim. **For this answer it makes no difference:** the mean divides all shares by the same number |
| No data in any year | not cropland, and the count of years is 0, so that it can be told from other land | |
| Some map pixels without data | not in *v* | the share is one of the land that is known |
| How much data is enough | one map pixel with data in one year | no limit in either program. The number of years with data does not show how much of the pixel is known: the sum of *v* does. A whole pixel in Chintamani has about 17,500 over eight years |
| Years with few pixels with data | count as much as any other | it is a mean of shares, not the share of all pixels together |
| An image pixel only partly inside the maps | decided by the part that is inside | the maps of CoRE Stack cover India and ours one tehsil, so this is a difference at the border of a tehsil and not only at that of the country |
| Values 14 to 255 | no data | CoRE Stack does so |
| Years | one map for each year from 2017 to 2024, no other | the years of the usual share in CoRE Stack |
| Several grids | refused: all maps have the grid of the first, with the same *m* and *e* in each number *m* × 2^*e* | 1 × 2^-2 and 2 × 2^-3 are one value and count as two grids. `data.py` writes each number in one form only |
| Numbers of the grid | *e* from -99 to 100, or refused | then the number and its half are whole numbers of units. The exponent decides, not the value: 4 × 2^-100 is refused |
| Latitude | the maps lie between 90 degrees north and south, sides included, and the twelve terms of the cosine are above 0 for each row | the cosine alone is above 0 again from 271 to 449 degrees. Up to 89 degrees it is proved to be above 0 |
| Longitude | the maps lie between 180 degrees west and 180 degrees east, sides included | the range of the MODIS grid. A map at 200 degrees east is refused and not moved to 160 west, since its centres would be projected beyond the grid and give "no data" |
| Images | 1 to 10,000 rows and columns, that begin at most 1,000,000 rows and columns from the corner of the grid | |

## Does the projection of `source/season` fit for centres of 10 m?

Yes. It is a function of a point, and nothing in it depends on the size of a pixel. It is off by about 10^-15 m through rounding, and the terms of the cosine that are left out are below 10^-24 up to 50 degrees. In Chintamani the centre that is nearest to a line between two columns is 1.2 × 10^-6 m from it, and to a line between two rows 8 × 10^-3 m. So neither the rounding nor floating point (about 10^-8 m) decides anything there. 

What does matter is where the grid begins. MODIS is given with 10,007,554.677 m in CoRE Stack's `grid.py` and with 10,007,554.677003 m in our inputs. The 3 × 10^-6 m are less than the distance to a line between rows, so they change nothing here.

## Our Python (`reference/inputs/drought.py`)

The same rule in floating point, with these differences. None changes a pixel of Chintamani.

- Sums of shares are rounded, so kharif that is level with another class can come out below it.
- A value above 13 is not refused and not "no data": it is counted for the next image pixel. The maps have none.

## CoRE Stack (`computing/drought/local/cropland.py`, revision d5cdc25d)

The rule for cropland is as in its description: classes (line 36), plantation as trees (110), the pixel that holds the centre (144 to 149), mean over years with data (233, 247), `>=` (179). Run on the maps of Chintamani, it agrees for all 7,031 pixels with data. `core_stack.py` runs it.

**1. A tie is decided by rounding.** The shares are added in 32 bits (233). Kharif exactly level with trees is cropland when it is all in class 8, for 50 of 50 made-up pixels. Split over 8, 10 and 11, it is cropland for 34 and not for 16. Ties do occur: the years mostly have the same number of centres in a pixel, so it is enough that the counts over eight years are equal. Pixel 2318 of the images of Chintamani, inside a watershed, has 8,444 pixels of kharif and 8,444 of trees. There the rounding happens to give cropland.

**2. The area sown is rounded to a whole percent before it is compared with 75 and 85.** This is against the project's own description. `rules.py` line 48 says "75 or less severe, below 85 moderate, 85 and above normal", after the Manual for Drought Management. But `cropland.py` 268 writes the share with `_uint16`, which rounds it, and `classify.py` 141 reads it from there. So 75.08% is severe and 84.80% is normal, where the rule says moderate for both. `mws.py` 419 warns of just this and keeps its own numbers exact, so only the 500 m layer is concerned. In Chintamani it changes the class of the area sown in 278 of 38,744 seasons of a cropland pixel. We did not work out how many weekly drought classes follow. Reported as [#991](https://github.com/fplaunchpad/core-stack-backend/issues/991), with a repair in [#992](https://github.com/fplaunchpad/core-stack-backend/pull/992).

**3. The area sown depends on when it is made.** The first run divides by the usual share as it is in memory (255). Every later run reads it from the file, where it has four decimal places (259 to 261). The same season then has another number: with a usual share of 6 in 10,000 it is 800% at first, and 829% when it is made again. For a usual share of a half the difference is at most 0.01 percent of the usual area.

The first and third are small. The second is a contradiction between code and rule.

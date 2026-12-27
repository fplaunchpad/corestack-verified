# Which pixels belong to an outline

The other pipelines take the pixels of a watershed as given. This folder defines them from the corners of the outline and the grid of the raster, and proves that the code finds exactly these pixels and hands them to [`../areas`](../areas/README.md) with the right codes.

```
bash native/outline/build.sh                  # checks the proofs and links the runner, 11 to 17 s
native/build/outline/edges                    # made-up outlines with known answers
python3 native/outline/breaks.py              # 50 mistakes, each has to be rejected, 2 minutes
python native/outline/test.py                 # Chintamani and random outlines; needs rasterio, geopandas, shapely
cd native && build/outline/run clip build/india build/india/watersheds.json build/india/layer.zip 2017,2018 OUT
```

| File | What it has |
|---|---|
| `outline_spec.ml` | The definition: which points are in a ring, a part and an outline, and which pixels belong to it |
| `outline_laws.ml` | Laws of the definition: rectangles, direction and start of a ring, position and unit, cuts, holes, parts |
| `outline_index.ml` | Rows and columns from coordinates, by division without rounding |
| `outline_answer.ml` | What the program answers, and when an answer is right |
| `outline_window.ml` | A right window has exactly the pixels of the outline, in the whole grid; two outlines on two sides of a line |
| `outline_exact.ml` | Numbers of the files as whole numbers |
| `outline_kernel.ml` | The code: crossings of each row, sorted, and the spans between them |
| `outline_map.ml` | The hand-over: the pixels as `Zone.rows`, with code 15 outside |
| `run.ml` | Reads and writes files. Not proved |
| `edges.ml`, `test.py`, `breaks.py` | Known answers, comparisons and deliberate mistakes |

## The definition

A pixel belongs to an outline when its centre does. An outline is a list of parts, and a part is a list of rings, the outer one and its holes. A centre is in a ring when a ray from it to the east crosses an odd number of edges. It is in a part when it is in an odd number of its rings, and in the outline when it is in any of its parts. So parts that overlap count once.

**A centre on an edge or a corner.** An end of an edge counts as north of the ray only when it is strictly north, and an edge counts only when it passes strictly east of the centre. So a centre on a west or south edge is in, and one on an east or north edge is out. On a slanted edge, the outline to the east has the pixel. In other words, the centre is treated as if it lay a little further east, and very much less further north. The tests use this second form as the exact count to compare with; that the two forms agree is tested, not proved.

## Numbers without rounding

The corners of `layer.zip` (shapefile) and the grid of the GeoTIFF are 64-bit binary numbers. Each is a whole number times a power of two, `m * 2^e`, exactly. In Chintamani no corner needs a finer step than 2^-49 of a degree. The centre of a pixel is `x + (2c + 1) * (dx / 2)`, and half the pixel width is a multiple of 2^-66. The program writes all of them as multiples of one unit, 1 / (2^100 * 5^20) of a degree, in whole numbers without a bound (`Bigint`). The factor 5^20 makes decimals with up to 20 places whole as well, so the GeoJSON can be read in the same unit.

`Outline_exact` proves that nothing is rounded: `v` units are exactly `m * 2^e` or `n / 10^k` degrees. A number is refused only when `e` is not within -100 to 100, or `k` not within 0 to 20. The law `moved` shows that the unit has no influence on the pixels. Taking a binary number apart into `m` and `e` is done in `run.ml`, which checks each time that `m * 2^e` gives the number back.

**The corners of `layer.zip` are the reference.** `watersheds.json` has the same corners rounded to 8 decimals, about 1 mm. The runner takes from it only the names, which rings there are and in what order, unless the last argument is `json`. The rounding changes 71 of 14,565,718 pixels, in 52 of the 114 watersheds: 29 are lost and 42 are new, at most 3 in one watershed. `test.py` lists them. The published crop areas show which file is right:

| Corners | Published crop areas, 4,104 | More than 1 m2 off | Largest difference |
|---|---|---|---|
| `layer.zip` | all agree | 0 | 0.000075 m2 |
| `watersheds.json` | | 210 | 195 m2, about two pixels |

These areas are on the sphere that the CoRE Stack uses, computed in `test.py` from the proved pixels.

## What is proved

About the code, for every grid and outline of whole numbers:

- **Exactly the pixels.** When the answer is a window, it has a pixel exactly when the pixel belongs to the outline by the definition. This holds for every row and column of the grid, inside the window and outside it (`Outline_window.exact`).
- **Refusals are true.** There are three, and each names corners of the outline: two that lie more than 40,000 pixel widths apart, two more than 40,000 heights apart, or one about 10^12 pixels from the start of the grid. There is no other answer, so an outline without such corners is not refused.
- **The map.** `Outline_map.map` gives one row for each row of the window, each as wide as the window. For every row and column of the grid, the code is the one that `Zone.meaning` gives for the value of the raster in that place, and 15 when the pixel does not belong to the outline (`every_pixel`). A pixel of the outline beyond the raster has code 14, no data. A raster is taken exactly when it has as many bytes as pixels.
- No index is out of range, no number overflows, and the loops end.

About the definition:

- A rectangle has the points from its west and south edge up to, and without, its east and north edge (`rectangle`). One along the sides of pixels has the pixels between them, also when each side is moved by less than half a pixel, so the centre is exactly in the middle (`pixel_rectangle`).
- Drawing a ring the other way (`backwards`), starting it at another corner (`start`), giving the first corner again at the end (`closed`) or adding a corner on an edge (`corner_added`) changes nothing.
- Moving outline and grid together, or writing them in another unit, changes nothing (`moved`).
- A ring cut along a line from corner to corner: each of its pixels is in exactly one of the two pieces, and no other pixel is in one (`cut_pixels`; `cut_level` for horizontal lines, about points). The line may run through centres. Two outlines with any number of rings and parts, on two sides of a line that is not horizontal, share no pixel (`apart`). A chord anywhere splits a ring into two, and a point is in the ring when it is in exactly one of them (`chord`).
- A hole takes out exactly its own points, for rectangles (`hole`). Two outlines put together have the points of both (`together`).

## What is not proved

- Reading the TIFF, the shapefile and the JSON, matching the two files, and taking binary numbers apart.
- That the grid given to the program is that of the raster. The size of the raster is checked, its position is not. `run.ml` takes both from one file.
- The ground area of a pixel, which `run.ml` works out in the same way as `../areas/run.ml`.
- That `String.length`, reading a byte and `Char.code` are functions of their arguments. They are declared as total in `outline_map.ml`, and Vox takes that on trust. So are the Vox compiler, Z3, and the run-time system with its `Bigint`.

## What the contracts do not say

- Nothing is said about whether an outline is sensible. A ring that crosses itself has the pixels of the even-odd rule. Watersheds that overlap both have the pixels in the overlap: this happens for 2 pixels in Chintamani.
- That no pixel is lost between two outlines is proved for one ring cut by one line. For watersheds that share a longer border it follows only if each uses the same corners along it, and it is not stated as a theorem.
- The window is not proved to be the smallest one. In Chintamani it is the same as that of `class-areas clip`.
- The later stages do not use this folder. `Zone.rows` is what `../areas` takes, so its contract and `map_right` can be used together. [`../whole`](../whole/README.md) starts from one array of values with -1 outside, and proves that its `Zone.rows` agree with it. To join them, it has to take the map instead.

## Rasterio and GDAL

The CoRE Stack takes the pixels of a watershed with `rasterio.mask.mask` and `geometry_mask` in their usual setting (`computing/local_compute_helper.py`), and that is GDAL's polygon filling: the centre of the pixel, even-odd in a part, parts put together. `test.py` and small cases with GDAL 3.12.2 show where it differs from the definition here:

- A centre exactly on a slanted or vertical edge goes to the outline in the west. Here it goes to the one in the east.
- A centre exactly on a horizontal edge belongs to the outlines on both sides. A square of 24 rows cut level through a row of centres gives these 24 pixels to both halves. So GDAL can count land twice.
- GDAL works with rounded numbers, so a centre within the rounding of an edge can fall on either side.

None of this happens in Chintamani: no centre lies exactly on an edge, and all pixels agree. `computing/clart/rasterize_vector.py` uses `all_touched=True`, which is another rule, for lithology and drainage density. What Earth Engine does was not looked at.

## Tests

- Chintamani, 114 watersheds, nine years: the files are byte for byte those of `class-areas clip`, 260,333,541 values, and the table of areas is that of `class-areas ellipsoid`. Rasterio gives the same 14,565,718 pixels.
- 300 random outlines with corners on centres, rings that cross themselves, holes, slivers, repeated corners, and parts that touch or overlap: 270,000 pixels, 8,971 of them with the centre on an edge. None differs from an exact count in Python, nor from `class-areas clip`. Rasterio agrees wherever the centre is on no edge, and differs in 6,112 of the 8,971 others.
- The same outlines on the grid of the maps, with corners within rounding of the centres: none differs from the exact count, and rasterio differs in 763 pixels.
- 300 squares cut by a line: no pixel is lost or given twice.
- `edges.ml`: known answers for ties, holes, parts, empty and flat rings, the largest window and one more, a comb of 2,000 teeth and stairs with 320,000 corners, maps beyond the raster, and numbers that are refused.
- `breaks.py`: 50 mistakes in the code, in the definition, or the same one in both. The last kind has to break a law. All are rejected: 47 with a counterexample, 2 without a proof, and 1 where the solver reaches its limit, so that one is not refuted.

## Limits and speed

A window has at most 40,000 rows and 40,000 columns, as in `../areas`. The time for the pixels grows with rows times edges, because each row looks at all edges, and with the square of the number of crossings in one row, because they are sorted by insertion. Chintamani has 57,022 corners.

On a Mac mini (M4 Pro) with other work running, one thread: the outlines of 114 watersheds take 0.6 to 0.7 s, and painting the nine maps 5.8 to 7.1 s. The whole run takes about 7 to 8 s, and `class-areas clip` 3.4 s. Nothing has been tuned.

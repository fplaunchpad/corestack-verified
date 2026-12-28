# A plain program for the shapes of water bodies, and for grids and tables

It follows the words of `experiments/coverage/shapes/rule_1.md` and `rule_2.md` of 29 December 2026 and nothing else. The files that the words link to were not opened. It is a test for other programs: it is not verification and proves nothing. All numbers are `int` or `Fraction`. Only the standard library is used, and no code of other folders.

- `rule_1.py`: `repaired` (section 2), `remaining` (3), `largest_at` (4), `identifiers` (5), `census` (6), `merged` (7).
- `rule_2.py`: `grid_cells` (section 2), `crop_share` (3), `joined` (4), `pixel_area` (5), `most_frequent` (6), `soil_on_land` (7), `greenness` (8), `fire` (9), `intervals` (10), `dry_curve_number` (11), `gradient` (12). The marks, the refusals and the areas of what edges enclose come from `rule_1.py`.
- `examples.py`: 230 checks from the worked examples, 7 from other sentences of the words, 2,838 worked out by hand or in another way. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. The usual count is 1,200 for each of 17 kinds and takes about 10 seconds. `FILE` gets the arguments and the answer of each case as JSON, about 10 MB. A comparison can import `cases(seed, count)` and `KINDS`.
- `breaks.py [COUNT]`: 88 mistakes planted in copies in memory, and how many checks see each. It takes 45 seconds.

Run with `.tools/venv/bin/python`.

**Form.** A missing value is `None`, a list that is absent as a whole `'absent'`. `Refused` has the reason as `reason`, and for *Twice* and the faults of a text the number as `place`. What the words call no input is a `ValueError`. Bodies, points, lines and tables are numbered from 1, the body in an identifier and cells from 0, as in the words.

**Limits of size** are arguments that begin with `most_`, with the values of the words as defaults: 10^8 things cannot be tried with real lists. The made-up inputs give such an argument only where it is lowered, to exactly the size of the input or to one less. A program with fixed limits has to leave these cases out.

**How areas are found.** The plane is cut into level strips at each corner and at each place where two edges cross. In a strip no two edges cross, so between two neighbours lies one piece, and its area is exact. No section asks for a number that is not a fraction in a way that needs growing precision: distances are compared by their squares, and the root in section 12 of rule 2 is found from the whole root of a whole number and then checked with the two unequal sides of the words.

## Where the words left room

After this list was written the words were settled in points 1 to 8, as they are read here.

In the order of how likely two readers differ. "Read" is what this program does.

1. **Nothing known, and the sums of `part`** (rule 2, section 9). "Each figure is over the pixels where its own number is known, and is missing when there is none." The fifth figure of the answer is a sum over the pixels with known `days`. Read: it is 0 when there is none, and so is the sum of all `part` without a pixel, since the sentence stands with the three figures of the rule. For the pixel `10: missing 7 missing` of example 9.4 the other reading gives missing. Example 9.7 does not settle it.
2. **`uid` "is left out everywhere"** (rule 1, section 6, step 4). Read: only the column of the census. If the bodies have a column `uid` it stays, with their own value. Bodies `uid` = 7 and a census with `uid` = 8 give a column `uid` with 7. It could be read as no column `uid` in the answer.
3. **Which number *Twice* names** (rule 2, section 4). Read: the place in the list of further tables, with the absent ones counted, as for "the numbers of the absent tables". An absent table and then one with a key twice give *Twice* 2, not 1.
4. **An edge of the outline** (rule 1, section 4, step 2). Read: also an edge of a hole, and an edge that lies within another part. A centre in the middle of a hole of 20 m by 20 m, with a margin of 15 m, is taken. Section 6 says "one of its edges" and is read alike. If only the outer side counts, the pixel is not taken. Example 4.6 cannot tell: that centre is 15 m from the outer side too.
5. **`uid` twice in the census** (rule 1, section 6). Read: *Names*, as two columns of one table have one name. A program that takes `uid` out first accepts it. `uid` also counts for the limit of 1,000 columns and in *Fields*.
6. **"More than 10^9 pixels in both maps"** (rule 1, section 4). Read: of the two together. Two maps of 6 · 10^8 pixels are *Long*, and not when each map is counted for itself. Rows of different lengths are counted as they are, as *Long* comes before *Map*.
7. **Characters** (rule 1, section 5; rule 2, section 10). Read: characters of Unicode, not bytes. A name of 4,000 letters of Devanagari has 12,000 bytes in UTF-8 and is accepted. The order of names is the same by characters and by bytes of UTF-8, but not by the halves of UTF-16.
8. **Two lists of different lengths, one of them too long** (rule 2, section 7). Read: *Long* if either is longer than the limit. 10^9 values and 10^9 + 1 classes are *Long*, and *Map* if the values are what is counted.
9. **The numbers of `lost` and `added`** (rule 1, section 2). Read: each of the three areas is rounded by itself. So `area` + `lost` - `added` can differ by 1 from the area with `odd`, and `same` can be false while both are 0, as for a figure of eight of two units.
10. **Known values that are different** (rule 2, section 4). Read: as texts. `1` and `1.0` are in doubt. An empty text is a known value, and an empty key a known key.
11. **The number of years** (rule 2, section 6). Read: Y is an argument of its own, so that no year can be refused without a pixel. A pixel that has not Y classes is no input.
12. **No part, by `whole`** (rule 2, section 2). Read: one shape without cells and with `left` missing, as in example 2.8. With `parts` a part without a corner is such a shape too, and keeps its place in the list. With `fill` this is also a part whose first ring is empty, whatever its holes are.
13. **Things** (both rules). Read: each outline counts as one, also a single one, and in section 2 of rule 1 each point of the list. The census points are not among the things of section 6, as they have their own limit.
14. **Rings that are odd.** Accepted as they stand: a corner twice, the first corner again at the end, no area, sides that cross. A part whose first ring is empty has the points of its holes with `odd`, and none with the others.
15. **A `size` of a body that is missing, a missing weight in `drop`, a missing Y** and the like: the words name no missing value there. Read: no input, and not refused.

**Where the words point to a proved folder.** What the words say themselves was enough for every section. It is not enough for whoever makes the inputs: which point is the centre of a body for `kx` and `ky` (rule 1, section 4), the area on the ellipsoid (section 3), the size of a census point (section 6), and T from heights (rule 2, section 12).

## Do the words fit each other?

No worked example disagrees with its rule. The sentence that two outlines touch exactly when edges meet or a corner of one belongs to the other is used as it stands. For rectangles it was compared with the overlap of their sides. These are gaps in the examples:

1. Rule 1, section 2: none has two holes, or an area that is a half of a cm².
2. Rule 1, section 4: none has two maps with different grids, or `kx` and `ky` that differ.
3. Rule 1, section 6: none has bodies with `uid`.
4. Rule 2, section 2: none has a hole that reaches beyond the outer ring, where `keep` and `fill` have different grids.
5. Rule 2, section 4: none has an absent table before one with a key twice, or three tables with one column.
6. Rule 2, section 6: none has a latest year that voted for no leader, with a tie.
7. Rule 2, section 11: only 7.00 and 55.00 give a half, 3.125 and 34.375. The words give 3.13 and 34.38, and no example has them.

Not checked, as they need data or another program: what the library GEOS does, the bodies of Chintamani, and the lengths in EPSG:7755.

## What the made-up inputs reach

Each name in the lists of `made_up.py` is reached with the seeds 1, 2 and 3 at the usual count. These are: every number of the input at its least and largest value, one below and one above; each limit of size, just enough and one too many; ties of two and of three or more; halves in each quotient; each form of ring and outline; each reason to refuse; and every pair of reasons of a section. Every fourth case is refused on purpose. A case for a pair is made again until both reasons hold, and this is checked with a switch in `refuse_first` that lists all reasons that hold. For each argument there are cases in which another value gives another answer. For `twice` this is a refusal, as it does nothing else. `Y` of section 6 cannot be changed alone.

Not reached:

- **Long inputs**: 10^8 things, 10^9 pixels, 10^7 cells, tables with more than about ten lines. The limits of the words themselves are only the defaults, and no test reaches them, except *Large* in example 2.10 of rule 2, the 100 years and the 10,000 characters.
- **Shapes like real ones**: rings have at most about ten corners, on a grid of 7 by 7 places. Corners that almost meet, or edges that are almost in line, are rare.
- **Crossings at many places at once**: at most a few edges run through one point.
- **Three or more reasons in one input**, but for two chains in `examples.py`. Pairs of two ways to one reason come only by luck.
- **Data like real data**: most values are drawn near the limits.

## Can the checks fail?

`breaks.py` plants 88 mistakes. `examples.py` sees all of them, 61 already by the worked examples of the words. `made_up.py` sees all of them with 800 cases of each kind, three of them in two cases only, so a comparison should use the usual count and not a small one. Several were first seen by no test, and inputs were added for them. The mistakes were chosen by the writer of the program, so a misreading of the words is not among them.

Some answers are found in another way too: the turns times the area against the signed area of a ring, for rings that cross themselves in any form; all areas again with the axes exchanged; rectangles by counting squares; the shares of all cells against the area of the shape; labels of intervals value by value. These tests share the list of edges with the program.

## What a comparison with this program cannot show

That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree. If both writers misread a sentence in the same way, they agree too. Where a point of the first list is read in another way, the two programs differ, and then the words have to be settled, not only the programs.

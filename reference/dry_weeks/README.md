# A plain program for the onset, the deviation of the rain, and the drought layers

It follows the words of `experiments/coverage/drought/rule_1.md` and `rule_2.md` of 28 December 2026 and nothing else. The files that the words link to were not opened. It is a test for other programs: it is not verification and proves nothing. All numbers are `int` or `Fraction`, and distances are compared by their squares. The words ask for no root, sine or other real function, so no bounds are needed. Only the standard library is used, and no code of other folders.

- `rule_1.py`: `regions` (section 2), `onset` (3), `deviation` (4), `class_of_deviation` (5), `zone` and `older_onset` (6, steps 1 and 2).
- `rule_2.py`: `pixels_of` and `area_on_plane` (section 2), `figures` (3), `stored` (4), `mask_of` (5), `map_from_tiles` (6), `weeks_of_classes` (7), `most_frequent` (8), `causes` (9). *In the outline*, the area of an outline and the rounding come from `rule_1.py`, as the words say. A mistake there is in both.
- `examples.py`: 110 checks from the worked examples, 22 from other sentences of the words, and 255 worked out by hand, with every reason to refuse and the order of the reasons. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. The usual count is 1,500 for each of 14 kinds and takes 15 seconds. `FILE` gets the arguments and the answer of each case as JSON, about 100 MB for the usual count.

Run with `.tools/venv/bin/python`. `Refused` is raised where the words refuse, with the word of the list as its text.

## Where the words left room

All are settled in the last section of each rule, as they are read here. In the order of how much they can change an answer. "Read" is what this program does.

1. **A watershed that `last` leaves without pixels** (rule 2, section 2, step 4). The rule said that it gets the pixels that an *edge* enters, so a large one under a later one lost its middle. The rule was corrected after this: it has all pixels that it touches, its middle included, as in CoRE Stack's code. This program follows the corrected words.
2. **The part of the grid is a part of the question** (rule 1, sections 2 and 3). The nearest cell with a region is looked for in the part only, and the box of 21 by 21 cells is cut at the edge of the part. So another part gives other regions and other days for the same cell. Section 3 says it, section 2 does not. Read: the part only, in both. A caller needs at least 10 cells more on each side for the box. For the nearest region no margin is certain to be enough.
3. **A watershed that is partly outside the grid** (rule 2, section 2). If the centres inside it are all beyond the grid, does it have "at least one pixel after step 2"? Read: no, only pixels of the grid count. So it gets the touched pixels at the edge of the grid, with the mark 1.
4. **`ratios` with `strict`, and one cell with a normal of 0** (rule 1, section 4). Its q is missing, though no rain is. Read: then the whole answer is missing. The CHOICE speaks of cells without data only, and a reader could leave this cell out.
5. **The day when no bin reaches the limit** (rule 1, section 6, step 5). Bin 18 is taken with `passed` 0. Read: the search for a rise is done there too, so the day can be 127 to 131, or 132 with `on`. Example 4 has no rain there and does not settle it. "It is 18" could also mean day 127 at once.
6. **`day` = `on` without a rise.** Read: day 7i + 1, the same as with `before`. The words say so, but no example does.
7. **An outline without width on a line of the grid, with `reach` 0** (rule 2, section 5). The first column and the first after the last are the same. Read: a part with 0 columns and an empty mask, not refused, though the outline lies on the sides of pixels.
8. **A ring with one corner** (rule 2, section 2). Read: "the last to the first" gives an edge from the corner to itself, so the pixel around it is touched. It could also have no edge.
9. **Arguments that a figure does not use** (rule 2, section 3). Read: `times` is checked for the median too, and the weights for the ratio. The second values are checked only for the ratio.
10. **Values that have no effect.** Read: they are refused all the same. So corners of an area with code 0, labels and windows before the onset, all windows without an onset or with `crop` 0, and rain in the years after the season are all checked.
11. **`x0` and `y0` of the mask** (rule 2, section 5). *Grid* there names only `s`. Read: any whole numbers are taken. A proof with numbers of a fixed size needs a limit. Section 1 calls it "the corner" of the grid, so *Corner* could be meant too.
12. **The class of the area sown** (rule 2, section 8). It stands under "beside it", without a form of the input or a refusal. Read: `class_of_sown` takes the exact percent or missing, and 33.3 is 333/10. So exactly a third is class 2. It is not part of `most_frequent`.
13. **Lists that do not fit together.** For the figures of a group no reason covers a list of values that is longer than the list of groups. The program stops with an error. In rule 1, section 3, a number of years of rain or of stations that is not `Y` is read as *Days*, and in section 4 a cell without `P` past years too.
14. **A number that is not whole** where a whole one is asked for. Read: it is refused by the reason for that number. A name of an argument that the words do not have is an error of the caller and not a refusal.
15. **What is given beside the answer.** `causes` also gives the 25 labels, and `deviation` the exact q. In a season that is no drought year no lists are given, not empty ones.

## Where the words do not fit each other

1. **Rule 1, section 2, example 1**: "The third cell is 2 columns from both, and takes the northern one". There is no tie. The third cell of the first row has the squares 0 + 4 = 4 to the first cell and 4 + 1 = 5 to the last. It has code 4 because it is nearer. The regions of the example are right. But no worked example has a real tie. By rows or columns alone, whichever is larger, there would be one, so the sentence can lead a reader to another distance. "The last" is the last cell of the part, not of the row.
2. **Rule 1, sections 1 and 2**: 4,000 rows of 1/20 degree from 50° north end at 150° south. Rows from 2,800 on lie beyond the pole, and *Place* accepts them. No area can hold them. The row 3,999 may be meant as another number.
3. **Rule 2, section 2, CHOICE `claim`**: it did not fit step 4. It does since the correction (point 1 of the list above).
4. **Rule 2, section 2, after step 4**: "these are all pixels that share more than a side with the watershed". A touched pixel need not share any area. Example 5 has a line that touches a pixel, and the edges of two equal rings touch pixels though the outline is empty.
5. **Rule 1, section 3, step 6**: "rounded once". `K` + `T` could be rounded before the comparison without any change, as `K` is whole. This is no fault, and two programs may differ there.
6. **Rule 2, section 9, step 7**: the level of the area sown never settles the order, as it is one level for the whole season.
7. **Rule 2, section 9, examples 2 and 3** leave out numbers. "Two such windows" can be like the first three or like the fourth of example 1. Both give the same answer. In example 3 the SPI of the windows without `spi` is taken as 0.

## What the made-up inputs reach

Each name in the lists of `made_up.py` is reached with the seeds 1, 2 and 3 at the usual count: branches, values at each limit, ties, missing values, each reason to refuse, each value of each argument. For each argument there are cases in which another value gives another answer. Two faults in one input occur in about 650 cases, so the order of the reasons is tried. Among the large inputs are 120 years, 1,000 cells in a row, a grid of 100,000 by 100,000 pixels, a mask of 100,000 columns, corners at 10^23, and the largest rain, weights, values and areas.

Not reached:

- **Long inputs**: 1,000 by 1,000 cells, 100,000 rain cells, 10,000,000 members, 1,000,000 watersheds, tiles of 10,000 by 10,000. `examples.py` has 1,000,000 groups, but without members. On the grid of 100,000 by 100,000 all watersheds are near the north-west corner.
- **All the largest numbers at once.** `examples.py` checks only that the largest sums, as of 120 years with 10^12 on every day, are accepted. Programs with numbers of a fixed size need a test of their own.
- **Shapes like real ones**: outlines of thousands of corners, with many digits. The rings have at most 6 corners.
- **Data like real data**: the rain and the indices are drawn at random near the limits.
- The helpers `date_of`, `day_of_year`, `read_back`, `class_of_sown`, `windows_with_a_one` and `as_text` are not in the made-up inputs.

## Can the checks fail?

99 changes were planted in copies of the two files, one at a time: limits that are off by one or on the wrong side, ties, orders, roundings, missing values, and steps left out.

- Three of them turned out to give the same answers always: rounding `T` before the comparison, counting the labels before the onset (they are 0), and leaving out the case where an edge meets a square in one point (its ends and the corners of the square find it).
- Of the other 96 `examples.py` sees all. Nine of them were seen only after checks had been added for them. The worked examples of the words alone miss 38: among them the ties of section 2, the 10 cells to each side, equal areas, `own`, and the exact limits of the levels in section 9.
- The made-up inputs with 300 cases of each kind see 94. They miss the day of the year in a leap year, which no answer has, and a year after the season without a Kerala day. With the usual count they see the second too.

The area of an outline and the mask were compared once with the library shapely, on 1,072 made-up shapes and 57,411 pixels. All areas agree, and all pixels but 4,122 whose distance is the reach to within 10^-9, where shapely cannot decide. The test for *in the outline* was shared there. That run is not part of this folder.

## What a comparison with this program cannot show

That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree.

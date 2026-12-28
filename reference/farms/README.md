# A plain program for the outline, the farms, their crops, and the water and drought of a farm

It follows the words of `experiments/coverage/farms/rule_1.md` and `rule_2.md` of 28 December 2026 and nothing else. The files that the words link to were not opened. It is a test for other programs: it is not verification and proves nothing. All numbers are `int` or `Fraction`. Only the standard library is used, and no code of other folders.

- `rule_1.py`: `tehsil` (section 2), `farms` (3), `crop_year` (4), `crops` (5), `windows` (6).
- `rule_2.py`: `one_map` (section 2), `corrected` (3), `adequacy` (4), `droughts` (5), `moderate_and_severe` (6). `M`, `Refused` and the checks of numbers come from `rule_1.py`.
- `examples.py`: 62 checks from the worked examples, 21 from other sentences of the words, and 234 worked out by hand, with every reason to refuse and the order of the reasons. All agree.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. The usual count is 1,500 for each of 10 kinds and takes 6 seconds. `FILE` gets the arguments and the answer of each case as JSON, 44 MB for the usual count. A comparison can import `cases(seed, count)` and `KINDS`.
- `breaks.py [COUNT]`: 35 mistakes planted in copies in memory, and how many checks see each. It takes 50 seconds.

Run with `.tools/venv/bin/python`. `Refused` is raised where the words refuse, with the word of the list as its text. A missing number is `M` = -10^18, as in the words.

**The form of the answers.** The words give no form where an answer is not a number. `crop_year` gives `None` when there is no year. `crops` gives one tuple for each line, in the order of the words, with places from 1. `corrected` gives the exact values too, as `W` and `W_year`, since section 4 takes them. `adequacy` takes these two under the same names.

**How the squares are looked for.** A square without an edge in it is all land or all not land. So for a point that is not land, only the edges matter. For each edge, the centres of the squares that meet it are a closed region with straight sides. The point is outside when these regions leave a part of the box of all possible centres free. The program cuts this box into upright strips at every place where the sides begin, end or cross. Within a strip nothing changes, so one line through it settles it.

## Where the words left room

In the order of how much they can change an answer. "Read" is what this program does.

1. **The units of the MAI of the year** (rule 2, section 4, step 6). The quotient is "of the water of the year and `petyear`". The corrected year is in 10^-14 mm and `petyear` in 10^-4 mm, so taken literally the quotient is 10^10 too large, and nearly always cut to 1. Step 2 has the factor 10^10 and step 6 does not. Read: both in the same unit. Example 12 does not settle it, as its `corrected` answer is 10,000 either way. An example below 1 would.
2. **The exact corrected year is not always a whole number** (rule 2, sections 1, 3 and 4). Section 1 says that every input is a whole number. With `scale` the year is S · D / T, "exact", and section 4 takes it as an input. Read: `W_year` can be a fraction, and *Year* accepts one. A program that takes whole numbers only needs a rounding that the words do not give, or S · D and T apart. A rounding could move the MAI of the year by one at a half.
3. **A window that begins before 1 July** (rule 1, section 6). It gets the land cover of the crop year with the number of its calendar year. For a window from 1 January 2018 that is the crop year that begins in July 2018, half a year later. Read: as the words say. The only example that gives the land cover begins on 1 July. Two windows can have the same year (from 1 January and from 31 December 2018).
4. **Values that have no effect are checked.** This is said for section 5 of rule 1 only. Read: everywhere. So `inside` with `cut` = 0, records outside, `aetyear` with `corrected`, the corrected year with `band`, and MAI in years that do not count are all refused when out of range.
5. **A missing time or crop** (rule 1, sections 4 and 5). `M` is not between the limits. Read: refused as *Time*, though section 3 allows a missing `when`. So a period without an end is an error for the whole input, not one prediction that is left out. For a crop, "none" is 0, and `M` is refused.
6. **`aet`, `W` and the corrected year need not fit together** (rule 2, section 4). They are inputs of their own, and nothing is refused when W is there and AET is not, or when the corrected year is there and no month is. Read: each is used as given.
7. **What is left out in step 1 is not counted in step 2** (rule 1, section 3). A record with `farm` 0 and `inside` 0 is not among the "left out in step 2" with `cut` = 1. Read: so. No example has such a record. The CHOICE says "how many there were", which could be read as all of them.
8. **Farm 0 is one of the farms with more than one record** with `blank` = `one`. Read: yes. Example 3 agrees.
9. **Crop years outside the times that are allowed** (rule 1, section 4). A period in early 1900 has the crop year 1899. Read: 1899 is an answer, the only one before 1900. A program with a table from 1900 on would differ.
10. **"The smaller `start`"** (rule 1, section 5). With an equal overlap and an equal `s1` the start of the whole period counts, also when it lies before the crop year. Read: so. It could be the start of the part that is in the year.
11. **By `pixel`, a value that is not there in the chosen map** (rule 2, section 2). Read: `M` and place 0, although the pixel has a map. "Without a value that is `M` and 0" says it. A value such as -1 with `zero` is not given out either.
12. **`K`, `B` and `P`** (rule 2, section 2). Read: `K` is the number of maps, and `B` and `P` are arguments, so a map without bands is *Map* and `B` = 0 is *Size*. If they are taken from the first map, *Size* and *Map* can change places.
13. **"Crosses"** (rule 1, section 2). An edge "counts when exactly one of its ends is strictly north of the ray". It must also meet the ray, so lie east of the point. Read: both.
14. **Rings that are odd** (rule 1, section 2). Accepted as they stand: a corner twice, the first corner again at the end (so two different corners can make three), no area, sides that cross. The same ring twice in one part leaves only its edge as land. In two parts or two watersheds it is land.
15. **The edge of the earth** (rule 1, section 2). Read: squares can go beyond 180 and 90 degrees, and nothing joins at 180. The plane is flat.
16. **Which ratios above 1 are counted** (rule 2, section 4). Read: of months only, with the water that `water` names. The year is cut too and not counted.
17. **The limits of a class with `rounded`** (rule 2, section 4). Read: MAI / 10,000 is compared with 1/4 and 1/2 in the same way, so 2,500 and 5,000 are in the drier class. The examples agree.
18. **A number that is not whole** where a whole one is asked for. Read: refused by the reason for that number. A name of an argument that the words do not have is an error of the caller. No reason is given for a wrong `cut`, `blank`, `first`, `low`, `by` and so on, while a wrong `need` and `dry` have one.
19. **The number of inputs** has no limit in rule 1, nor has the number of corners. A proof with numbers of a fixed size may need one. The limit of the corrected year, 2 · 10^19, is above 2^64.
20. **"The date that two windows share is taken from the earlier one"** (rule 1, section 6). It has no effect here, as only the dates are given.

## Do the words fit each other?

No worked example disagrees with its rule. What does not fit is in points 1 and 2 above. These are gaps in the examples:

1. Rule 1, section 5, example 2 gives no answer for `sure`. It would be the fifth, and no worked example has a tie under `sure`.
2. Rule 1, section 3: no example is settled by `area`.
3. Rule 2, section 2: no example has `mark` with `pixel`.
4. Rule 2, section 4: no example has a year with `corrected` that is below 1, and none counts the ratios above 1.

The table of rule 2, section 3, was compared with its formula by exact bounds of the root of 3. All 12 numbers agree. Not checked, as they need data or another program: the areas in Chintamani, and the numbers for 36,000 made-up years.

## What the made-up inputs reach

Each name in the lists of `made_up.py` is reached with the seeds 1, 2 and 3 at the usual count: branches, both sides of the limits, ties, missing values, each reason to refuse, each value of each argument. For each argument there are cases in which another value gives another answer. Two faults in one input occur in each kind, about 900 times in all. In a few of them the second fault takes the place of the first. Among the large inputs are 1,000 years, 100 maps, 100 bands, corners at the edge of the earth with `t` = 10^12, and the largest areas, crops, rates and years.

Not reached:

- **Long inputs**: 10^8 pixels, many thousand records, watersheds with thousands of corners. The rings have at most 6 corners. The time of `tehsil` grows at least with the square of the number of edges near a point.
- **Shapes like real ones**: watersheds that share a border with small gaps and overlaps along it.
- **Data like real data**: most values are drawn near the limits.

## Can the checks fail?

`breaks.py` plants 35 mistakes. Both tests see all of them, `made_up.py` with only 60 cases of each kind. Seven are seen by a single check of `examples.py`. Two are seen by a single one of those made-up cases: the length in place of the overlap, and predictions that are not usable and not checked. So a comparison should use the usual count and not a small one. The mistakes were chosen by the writer of the program, so a misreading of the words is not among them.

The squares have three tests of their own in `examples.py`. With sides along the axes all possible places are tried in another way. For other shapes no free square found by trial is missed. The answer stays when the axes are exchanged or turned round, or all is moved. These tests share the test for land and the list of edges with the program. The blocked regions were also compared once with the library shapely, on 4,000 made-up outlines and 13,963 points that are not land: no difference. That run is not part of this folder. It too took the test for land from here.

## What a comparison with this program cannot show

That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree. Where a point of the first list is read in another way, the two programs differ, and then the words have to be settled, not only the programs.

# A plain program for trees, patches, fringes, trees among shrubs, canopy and change

It follows the words of `experiments/coverage/trees/rule.md` and nothing else. It is a test for other programs: it is not verification and proves nothing. All numbers are whole numbers or fractions, and distances are compared by their squares. Only the standard library is used, and no code of other folders. Written on 28 December 2026.

- `trees.py`: `sides_of_rows` (section 2); `trees_of_classes`, `trees_of_years`, `trees_on_25m`, `trees_of_glc` (3); `patches`, `change_of_patches` (4); `context`, `context_of_years` (5); `canopy`, `overall_change` (6). `Refused` is raised where the rule refuses the input, with the reason.
- `examples.py`: the 22 worked examples, numbers from the text, and refusals, 179 checks. All agree.
- `made_up.py [FIRST [COUNT]]`: made-up inputs, with counts of what they reach. 11,000 cases take 25 seconds. `case(seed)` gives the name of a function and its arguments, ready for JSON, and `answer(name, args)` the result or `['refused', reason]`.

Run with `.tools/venv/bin/python`. Each pixel looks at every place of its ring or circle, so the program is for small maps.

**The only real functions** are the sine, pi and roots in `sides`. Pi has two fractions around it, 10^-50 apart. The series of the sine is cut so that the sine lies between two sums, less than 10^-40 apart. The square of a side then lies between two fractions, and its nearest whole number is found with `isqrt`. If the two ends gave different numbers the program would stop.

## Where the words left room

`?` is `M`. The first three can matter most.

1. **The mm in a degree.** The rule names section 2 of another rule, which was not read. Read: the ellipsoid WGS84, at the latitude of the centre of the row. All sizes and counts of pixels in the rule fit. Other reading: a sphere with 111,319.49 m in a degree. At 35° a pixel of 30 m in degrees is 24,602 by 29,898 mm here and 24,575 by 30,000 there, and the circle changes from 37 to 41 pixels above 27.2° and not at 27.1°.
2. **Three years and 25 m: which comes first.** Not said. Read: each step takes maps of classes, and this program does not chain them. With `tree`, one row, years `6 7`, `7 6`, `6 6`: years first gives 1, 25 m first gives 0.
3. **`clash` = `order` is "lines 1 to 5".** The list has 8 lines, and only line 7 names `clash`. Read: lines 6 and 8 hold with `order` too. `loss` ?, `gain` 4, `order`: ? here, and 2 by lines 1 to 5 alone, which is what the code does. So no argument gives the answer of the code for a gap.
4. **Line 6 after a contradiction.** Read as written: it replaces the loss of line 3. `loss` 3, `gain` 1, `health` ?, `name`, `order`: 5. Other reading, only where nothing else is known: -2.
5. **"Its circle" of a shrub.** Read: the circle with the sides of the shrub's own row. Other reading: the tree's circle holds the shrub. Rows `7 7 7`, `12 6 12`, `7 12 7`, all 30 m wide, the last row 40 m high and the others 30 m, `circle` 30 m: the lower shrub has 0 here, and 2 by the other reading. On real grids the sides of near rows differ by some mm, so this is rare.
6. **"An `M` of the line above", for a shrub.** Read: also a place beyond the grid with `outside` = `open`, as the definition of "among shrubs" says. A map of one shrub with `circle` 30 m: ? here, and 0 if only pixels of the map count.
7. **0 in a vote of `class`.** Read: 0 becomes `M` before the vote. Years 0, 6, ?: `M` is there twice, so ?. If 0 and `M` were two classes, the middle year would give 1.
8. **Range of the numbers of GLC.** Read: any whole number is taken, as "every number that is not a class is `M`". -5 gives ?, and by section 7 alone it could be refused.
9. **Values that no line uses.** Read: they are refused too. Density 3 where there are no trees: refused, and by the other reading `N`. `N` as an input is refused everywhere but in GLC.
10. **`width` where only the size is wanted.** `patches` gives size and ring together, so a `width` of 0 refuses the sizes too.
11. **Columns in example 11** are counted from 1, while section 2 counts from 0. "The rest is ?" is read as the rest of the trees: the column without trees has 0.
12. **Order of the reasons.** With two faults in one input either reason may be given. Compare that an input is refused, not why.
13. **Limits of the grid in degrees.** Read: a centre of a row beyond 90°, a step of 0 or less, or a side outside 1,000 to 1,000,000 mm is refused.

Not a different reading, but worth knowing:

- **A half never happens in the circle.** `n` is always odd, as each place but the middle has its opposite. So "a half is not enough" decides nothing, and no test can tell `>` from `>=` there.
- **5 in the overall change** comes from `health` 5 and from missing health with `name`. The result does not tell them apart.
- **With `join` 4**, two patches that touch at a corner with two gaps beside it have ring ? there. This is right: if a gap is a tree they are one patch.

## What the made-up inputs reach

All 185 names in the list of `made_up.py` are reached by the 11,000 cases of the default run: each branch, each word of each argument, areas equal to `least` and 1 beside it, one mm more or less of `width` and `circle` that changes the result, ties, and each reason to refuse. Of the 8 lines of the overall change, all 29 sets that can meet are reached.

`examples.py` was tried on 46 copies of `trees.py` with one planted mistake each, and finds all of them. Six of them were found only after checks had been added.

## What a comparison with this program cannot show

- That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree.
- That a proof is complete, or that inputs that were not tried agree.
- Anything about large maps. The random maps have at most 13 rows and columns. Overflow, speed and memory for up to 1,000,000,000 pixels, and patches with a large area or a long winding path, need other tests. That exactly 1,000,000,000 pixels are accepted was not run.
- That `a` is right: areas are taken as given, and `native/ground` is not checked. The made-up areas are width times height.
- That WGS84 is what the other rule says. A difference of 1 mm in `w` or `h` points there first.
- The hand-over to the areas in section 7, the tables for Chintamani, and the area of a drawn ring. None of them is computed here.

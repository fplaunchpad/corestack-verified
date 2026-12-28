# A plain program for trees, patches, fringes, trees among shrubs, canopy and change

It follows the words of `experiments/coverage/trees/rule.md` and nothing else. It is a test for other programs: it is not verification and proves nothing. All numbers are whole numbers or fractions, and distances are compared by their squares. Only the standard library is used, and no code of other folders. Written on 28 December 2026, and brought in line with the rule of the same day in which the first list of unclear places was settled.

- `trees.py`: `sides_of_rows` (section 2); `trees_of_classes`, `trees_of_years`, `trees_on_25m`, both steps in `trees_of_years_on_25m`, `trees_of_glc` (3); `patches`, `change_of_patches` (4); `context`, `context_of_years` (5); `canopy`, `overall_change` (6). `Refused` is raised where the rule refuses the input, with the reason.
- `examples.py`: the 25 worked examples, numbers from the text, and refusals, 210 checks. All agree.
- `made_up.py [FIRST [COUNT]]`: made-up inputs, with counts of what they reach. 12,000 cases take 25 seconds. `case(seed)` gives the name of a function and its arguments, ready for JSON, and `answer(name, args)` the result or `['refused', reason]`.

Run with `.tools/venv/bin/python`. Each pixel looks at every place of its ring or circle, so the program is for small maps.

**The only real functions** are the sine, pi and roots in `mm_in_a_degree`. Pi has two fractions around it, 10^-50 apart. The series of the sine is cut so that the sine lies between two sums, less than 10^-40 apart. The square of `kx` or `ky` then lies between two fractions, and its nearest whole number is found with `isqrt`. If the two ends gave different numbers the program would stop.

## Where the words left room

`?` is `M`. None of these changes a result for inputs that are in range.

1. **Range of the numbers of GLC.** Read: any whole number is taken, as "every number that is not a class is `M`". -5 gives ?, and by section 7 alone it could be refused.
2. **Values that no line uses.** Read: they are refused too, as "the whole input" is. Density 3 where there are no trees: refused, and by the other reading `N`. `N` as an input is refused everywhere but in GLC.
3. **Latitudes.** Read: "from -60 to 60" is a range, so a grid with the centre of one row at 60.01° is refused, and 60° is not. Other reading: the formulas are only described for these, and others are up to the program. A step of 0 or less, and a side outside 1,000 to 1,000,000 mm, are refused too.
4. **`width` where only the size is wanted.** `patches` gives size and ring together, so a `width` of 0 refuses the sizes too.
5. **Order of the reasons.** With two faults in one input either reason may be given. Compare that an input is refused, not why.

Not a different reading, but worth knowing:

- **Just a half at 25 m** can occur without a missing pixel. The rule says "only beside missing pixels", but places beyond the last row or column have no weight either. A grid of one row, `6 7`, has 4 of 8 quarters: 0 with `tree`, and 1 with `class`, by the tie.
- **5 in the overall change** comes from `health` 5 and from missing health with `name`. The result does not tell them apart.
- **With `join` 4**, two patches that touch at a corner with two gaps beside it have ring ? there. This is right: if a gap is a tree they are one patch.

## What the made-up inputs reach

All 190 names in the list of `made_up.py` are reached by the 12,000 cases of the default run: each branch, each word of each argument, areas equal to `least` and 1 beside it, one mm more or less of `width` and `circle` that changes the result, ties, sides with exactly half a mm, and each reason to refuse. Of the 8 lines of the overall change, all 27 sets that can meet are reached. For the chain of part A, cases are counted where 25 m before the years, or the question about trees between the two steps, would give another map.

`examples.py` was tried on 66 copies of `trees.py` with one planted mistake each, and finds all of them. Seven of them were found only after checks had been added.

## What a comparison with this program cannot show

- That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree.
- That a proof is complete, or that inputs that were not tried agree.
- Anything about large maps. The random maps have at most 13 rows and columns. Overflow, speed and memory for up to 1,000,000,000 pixels, and patches with a large area or a long winding path, need other tests. That exactly 1,000,000,000 pixels are accepted was not run.
- That `a` is right: areas are taken as given, and `native/ground` is not checked. The made-up areas are width times height.
- The hand-over to the areas in section 7, the tables for Chintamani, and the area of a drawn ring. None of them is computed here.

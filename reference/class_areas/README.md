# A plain program for areas of classes in a watershed

It follows the words of `experiments/coverage/class_areas/rule.md` and nothing else. It is a test for other programs. It is not verification and proves nothing.

- `areas.py`: `class_areas` is the rule. The tables of section 4 are `streams`, `crops`, `gain_of_forest`, `edge_of_forest`, `trees_among_shrubs`, `tree_classes`, `soil_health`, `any_classes` and `any_classes_any_year`. An input that is refused raises `Refused`.
- `examples.py`: the 19 examples of section 5.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. The default of 10,000 takes about five seconds, 100,000 about half a minute. FILE gets one case on each line as JSON, about 60 MB for 10,000. In an answer, a watershed that is left out has no pixels, and all its numbers are missing.

Run with `.tools/venv/bin/python`. Only the standard library is used.

All 19 examples agree.

## Where the words left room

Steps 1 to 4 left none that changes a number. All but the last two points are about the tables of section 4. In the order of how much they can change an answer:

1. **337, one figure or one for each class.** Read: one figure for all the classes together.
2. **338, share.** Only 337 says "of the whole watershed". Read: 338 has no share.
3. **337 and 338, fill.** Nothing is said. Read: no fill, so a missing class is open. With a fill, `open` would be 0.
4. **338, which classes in which year.** Read: the same classes in each year.
5. **117 and 118, order of the figures.** Read: *ever*; then for each wanted year 8, 9, 10, 11 and 8 or 9; then the intensity of each wanted year. The intensity could also stand beside its year. The numbers are the same, but their places are not.
6. **117 and 118, which years can be wanted.** Read: only years from 2017 to the last one, and the last one is at most 2036, as there are at most 20 maps. The program that builds the table refuses others.
7. **211 and 214, classes that are not in the list**, such as 14 for the land cover at the end. Read: they are in no part. Then the nine parts do not add up to the loss.
8. **A word that is not `all` or `any`, and 8.0 or true as a number.** The rule refuses only numbers out of range, lists of a wrong length and maps that are not there. Read: refused too.
9. **How the inputs are written.** Read: H and D are inputs of their own, so a list can have the wrong length, and a map is a list of rows.

## What the made-up inputs reach

Every branch, limit and refusal in the list that the script prints, with each of six seeds tried. Each fault is put alone into a valid input, and the script checks that it is refused for that reason. Large cases in each run: W, H and D of 1,000,000, the last two also with one more, a grid of exactly 10¹⁶ cm² with an area of 2 × 10¹⁸ and a share of 200,000,000, one with 1 cm² more, and shares within 10⁻⁹ of a half.

They miss:

- **1,000,000,000 pixels.** The largest grid that is worked out has 1,000,000. The refusal above the limit is tried only with lists that are too short as well, so a program without this limit passes.
- **All limits at once**, such as 200 figures of 20 terms with 20 tests. Each is reached alone or with a few others.
- **Many watersheds with pixels.** With W = 1,000,000 only two have any. Small cases have at most six.
- A word that is not `all` or `any`, 8.0 and true are tried but are not in a file, as other languages may not be able to write them.
- Which refusal comes first, when there are several. The answer is the same.
- The maps are not like real ones, so the counts say nothing about real watersheds.

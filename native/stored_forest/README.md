# Evapotranspiration of a pixel from a stored forest

The [rule](../../experiments/coverage/images/rule_8.md) in Vox, sections 0, 1 and 3 with the examples 12 to 20: 26 features from the Landsat values of a pixel and the weather of a day at four cells, the choice of the zone, the walk through each stored tree, the mean, the rounding, and the reason when there is no figure.

**The proof says that the trees are read rightly. It says nothing on whether they are right.** The forest comes from the caller. A forest that was trained badly, for another zone or on other units is walked as faithfully as a good one.

```
native/stored_forest/build.sh                  # proves everything, links the runner and tests it, about 2 min
python3 -I native/stored_forest/lean/check.py  # the comparison with the root, against the real root, some seconds
python3 -I native/stored_forest/against_reference.py 1 5000   # against the program of another author
python3 -I native/stored_forest/breaks.py      # deliberate mistakes, two at a time, about 12 min
```

## Input and output

`native/build/stored_forest/stored_forest IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. The units are those of the rule.

| Part of the line | Words |
|---|---|
| the front | `short a b T0 x1 x2 y1 y2`, with `short` 0 for *none* and 1 for *leave* |
| the zones | how many, and these |
| the weather | the number of images, and for each its time and 17 times 4 numbers, in the order lower left, lower right, upper left, upper right |
| the forests | how many, and for each the zone, the number of trees, and for each tree the number of its nodes and these: `0 value` for a leaf, `1 feature limit first second` for a split, `first` for *at most the limit* |
| the pixels | how many, and for each `x y B1 B2 B3 B4 B5 B6 B7 T` |

The answer is `0`, and for each pixel `number reason zone`, or one number alone: 2 no question is written like this, 11 Size, 12 Scene, 13 Time, 14 Weather, 15 Place, 16 Zone, 17 Tree, 18 Scale.

**Many pixels, one table.** The pixels of a line share the forests, the weather, the time and the field, so a table is read once. On the Mac mini (arm64, others at work on it), with 10 trees of 1,699 nodes and 8 images: 0.03 s for one pixel, nearly all of it for reading and checking the table, and 0.28 s for 1,000 pixels. A line for each pixel would cost those 0.03 s each time.

## What is proved

The definition is the running code: `asked_spec`, `range_spec`, `root_spec`, `forest_spec`, `question_spec`. The second statement is `plain_range`, `plain_forest` and `rule_plain`, and uses only the types of the question. `build.sh` writes the laws out again in `contract.ml`, where nothing of the proofs is used but their results.

- **The answer is right, and it is the only one.** For each line of words, what is given is right by the second statement, and all that is right is this answer (`given`, `no_other`). The refusals are in it, in both directions: refused for the first reason that holds, and only then.
- **The format.** A question that is written down is read as itself, and a line that is read is what is written for its question. Reading and printing of the digits is proved too, from the bytes of a line on.
- **Every walk ends in a leaf.** For a tree that is not refused and any pixel there is a list of nodes that begins at node 0, goes on at each split as the pixel answers, goes only to later nodes, and ends at a leaf (`a_way_ends`). There is one such list (`no_other_way`).
- **The leaf in other words.** The second statement does not walk. It looks at every leaf, and takes the one for which each question on the way from the root is answered as the features of the pixel answer it. There is exactly one (`one_leaf`, `no_other_leaf`).
- **A table that is no tree is refused**: a node that leads to itself, back or out of the table, a feature that does not exist, a node that is named twice or never. The definition halves the list of the names, and the second statement counts the names of each node. For a tree that is taken, each node from 1 on is named once (`named_once`).
- **The root.** `root_at_most` decides by squares. `below_the_root` and `above_the_root` hold it against all fractions on both sides of the real root, in Vox. `lean/Root.lean` proves the same against the real root of Mathlib, for all stored numbers.
- **What a reader expects**: each pixel of a line gets what a question for it alone gives; the number lies between the lowest and the highest leaf of the zone; a quantity of the weather lies between the means of the cells that count; the order of the trees does not matter; an image of another day, a forest of another zone and the zones behind the first change nothing; where *none* gives a number, *leave* gives the same.

`premises.ml` shows that the conditions of these laws are met, with any scale, limit and leaves.

## What holds which hole

| Hole | What holds it |
|---|---|
| Refuses everything | `met_asked` and `met_number`: questions with any number of pixels are not refused, and one pixel has a number |
| Empty after a refusal | `right` asks for the one number of the refusal and nothing behind it |
| Same mistake twice | each constant is in both statements, and `words.ml` has the second one again, sign by sign; `examples.py` has both ends and just beyond. The kind ALIKE of `breaks.py` plants such pairs |
| One direction | each check is an equality of the definition with the second statement |
| Length or outside | `says_pixels` ends with the pixels and the answer together |
| Empty hypothesis | `premises.ml` |
| Claims too much | the second list below |
| Unlinked argument | `effects.py`: each of the 690 words of a question is changed alone, and the two names of each split are exchanged. The one word without an effect is a zone behind the first, as the rule has it |
| The runner is not proved | `runner_test.py`, 431 runs |
| May stop or never end | every function is `@ total`, and no module may have another. A full stack ends with 3 |

## What is trusted, and what is only tested

- Trusted: the Vox compiler, z3, the array library, the compiler behind Vox, the operating system, the texts of the second statement as a reading of the rule. For the root in Lean also Lean, Mathlib and the short translation in `lean/check.py`. The checksums of the tools and the shared files are in `build.sh`.
- `run.ml`, which opens the files, is tested and not proved.
- `against_reference.py` compares with [reference/stored_forest](../../reference/stored_forest), which another author wrote from the same words: 15,000 made-up questions with the seeds 1, 4 and 5, and none differs. A planted mistake at the end of the 24 hours is seen there.
- `build.sh` does not run Lean. It holds the checksums of `Root.lean`, `check.py` and `root_spec.ml`.

Not said: whether the forest, the weather or the choice of the zones is right for a place, whether a stored forest is the one of the platform, and how far the number is from what evaporates.

## How the words were read

1. The rule asks for one pixel. A line may have many, or none. When one of them is outside a range, the whole line is refused.
2. A time of the pixel outside its range is *Time*, a pixel outside the field is *Place*.
3. A zone outside 1 to 100 and two forests with one zone are *Zone*. The number of trees or nodes outside its range is *Tree*, as *Size* names only images, zones and forests.
4. A child has to have a larger number than its node, so a table that is a tree in another order is refused. A tree has an odd number of nodes, so the largest that is taken has 99,999.
5. No zones, no forests and no images are allowed, and lead to the reasons 1, 2 and 4.

## Reused, and what was hard

From `native/watershed_texts`: words, digits, lines and the laws on them. From `native/zones` and `native/images`: rounding, lists and checks in order. `run.ml` and `index.ml` are those of `native/image_scores`. No shared file was changed. The features, the trees and the mean over the cells are new.

- The mean over four cells is one fraction whose denominators grow with each cell. One identity of products took the solver seconds and sometimes no answer came. It stands in small steps in `weather_laws`.
- The first statement of the four cells was false when all weights are 0. A field with a width and a height rules this out, and the law says so.

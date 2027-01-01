# Evapotranspiration of a pixel from a stored forest

The [rule](../../experiments/coverage/images/rule_8.md) in Vox, sections 0, 1 and 3 with the examples 12 to 20: the stored trees as text or as lists of nodes, 26 features from the Landsat values of a pixel and the weather of a day at four cells, the choice of the zone, the walk through each stored tree, the mean, the rounding, and the reason when there is no figure.

**Only a part of the entry is covered.** The caller has these steps to make, and nothing is proved of them: to find the zones that the area touches and their order, to find the place of the pixel and the four centres of cells around it, and, for the figures of the code, to make the four cells as means of 16 cells of GLDAS each. The text of the trees is an input, and to read it is covered.

**The proof says that the trees are read rightly. It says nothing on whether they are right.** The forest comes from the caller. A forest that was trained badly, for another zone or on other units is walked as faithfully as a good one.

```
native/stored_forest/build.sh                  # proves everything, links the runner and tests it, about 2.5 min
python3 -I native/stored_forest/lean/check.py  # the comparison with the root, against the real root, some seconds
python3 -I native/stored_forest/against_reference.py 1 2000 text   # against the program of another author, with trees as text or as lists
python3 -I native/stored_forest/breaks.py      # deliberate mistakes, two at a time, or as many as POOL says
```

## Input and output

`native/build/stored_forest/stored_forest IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one. OUT has one line for each. The units are those of the rule.

| Part of the line | Words |
|---|---|
| the front | `short a b T0 x1 x2 y1 y2`, with `short` 0 for *none* and 1 for *leave* |
| the zones | how many, and these |
| the weather | the number of images, and for each its time and 17 times 4 numbers, in the order lower left, lower right, upper left, upper right |
| the forests | how many, and for each the zone, the number of trees, and for each tree the number of its nodes and these: `0 value` for a leaf, `1 feature limit first second` for a split, `first` for *at most the limit*. A stored text stands in the place of a tree: `-1`, the number of its characters, and the number of each character, 0 to 255 |
| the pixels | how many, and for each `x y B1 B2 B3 B4 B5 B6 B7 T` |

The answer is `0`, and for each pixel `number reason zone`, or one number alone: 2 no question is written like this, 11 Size, 12 Scene, 13 Time, 14 Weather, 15 Place, 16 Zone, 17 Tree, 18 Scale.

**A text is given by the numbers of its characters.** The text has newlines, and a line of IN ends at a newline. So the caller writes each byte of the stored text as a number, in Python `[-1, len(w), *w.encode()]`. It takes nothing off and adds nothing. This one step is not proved. From these numbers on, all is. One forest can have texts and lists.

**Many pixels, one table.** The pixels of a line share the forests, the weather, the time and the field, so a table is read once. On the Mac mini (arm64, others at work on it), with 10 trees of 1,699 nodes and 8 images: 0.03 s for one pixel, and 0.08 to 0.28 s for 1,000 pixels, as the trees go. With the same trees as texts of about 119,000 characters each, 3.6 MB of input: 0.39 s for one pixel and 0.44 s for 1,000. Nearly all of it is for reading. A line for each pixel would cost it each time.

## What is proved

The definition is the running code: `asked_spec`, `stored_spec`, `sheet_spec`, `range_spec`, `root_spec`, `forest_spec`, `question_spec`. The second statement is `plain_range`, `plain_forest` and `rule_plain`. For the texts it is `plain_stored`.

**The two statements share the reader.** `rule_plain` calls `Sheet_spec.reading` for the words of a line and `Sheet_spec.question_of` for the trees in it. Both statements begin with the question that these two give. So a wrong reader would be in both, and these hold it: the laws of the format, the laws on texts below, `words.ml`, which has its text again, and the examples. `plain_stored` shares some words of a text with the reader: the list of the names, `decimal`, `is_loose`, `is_loose_signed` and `is_bracketed`. `numbers_count` and `unused_are` hold `decimal` and `is_loose` in other words. `names_are` holds each name at its place, and its proof has the 26 names once more. The proofs also name the brackets around the number at the root, and `<=`, `>` and the star. But no law says what they should be: a wrong bracket passes all laws when the proof has it too, and a wrong sign or name when the second statement and the proof have it too. Only `words.ml` and the examples see it, and when `words.ml` has the mistake too, only the examples. They have the 26 names written out from the rule.

`build.sh` writes the laws out again in `contract.ml`, where nothing of the proofs is used but their results.

- **The answer is right, and it is the only one.** For each line of words, what is given is right by the second statement, and all that is right is this answer (`given`, `no_other`). The refusals are in it, in both directions: refused for the first reason that holds, and only then.
- **The text of a tree is read as that tree, both ways.** `stored_spec` reads a text from its last line to its first. `plain_stored` goes the other way: it writes the text of a drawn tree from the root on, with the numbers k, the blanks, the questions and the stars, and makes the list of nodes from the drawing. What is written for a drawing is read as its nodes (`picture_is_read`). A text that is read is, sign by sign, what is written for some drawing, and the nodes are those of this drawing (`read_is_a_picture`). The drawing holds the numbers that are not used too, so they are the only part of the text that the nodes do not tell, with the way in which the other numbers are written, such as `0.5` or `00.50`.
- **The answer for texts is the answer for the lists that they say** (`texts_as_lists`), so each law below holds for texts too. With a text of another form the answer is 17 alone, or an earlier refusal that holds too (`unread_refused`).
- **The words of a text.** A used number counts by the places of its digits (`numbers_count`), and a number that is not used has a digit and at most one point (`unused_are`). A name leads to feature n exactly when it stands at the place n of the list, so each of the 26 is found (`names_are`).
- **The format.** A question that is written down is read as itself, and a line that is read is what is written for its question. Reading and printing of the digits is proved too, from the bytes of a line on.
- **Every walk ends in a leaf.** For a tree that is not refused and any pixel there is a list of nodes that begins at node 0, goes on at each split as the pixel answers, goes only to later nodes, and ends at a leaf (`a_way_ends`). There is one such list (`no_other_way`).
- **The leaf in other words.** The second statement follows no way. For each leaf and each split it asks whether the leaf is on the wrong side: behind the second name when the feature is at most the limit, or behind the first name when it is above. What is behind a node is told by the names alone. The leaf that is on no wrong side is that of the pixel. There is exactly one (`one_leaf`, `no_other_leaf`), and it is the leaf to which the answers lead (`sides_and_way`). This needs that each node is named once.
- **A table that is no tree is refused**: a node that leads to itself, back or out of the table, a feature that does not exist, a node that is named twice or never. The definition halves the list of the names, and the second statement counts the names of each node. For a tree that is taken, each node from 1 on is named once (`named_once`).
- **The root.** `root_at_most` decides by squares. `below_the_root` and `above_the_root` hold it against all fractions on both sides of the real root, in Vox. `lean/Root.lean` proves the same against the real root of Mathlib, for all stored numbers. `lean/check.py` writes the text of `root_spec.ml` in the signs of Lean, and `End.same` says that it is the definition in `Root.lean`. [Said.txt](lean/Said.txt) has what the theorems, the statements and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text. `breaks.py` plants 11 mistakes there, and each is refused. In four of them Lean finds nothing wrong, and only this text refuses them: a notation behind `//-`, a name of its own in the place of a real one, a statement for the limit 0 alone, and a condition that nothing meets.
- **What a reader expects**: each pixel of a line gets what a question for it alone gives; the number lies between the lowest and the highest leaf of the zone, so it lies between the scaled -10^9 and 10^9 (`within_range`); a quantity of the weather lies between the means of the cells that count; the order of the trees does not matter; an image of another day, a forest of another zone and the zones behind the first change nothing; where *none* gives a number, *leave* gives the same.

**Step by step, in the numbers of the question** ([node_laws.ml](node_laws.ml), [said_laws.ml](said_laws.ml)). These laws speak of the definition alone. So a change that is made alike in both statements and in their laws is refused by one of them, and not only by the text of `words.ml`.

| Law | |
|---|---|
| `node_told`, `tree_told`, `forest_told` | what a node may be: a leaf from -10^9 to 10^9, or a split of feature 0 to 25 at a limit from -10^18 to 10^18, with both nodes behind it in the tree. A tree has 1 to 100,000 nodes, each but the first named once, and a forest 1 to 1,000 trees |
| `way_told`, `tree_adds` | at most the limit a split goes on to its first node, and else to its second. A leaf ends the way, and each tree adds its leaf once |
| `features_told` | when each of features 0 to 8 is at most a limit, in the eight stored numbers |
| `image_adds`, `cell_adds` | which images are of the day, what a number adds to its cell, the weights of the four cells, and what a cell adds to a quantity |
| `quantity_missing`, `reason_told` | when a quantity is missing, with *none* and with *leave*, and the reasons 3, 4 and 5 in their order. Each of the eight stored numbers is needed |
| `mean_told`, `forest_first` | the number is the whole number nearest to the mean of the leaves times the scale, and a half goes up. The trees are those of the first forest with the zone |
| `pixel_reply`, `refused_alone` | the whole reply for one pixel, value by value, with nothing behind it, and the replies to a refused question and to a line that is none |
| `refused_as`, `all_looked_at` | which name a question is refused with: all names in their order, whatever else the question has, with each limit as a number, and each number of the lists is looked at |
| `words_are`, `list_words`, `tree_words` | which word of a line is which number |

`premises.ml` shows that the conditions of these laws are met, with any scale, limit and leaves, and with drawings of any size.

## What holds which hole

| Hole | What holds it |
|---|---|
| Refuses everything | `met_asked` and `met_number`: questions with any number of pixels are not refused, and one pixel has a number |
| Empty after a refusal | `right` asks for the one number of the refusal and nothing behind it |
| Same mistake twice | held in part. `words.ml` has the second statement again, sign by sign, so a change in both statements ends the build, and the laws of `node_laws.ml` and `said_laws.ml` say the steps in numbers. 11 changes that are in both statements, `words.ml` and `model.py` are in `breaks.py`. A law for a reader refuses six of them. The other five are about the text of a tree: two in the names, two in the length of a number, one in the minus sign of a split. The laws hold for these, and only the answers in the examples that were worked out by hand find them. The examples have each constant, both ends of each range, and each kind of fault of a name beside each kind of every later name, also without a zone, a forest for it, a pixel, a band or an image. A wrong reading of the rule that is in all of them is not seen here. ALIKE in `breaks.py` plants such pairs, and `against_reference.py` compares with another author |
| One direction | each check is an equality of the definition with the second statement |
| Length or outside | `says_pixels` ends with the pixels and the answer together |
| Empty hypothesis | `premises.ml` |
| Claims too much | the second list below |
| Unlinked argument | `effects.py`: each of the 690 words of a question is changed alone, and the two names of each split are exchanged. The one word without an effect is a zone behind the first, as the rule has it. The trees there are lists. For texts, `examples.py` changes each word of each line of a text of nine nodes |
| The runner is not proved | `runner_test.py`, 431 runs |
| May stop or never end | every function is `@ total`, and no module may have another. A full stack ends with 3 |

## What is trusted, and what is only tested

- Trusted: the Vox compiler, z3, the array library, the compiler behind Vox, the operating system, the texts of the second statement as a reading of the rule. For the root in Lean also Lean, Mathlib and the short translation in `lean/check.py`. The checksums of the tools and the shared files are in `build.sh`.
- `run.ml`, which opens the files, is tested and not proved.
- `against_reference.py` compares with [reference/stored_forest](../../reference/stored_forest), which another author wrote from the same words: 2,000 questions for each of the seeds 1, 4 and 5 with trees as lists, and as many with trees as text. None of the 12,000 differs.
- **The stored trees.** [stored_8f.py](../../experiments/coverage/images/runs/8/stored_8f.py) gave all 180 stored trees of the zones 2 to 19 as texts to this program, to the second one and to Earth Engine. All three agree at 432 pixels, which were made up. This tests the reading, the way and the mean, and not the features.
- `build.sh` does not run Lean. It holds the checksums of `Root.lean`, `Said.txt`, `check.py` and `root_spec.ml`, and of `look.py` and `Look.lean` of [native/lean](../lean/).

## Damage that is not seen

A table that was damaged and is still a tree gives a number like any other. The program can not know it:

- a tree that is lost, or there twice;
- the two names of a split exchanged, or two leaves, also as text: two values V that change places;
- as text: another digit in a leaf, or in both lines of a limit;
- a part of a tree that is lost, with a leaf in its place;
- another number of a feature;
- a limit in another unit, such as 1 for 1,000,000,000;
- a leaf in another unit that is still from -10^9 to 10^9.

Two inputs are taken as measured though they are marks for none:

- **Eight stored numbers of 0 are what Landsat fills in where there is no picture.** The caller has to give `M` for them.
- **A weather of -9999 units is in the range.** It is a common fill, and the caller has to give `M` for it.

The number N of a node tells nothing about a part that is lost: in the stored trees it is seldom the sum of N of the two children. So the caller should keep a checksum of the text of the trees, and compare the number of trees and nodes with those at the source.

The code takes away comments, and then blanks and newlines at both ends of the text. Here a text with any of these, but for its last newline, is refused, and so is one without the last newline. No stored tree is refused for it.

Not said: whether the forest, the weather or the choice of the zones is right for a place, whether a stored forest is the one of the platform, and how far the number is from what evaporates.

## How the words were read

1. The rule asks for one pixel. A line may have many, or none. When one of them is outside a range, the whole line is refused.
2. A time of the pixel outside its range is *Time*, a pixel outside the field is *Place*.
3. A zone outside 1 to 100 and two forests with one zone are *Zone*. The number of trees or nodes outside its range is *Tree*, as *Size* names only images, zones and forests.
4. A child has to have a larger number than its node, so a table that is a tree in another order is refused. A tree has an odd number of nodes, so the largest that is taken has 99,999.
5. No zones, no forests and no images are allowed, and lead to the reasons 1, 2 and 4.
6. A text of another form is *Tree*, in the place of this name in the order, and not a line without a question. A number outside 0 to 255 in the place of a character is no character, so there the line is no question.
7. N, like E and the number in brackets, may have a point. The last newline has to be there, and a tab or a return is refused.
8. A tree that is deep has large numbers k. They have no limit here, only the number of nodes has.

## Reused, and what was hard

From `native/watershed_texts`: words, digits, lines and the laws on them. From `native/zones` and `native/images`: rounding, lists and checks in order. `run.ml` and `index.ml` are those of `native/image_scores`. No shared file was changed. The features, the trees and the mean over the cells are new.

- The mean over four cells is one fraction whose denominators grow with each cell. One identity of products took the solver seconds and sometimes no answer came. It stands in small steps in `weather_laws`.
- The numbers of the nodes stand in the text before the lines below them, and the place of the second child is known only when the first part is read. Read from the last line on, a pile of finished parts is enough, and the program is one loop.
- The first statement of the four cells was false when all weights are 0. A field with a width and a height rules this out, and the law says so.

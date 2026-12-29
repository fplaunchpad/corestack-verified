# A plain program for means and counts over the pixels of an area

It follows the words of `experiments/coverage/images/rule_3.md` and nothing else: the figures of groups of pixels over many images (section 2), and the pixels of the rings around a point (section 3). It is a test for other programs: it is not verification and proves nothing. All numbers are whole numbers or fractions.

- `image_areas.py`: the rule. `answer(question)` takes either question.
- `examples.py`: the 25 worked examples with all their figures. 61 checks, all agree.
- `made_up.py [SEED [COUNT [KIND]]]`: made-up questions, and how often they reach each case. It ends with an error when a case is too seldom, or when the answer to a built-in fault is another refusal. 2,000 questions of both kinds take about 3 seconds and about 0.6 GB.
- `made_up.py SEED COUNT KIND --write`: the same questions with their answers as text, in the form below.

Run in this folder with `../../.tools/venv/bin/python`. Only the standard library is used, and no code of other folders. Section 0 of the rule names finished programs for other parts, such as the weights from an outline and the lengths of a degree. They are not written again here: weights, `kx` and `ky` are inputs.

Section 3b of the rule puts the two together. Its programs, `together.py`, `examples_together.py` and `made_up_together.py`, are described [at the end](#section-3b-two-questions-in-one).

## The form of a question and of an answer

One line of JSON for each question: a list of two objects, the question and its answer. Every number is a whole number without a point or an exponent. Numbers can be beyond 64 bits: W is up to 10^19 and a mean up to 10^22. Missing (`M`) is `null`. The members of an object are found by their names. Their order says nothing. The order of a list does.

```
[{"question": "groups", "weights": [4, 4, 1], "classes": [8, 10, null], "groups": ["all", [8, 9]], "images": [[10, 20, null]], "lo": -10, "hi": 10, "least": 0, "a": 1, "b": 1}, {"n": 3, "W": 9, "open": 1, "groups": [[3, 9, 1000000], [1, 4, 444444]], "figures": [[[10, 0, 1, 4, 444444]], [[10, 0, 1, 4, 1000000]]]}]
[{"question": "groups", "weights": [], "classes": [], "groups": [[8]], "images": [[]], "lo": 0, "hi": 1, "least": 0, "a": 1, "b": 1}, {"n": 0, "W": 0, "open": 0, "groups": [[0, 0, null]], "figures": [[[null, 1, 0, 0, null]]]}]
[{"question": "rings", "px": 0, "py": 0, "h": 1000, "kx": 100000000, "ky": 100000000, "inner": 50000, "step": 50000, "R": 3, "wanted": [8], "pixels": [[1000000, 0, 8, 999], [1000000, 0, null, 999], [0, 0, 8, 999]]}, {"codes": [1, null, 0]}]
[{"question": "rings", "px": 0, "py": 0, "h": 1000, "kx": 100000000, "ky": 0, "inner": 50000, "step": 0, "R": 3, "wanted": [8], "pixels": []}, {"refused": "Degree"}]
```

A question that is refused has the answer `{"refused": NAME}` and nothing else. NAME is one of `Size`, `Weight`, `Class`, `Limits`, `Value`, `Least`, `Scale` for `groups`, and of `Size`, `Point`, `Degree`, `Ring`, `Position`, `Class`, `Height` for `rings`.

**`groups`**, the question:

| Member | What it is |
|---|---|
| `weights` | n numbers |
| `classes` | n numbers or `null` |
| `groups` | G entries, each `"all"` or a list of classes |
| `images` | T lists, each of n numbers or `null` |
| `lo`, `hi`, `least`, `a`, `b` | a number |

n, G and T are the lengths of the lists and are not given again. The answer:

| Member | What it is |
|---|---|
| `n`, `W`, `open` | a number |
| `groups` | for each group `[m, S, share]`, the share `null` when n = 0 |
| `figures` | for each group a list with, for each image, `[mean, reason, k, K, known share]`. The mean is `null` when the reason is not 0, and the known share when m = 0. Without images it is a list of G empty lists |

**`rings`**, the question: `px`, `py`, `kx`, `ky`, `inner`, `step`, `R`, each a number; `h`, a number or `null`; `wanted`, a list of classes; `pixels`, a list of `[x, y, class, height]`, the last two a number or `null`. The answer: `codes`, a number or `null` for each pixel.

Questions with more than a million numbers are left out of the text, and their number is printed as an error message: 84 of 2,000 for `groups` and 42 for `rings`. They are the ones about the largest sizes, and another program has to test these by itself: 10,000,001 pixels, or 1,000,001 pixels with 1,000 images, are *Size*. 10,000,000 pixels with 100 images, or 1,000,000 with 1,000, are allowed. Here that is shown by a second fault, which is refused by its own name. The rest of the text has 6 MB for `groups` and 1 MB for `rings`.

An image with more or fewer entries than there are pixels, or a word other than `all`, stops the program with `ValueError`. `made_up.py` asks none.

## Where the words leave something open

I found no wrong example, and one place where two sentences pull apart:

1. **A list of 257 entries** (section 1). There are only 256 classes, so such a list has a class twice, and "an entry that is there twice counts once". By this it has at most 256. But it has 257 entries, and more than 256 are refused. Smallest case: the list 0, 1, ..., 255, 7. Read: the entries are counted as they are given, so it is refused with *Size*. The same for `wanted`.

Of two other things the rule says little, and they change no figure:

2. **No image.** "There are only the first two" parts of the answer. Read: `figures` has an empty list for each group.
3. **A group that is there twice**, or `all` beside other groups. Read: each gets its own answer, in the order of the input.

## What the made-up questions reach

In 2,000 questions of each kind with seed 1 (`made_up.py 1`). Each case occurs at least 20 times for the seeds 1 to 10. The made-up questions run every line of `image_areas.py` but those for `ValueError`.

### groups

| Case | Times | Case | Times |
|---|---|---|---|
| no pixel | 71 | a pixel in two groups with lists | 172 |
| pixels: 1 | 95 | a pixel with a class in no group | 103 |
| pixels: 2 | 285 | `all` beside a list | 430 |
| pixels: more | 475 | `all`, members: 1 | 66 |
| 1,000 pixels | 24 | `all`, members: 2 | 139 |
| images: 0 | 131 | `all`, members: more | 311 |
| images: 1 | 500 | a list, members: 0 | 385 |
| images: 2 | 168 | a list, members: 1 | 153 |
| images: more | 123 | a list, members: 2 | 176 |
| 1,000 images | 28 | a list, members: more | 240 |
| groups: 1 | 207 | a share of 0 with members | 37 |
| groups: 2 | 334 | a share of 1,000,000 of a part | 60 |
| groups: more | 381 | a share with a half goes up | 24 |
| 300 groups | 28 | a list with all pixels | 339 |
| lo is -10,000,000,000,000 | 750 | `all`, reason 0 | 259 |
| lo is 10,000,000,000,000 | 36 | `all`, reason 1 | 41 |
| hi is -10,000,000,000,000 | 33 | `all`, reason 3 | 145 |
| hi is 10,000,000,000,000 | 775 | `all`, reason 4 | 87 |
| lo is hi | 159 | a list, reason 0 | 265 |
| least is 0 | 284 | a list, reason 1 | 50 |
| least is 1,000,000 | 172 | a list, reason 2 | 325 |
| a is 1 | 672 | a list, reason 3 | 157 |
| a is 1,000,000,000 | 95 | a list, reason 4 | 92 |
| b is 1 | 325 | nothing known, values outside the limits | 110 |
| b is 1,000,000,000,000 | 45 | nothing known, no values at all | 156 |
| a weight is 1 | 560 | nothing known, least is 0 | 82 |
| a weight is 1,000,000,000,000 | 216 | nothing known, least is above 0 | 160 |
| the class of a pixel is 0 | 101 | some values outside the limits, some inside | 64 |
| the class of a pixel is 255 | 94 | all known and least 1,000,000 | 95 |
| open: no pixel | 531 | least is met exactly by a part | 63 |
| open: some pixels | 191 | reason 4, and not with one millionth less | 85 |
| open: all pixels | 157 | reason 4 with a known share equal to least | 63 |
| a value is -10,000,000,000,000 | 80 | reason 0, and not with one millionth more | 95 |
| a value is 10,000,000,000,000 | 150 | the mean of one value | 176 |
| the value -9999 | 54 | the mean of two values | 78 |
| a value one below lo | 68 | the mean of more values | 185 |
| a value at lo | 167 | the mean is below 0 | 155 |
| a value at hi | 201 | the mean is 0 | 78 |
| a value one above hi | 46 | the mean is above 0 | 206 |
| the length of a list is 1 | 500 | a mean with a half above 0 goes up | 37 |
| the length of a list is 256 | 166 | a mean with a half below 0 goes up | 53 |
| a class twice in a list | 307 | the weights change the mean by more than a half | 62 |
| a class in a list is 0 | 182 | the largest or the smallest mean, 10^22 | 49 |
| a class in a list is 255 | 180 |  |  |

Refused, 21 times each: *Size*: 10,000,001 pixels; 1,000,001 pixels and 1,000 images; no group; 301 groups; 1,001 images; a list without an entry; a list of 257 entries. *Weight*: a weight 0; a weight 10^12 + 1; 10,000,000 pixels and 100 images are allowed, but a weight 0; 1,000,000 pixels and 1,000 images are allowed, but a weight 0. *Class*: a pixel of class -1; a pixel of class 256; a class -1 in a list; a class 256 in a list. *Limits*: lo -10^13 - 1; hi 10^13 + 1; lo is hi + 1; lo and hi are 10^13 + 1; lo and hi are -10^13 - 1. *Value*: a value 10^13 + 1; a value -10^13 - 1; a value of a pixel in no group. *Least*: least -1; least 1,000,001. *Scale*: a 0; a 1,000,000,001; b 0; b 1,000,000,000,001.

Two at once, 21 times each: Size before Weight, Size before Class, Size before Limits, Size before Value, Size before Least, Size before Scale, Weight before Class, Weight before Limits, Weight before Value, Weight before Least, Weight before Scale, Class before Limits, Class before Value, Class before Least, Class before Scale, Limits before Value, Limits before Least, Limits before Scale, Value before Least, Value before Scale, Least before Scale.

### rings

| Case | Times | Case | Times |
|---|---|---|---|
| px is -180,000,000,000 | 132 | on the other side of the 180th meridian | 165 |
| px is 180,000,000,000 | 155 | the point itself, inner is 0 | 188 |
| py is -60,000,000,000 | 145 | the point itself, inner above 0 | 192 |
| py is 60,000,000,000 | 156 | on the inner circle | 125 |
| h is -100,000 | 115 | on a circle between | 181 |
| h is 1,000,000 | 104 | on the last circle | 286 |
| kx is 1 | 83 | the first place beyond the inner circle | 285 |
| kx is 112,000,000 | 84 | the first place beyond a circle between | 129 |
| ky is 1 | 87 | the first place beyond the last circle | 199 |
| ky is 112,000,000 | 87 | the last place before the inner circle | 30 |
| inner is 0 | 325 | the last place before a circle between | 34 |
| inner is 10,000,000 | 77 | the last place before the last circle | 55 |
| step is 1 | 98 | on a circle, not on an axis | 265 |
| step is 10,000,000 | 81 | in another ring, or none, if kx and ky were exchanged | 437 |
| R is 1 | 195 | in a ring: class wanted, height lower, h there | 319 |
| R is 255 | 159 | in a ring: class wanted, height there, h missing | 209 |
| the length of `wanted` is 1 | 112 | in a ring: class wanted, height equal, h there | 151 |
| the length of `wanted` is 256 | 141 | in a ring: class wanted, height higher, h there | 50 |
| a class twice in `wanted` | 272 | in a ring: class wanted, height missing, h there | 108 |
| a class in `wanted` is 0 | 152 | in a ring: class wanted, height missing, h missing | 53 |
| a class in `wanted` is 255 | 120 | in a ring: class not wanted, height lower, h there | 81 |
| kx is not ky | 574 | in a ring: class not wanted, height there, h missing | 70 |
| no pixel | 31 | in a ring: class not wanted, height equal, h there | 83 |
| one pixel | 169 | in a ring: class not wanted, height higher, h there | 52 |
| several pixels | 729 | in a ring: class not wanted, height missing, h there | 89 |
| x is -180,000,000,000 | 206 | in a ring: class not wanted, height missing, h missing | 54 |
| x is 180,000,000,000 | 200 | in a ring: class missing, height lower, h there | 65 |
| y is -60,000,000,000 | 166 | in a ring: class missing, height there, h missing | 71 |
| y is 60,000,000,000 | 179 | in a ring: class missing, height equal, h there | 85 |
| the class of a pixel is 0 | 317 | in a ring: class missing, height higher, h there | 50 |
| the class of a pixel is 255 | 309 | in a ring: class missing, height missing, h there | 100 |
| the height of a pixel is -100,000 | 606 | in a ring: class missing, height missing, h missing | 52 |
| the height of a pixel is 1,000,000 | 267 | in no ring, something is missing | 466 |
| the code is missing | 483 | in no ring, nothing is missing | 377 |
| the code is 0 | 805 | in no ring, beyond the last | 358 |
| the code is a ring | 319 | in no ring, before the first | 497 |
| the code is 255 | 21 |  |  |

Refused, 21 times each: *Size*: 10,000,001 pixels; R 0; R 256; `wanted` without an entry; `wanted` of 257 entries. *Point*: 10,000,000 pixels are allowed, but px is too large; px -180,000,000,001; px 180,000,000,001; py -60,000,000,001; py 60,000,000,001. *Degree*: kx 0; kx 112,000,001; ky 0; ky 112,000,001. *Ring*: inner -1; inner 10,000,001; step 0; step 10,000,001. *Position*: x -180,000,000,001; x 180,000,000,001; y -60,000,000,001; y 60,000,000,001. *Class*: a pixel of class -1; a pixel of class 256; a class -1 in `wanted`; a class 256 in `wanted`. *Height*: h -100,001; h 1,000,001; a pixel of height -100,001; a pixel of height 1,000,001.

Two at once, 21 times each: Size before Point, Size before Degree, Size before Ring, Size before Position, Size before Class, Size before Height, Point before Degree, Point before Ring, Point before Position, Point before Class, Point before Height, Degree before Ring, Degree before Position, Degree before Class, Degree before Height, Ring before Position, Ring before Class, Ring before Height, Position before Class, Position before Height, Class before Height.

Not reached: the cases of `ValueError`, more than two faults in one question, and figures or codes of more than 1,000 pixels. The largest sizes are looked at only for whether they are refused.

## Section 3b: two questions in one

- `together.py`: `answer(question)` for a series with class maps and for groups of rings. It calls the functions of `image_areas.py`. The refusals of a series with maps are written out again, because a class on any map comes before the limits.
- `examples_together.py`: the example of the section, and 34 checks with figures worked out by hand. All agree.
- `made_up_together.py [SEED [COUNT [KIND]]]`: made-up questions of the kinds `maps` and `ring_groups`, and how often they reach each case. 2,000 of a kind take about 1 second and 30 MB.
- `made_up_together.py SEED COUNT KIND --write`: the questions with their answers as text, one pair a line. None is left out. 2,000 have about 8 MB for `maps` and 11 MB for `ring_groups`.
- `made_up_together.py --long`: the 11 questions of `long_questions()`, with up to 10,000,001 pixels. About 2 seconds and 0.45 GB.

`questions(kind, seed, count)` gives (question, answer, names of the cases). Each answer is worked out a second time from the data, without sections 2 and 3 of `image_areas.py`: sums in a drawer for each class, whole numbers in the place of fractions, the ring by a root and a division, and all refusals that hold and not the first alone. A difference stops the program. With `check=False` it does not, and the answer is that of `together.py`, so a planted mistake can be tried.

### The form

As above: one line of JSON for each question, a list of the question and its answer, and `null` for `M`.

```
[{"question": "maps", "weights": [60000, 40000], "maps": [[1, 1], [1, 2]], "groups": [[1], "all"], "images": [[7, null]], "names": [2], "lo": -10, "hi": 10, "least": 0, "a": 1, "b": 1, "unit_a": 1, "unit_b": 100000}, {"n": 2, "W": 100000, "maps": [{"open": 0, "groups": [[2, 100000, 1000000, 1], [2, 100000, 1000000, 1]]}, {"open": 0, "groups": [[1, 60000, 600000, 1], [2, 100000, 1000000, 1]]}], "figures": [[[7, 0, 1, 60000, 1000000], [7, 0, 1, 60000, 600000]]]}]
[{"question": "ring_groups", "px": 0, "py": 0, "h": 1000, "kx": 100000000, "ky": 100000000, "inner": 0, "step": 50000, "R": 2, "wanted": [8], "pixels": [[500000, 0, 8, 999], [0, 0, null, 999]], "weights": [1, 3], "groups": [[1], "all"], "images": [[5, 9]], "lo": -10, "hi": 10, "least": 0, "a": 1, "b": 1}, {"n": 2, "W": 4, "open": 3, "groups": [[1, 1, 250000], [2, 4, 1000000]], "figures": [[[5, 0, 1, 1, 1000000]], [[8, 0, 2, 4, 1000000]]]}]
```

**`maps`**, the question: `weights`, `groups`, `images`, `lo`, `hi`, `least`, `a` and `b` as for `groups`, and

| Member | What it is |
|---|---|
| `maps` | C lists, each of n numbers or `null` |
| `names` | T numbers: the map that each image names, from 1 |
| `unit_a`, `unit_b` | `a'` and `b'`, a number |

The answer:

| Member | What it is |
|---|---|
| `n`, `W` | a number |
| `maps` | for each map `{"open": a number, "groups": [...]}`, with `[m, S, share, S']` for each group. The share is `null` when n = 0, and S' is then 0 |
| `figures` | for each **image** a list with, for each group, `[mean, reason, k, K, known share]`. Without images it is an empty list |

**`ring_groups`**, the question: all members of `rings` and all of `groups` but `classes`. The answer is that of `groups`, so `figures` has a list for each **group**. The codes are not given.

A refused question has the answer `{"refused": NAME}`. NAME can also be `Map` and `Unit` for `maps`, and is any name of the two sections for `ring_groups`. `Size` and `Class` can come from both there, and the answer does not say from which.

A class map of another length than `weights`, `names` of another length than `images`, and `pixels` of another length than `weights` stop the program with `ValueError`. No made-up question has one.

### Where the words were wrong or open

Points 1 to 4 have been written into the rule since, as they were read here.

One sentence of section 2 is not true for the new S':

1. **Areas that add up.** Section 2 says of the area of each class, rounded to 0.001 ha: "so the classes need not add up to the site. Here they do". S' is such a rounded area, and it need not add up. Smallest case: two pixels of weight 1 in the classes 1 and 2, the groups 1 and 2, `a'` = 1, `b'` = 2. Each S' is 1, and that of `all` is 1. A sentence for 3b: "S' is rounded for each group by itself, so the S' need not add up to that of all pixels. Add up S, which is exact, and turn the sum into the other unit."

Open, each with one reading that is likely:

2. **A missing class on a map.** "Each with a class for each pixel" does not say that it can be missing. `open` for each map has a meaning only if it can. Smallest case: one map, one pixel with `M`. Read: `open` = W. A sentence: "each with a class, which can be missing, for each pixel".
3. **A class in a list.** "*Class* that of a pixel in any map" can be read in the place of the words of section 2, and then a class 256 in a list is not named. Read: it is refused with *Class* too. A sentence: "*Class* is that of a pixel in any map, or one in a list."
4. **Another length.** Section 1 lists what is no question, and has only images there. Smallest case: one pixel and a map with no entry. Read: no question. A sentence: "A class map with more or fewer entries than there are pixels, or an image that names no map, is no question either."
5. **The order of the figures.** Section 2 has "for each group and each image", and 3b "for each image and each group". Read as written: `figures` begins with the images for `maps`, and with the groups for `ring_groups`. It changes no figure.

### What the made-up questions reach

`made_up_together.py 1` prints it. Each case occurs at least 20 times in 2,000 questions of its kind, for the seeds 1 to 20. About half of the questions of `maps` and 70% of those of `ring_groups` are refused.

- *Which map:* an image names the first, the last or one between; the same as the image before, another, or an earlier one; no image names a map, the first, or the last; no image at all with several maps; 1 and 1,000 maps.
- *The same image and other maps:* each two of the reasons 0, 2, 3 and 4, each reason with itself, and two different means. Reason 1 holds on all maps or on none.
- *Classes:* one missing on one map only, a map without any.
- *S':* a half, just below a half, 0 with and without members, 10^21 and more, S' that do not add up.
- *Codes:* `M` for want of a class, a height, `h`, or two of them; none, some or all pixels with `M`; `M` in `all`, and beside a group with 0; class missing and code 0; a group that would differ with the classes in the place of the codes; ring 255; a number beyond the last ring; each ring as a group; one image and two groups with each two of the reasons 0, 2, 3 and 4.
- *Refused:* each single fault, each refusal alone, and each refusal without an image, without a pixel and with both, where it can be. A weight, a value, a position or a height is also wrong at a pixel whose class is missing; a value at a pixel in no group; a class on a map that no image names, at a pixel without a class on the other maps, or at one without a height.
- *Order:* each two refusals with different names. To fit into 2,000 questions one question can have up to five faults, and the answer has to be the first of all.

25 mistakes planted in `together.py` or in `image_areas.py` were each found, among them: the classes of the first map for all images, S' rounded down or worked out in floating point, classes looked at only on maps that are named, *Map* before *Scale* and *Unit* before *Map*, the classes in the place of the codes, and `M` as 0.

Not reached: figures of more than 9 pixels, 300 groups with several maps, and products such as `n` · `C` at the end of their range with an answer that is no refusal. `long_questions()` has the ends of `n`, `n` · `T` and `n` · `C`, and shows by a later fault that the last allowed size is allowed. The cases of `ValueError` are not asked.

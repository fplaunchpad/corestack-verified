# A plain program for the figures in the texts of the reports

A test for other programs. It follows the words alone: it is not verification and proves nothing. All numbers are `int` or `Fraction`, there is no floating point, and only the standard library is used. Run with `.tools/venv/bin/python`.

## Rule 2: the texts of the village and planning reports

Written from `experiments/coverage/report_texts/rule_2.md`, the draft of 29 December 2026, and nothing else. The files that the words link to, the proved programs and the code of CoRE Stack were not opened.

- `rule_2.py`: `work_years` (section 3), `season_sums` (4), `many_of_two_groups` (5), `villages_of_marked` (6), `good_for_fish` (7), `class_and_score` (8), `school_class` (9), `settlement_groups` (10), `shares_and_rest` (11), `stress_patterns` (12), `one_group_or_several` (13), `acres_and_km2` (14), `works_by_status` (15).
- `examples_2.py`: 105 checks from the worked examples, 11 from other sentences of the words, 227 worked out by hand or in another way. All agree.
- `made_up_2.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. The usual count is 1,200 for each of 13 kinds and takes a second or two. `FILE` gets the arguments and the answer of each case as JSON, about 17 MB. A comparison can import `cases(seed, count)` and `KINDS`, whose entries begin with the name, the maker and the function.
- `breaks_2.py [COUNT]`: 129 mistakes planted in copies in memory, and how many checks see each. It takes half a minute.

**Form of inputs and answers.** A missing number is -10^12, a missing text or date `None`. A layer is `'absent'` or a list of lines (key, field, ...). A first day is (year, month, day). A figure is (value, reason). Percents of single shares, the figures of section 14 and the score of sections 8 and 9 are plain values, as their reason follows from the input or stands beside them. A refusal is `Refused` with `Argument`, `Size` or `Range`.

**Limits of size** are arguments that begin with `most_`, with the values of the words as defaults: 10^7 lines cannot be tried with real lists. The made-up inputs give such an argument only where it is lowered, to exactly the size of the input or to one less. A program with fixed limits has to leave these cases out. Tried as they are in the words: 1,000 characters, 1,000 shares, 10,000 periods, 100 years and `W` = 100,000, and in `examples_2.py` also 100,000 entries of a list.

### Where the words left room

In the order of how much it matters. "Read" is what this program does.

1. **A list that is not known, and a village that may be in it** (section 6). Section 2 says that a missing input makes the figure missing everywhere but in sections 8 and 13. In section 6 the places are only the watersheds whose list is known. Read: a watershed without a known list is counted apart, and is no missing place, also with `strict`. `W` = 2, village 11 in the list of watershed 1 with mark 1, no line for watershed 2, `strict`: 1, 1 of 1. By section 2 alone it is missing. Example 6.5 has the same reading for `skip`, but none is with `strict`.
2. **An entry of a list that is not whole** (sections 6 and 16). "The entries of the lists in section 6 have no range", and "a value that is not whole is *Range*". Read: 23/2 as an entry is *Range*, and any whole number is taken. The other reading takes it as no village that is asked for.
3. **A village asked for twice that is no village** (sections 6 and 16). Read: any number that stands twice is *Size*, so 0 and 0 are *Size*. If only a number from 1 on is a village, they are *Range*.
4. **The days of a season without a place** (section 4). Read: the days do not depend on `put`, so with `start` a season can be "no answer", 0 of 0, and have days. One period of 14 days from 30 June 2020 with `start` gives kharif 2020 13 days. A program that gives 0 days with 0 places differs. The examples have no such season.
5. **Two lists that mean the same** (sections 2 and 6). Read: they are compared as they stand, before numbers below 1 are left out. [11] and [11, 0] for one watershed differ, and so do [11] and [11, 11]. Then 11 is "no answer" and not in a place.
6. **Reasons of different kinds for one village** (sections 2 and 5). Read: the first missing one in the order `p`, `a`, `b`, whatever its reason. `a` blank and `b` in two values is blank. The table of reasons in section 2 is an order within one cell and not between cells.
7. **Small and large letters of a stamp** (section 3). Read: the letters of a month in any mixture, `5-jUL-19`, but the `T` only large. `2019-7-5t10:00` fits no form.
8. **What goes at the ends of a stamp** (section 3). Read: only spaces, as a stamp is not cleaned. A tab alone has reason 6 and is not blank, and a tab or a line end behind a date fits no form.
9. **`19-07-05`** (section 3). Read: form b, 19 July 2005. Who writes the year first with two digits gets a wrong year and no message. `19/07/05` is not read (example 3.5).
10. **Words for "nothing"** (sections 8 and 10). Read: each section has its own list. `NA` is a wrong name with reason 6 in section 8, and without a name in section 10. A class `NA` with the number 900,000 and `either` is missing.
11. **Characters** (sections 1 and 10). Read: Unicode numbers, not bytes and not halves of UTF-16. 1,000 signs outside the first 65,536 are taken. The order of `Ａ` (U+FF21) and of U+1F33E is not that of UTF-16. The 1,000 are counted before spaces are dropped, also for a stamp.
12. **The score of a missing class** (section 9). "The score is that of section 8." Read: missing too.
13. **A fraction that is whole**, such as 6/3. Read: a whole number. No made-up input has one.

**Where the words point to a proved folder or to another rule.** What they say themselves was enough for every section. It is not enough for whoever makes the inputs: the region of a work (section 3), which villages are in the list of a watershed and the mark `low` (6), the mean shares and the trend (7), and the sums by group (10).

### Do the words fit each other?

No worked example disagrees with its rule. These sentences do not fit to the letter:

1. Section 2, *Departures*: "These are all." There are more, each clear in its own section: `gaps` = `skip`; a missing kind of work is 0 (section 3); a missing list (section 6, point 1 above); a missing status is counted (section 15).
2. Section 4, the sentence before the table of examples: "all others are `M` no answer, 0 of 0" says nothing of their days.

Gaps in the examples: none has a village with two missing inputs of different reasons (section 5), a season with parts of two periods whose sum differs from the sum of the rounded parts (4), an order of names outside ASCII (10), or a rest below 0 that ends in a half (11). In section 14 no area gives exactly a half of a ten-thousandth of an acre, as 158,080,329 is odd. So the direction of halves cannot matter there.

Not checked, as they need data or the code: what *Code* does, the figures of Chintamani, and the sentences on issues.

### What the made-up inputs reach

Each name in the lists of `made_up_2.py` is reached with the seeds 1 to 5 at the usual count. These are: every number of the input at its least and largest value, one below, one above, not whole and missing; each limit of size, just enough and one too many; ties of two and of three; halves, also below 0; each form of a stamp with dates and with days that do not exist, 15 kinds of near misses, 29 February in leap years and others, the years 1899, 1900, 2200 and 2201; names in other cases, with blanks before, after and within, with signs that only look alike, and empty; each reason of a missing figure that a section can give; each reason to refuse, and every pair and all three in one input. Every fourth case is refused on purpose, and exactly the planned reasons hold: a switch in `refuse_first` lists them. For each argument there are cases in which another value gives another answer.

Not reached:

- **Long inputs**: 10^7 lines. Lists have at most about ten lines, but for the cases at a limit.
- **Two ways to one reason in one input**, but by luck: a village twice and a list that is too long.
- **Many years with many periods**: most questions of section 4 are for one to three years, and about two in a hundred for 100.
- **Data like real data**: most values are drawn near the limits.
- **What is no question**: a text in place of a number, or a line with too few fields.

### Can the checks fail?

`examples_2.py` and `made_up_2.py` each see all 129 mistakes, and the worked examples of the words alone see 94. Several were first missed by one of the two, and inputs were added for them. With seed 1 the made-up inputs see a watershed above `W` in a list in 3 cases, a line end behind form b in 5, and a period that begins on the last day of the one before in 7, so a comparison should use the usual count or more. The mistakes were chosen by the writer of the program, so a misreading of the words is not among them.

Section 4 is also computed day by day for 200 inputs, the days of six years are compared with the calendar of the library, and the acres are also found with whole numbers only.

### What a comparison with this program cannot show

That the rule is right, or that it says what CoRE Stack does. If the words are wrong, two programs that follow them agree. If both writers misread a sentence in the same way, they agree too. Where a point of the first list is read in another way, the two programs differ, and then the words have to be settled, not only the programs.

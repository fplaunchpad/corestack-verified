# The drought index SPEI

Sections 0, 1 and 5 of the [rule](../../experiments/coverage/images/rule_8.md) for one pixel, from the bytes of a file to the bytes given out. One question takes the monthly balance of a pixel and gives all values of the three lists, for 1, 3 and 12 months. This is calculation 165 in full: no script carries a figure to another program. The balance is an input, and nothing here says that it is right.

```
native/spei/build.sh                     # proves everything but the real functions, links the program and tests it
python3 -I native/spei/lean/check.py     # ln, sin, pi and the normal distribution, in Lean with Mathlib, 2 min, and 3 GB of disk for a while
python3 -I native/spei/breaks.py         # planted mistakes, two at a time; run lean/check.py keep first
```

## Input and output

`native/build/spei/spei IN OUT`. Each line of IN is one question: whole numbers with blanks between them, and `M` for a missing one.

```
first from to least a b far   then the balance, 12Y + 6 numbers from January of the year `first` on
```

The names are those of the rule, and the balance is in thousandths of a mm. The balance is all that is left of the line, so it has no count in front.

OUT has one line for each. It begins with 0. Then come four values for each entry: the index or `M`, the reason, 1 if it was cut, and m. The entries are those of the rule: 12Y for 1 month, 4Y for 3 months and Y for 12 months, one list behind the other. A question that is refused has one number alone: 2 when the line is no question, else 11 *Size*, 12 *Year*, 13 *Balance*, 14 *Least*, 15 *Scale* or 16 *Far*, the first that holds.

[reference/spei](../../reference/spei/README.md) has the same question and answer as JSON, with the same order of the entries. The proved reader takes words of a line and no JSON, so [against_reference.py](against_reference.py) writes the numbers of the one as the words of the other.

The program prints `done` and ends with 0, also when questions are refused. It ends with 1 for other words than two files, and with 3 when anything fails. OUT is opened when all answers are there, so a full stack leaves it as it was.

With a stack of less than 3,000 words, set by `OCAMLRUNPARAM=l=`, a full stack has another end on x86_64 Linux: the program ends by signal 11 and not with 3. The runtime does not take the fault for a full stack there, since it is in a call of C code. This was measured with 200 years: 1,000 and 2,000 words end by the signal, and 3,000 to 52,000 with 3. OUT was not written in any of them.

## How an index is found

Everything is a whole number. With m sums, `apart` is m(m - 1)L₂ and `bent` is m(m - 1)(m - 2)L₃, so L₁, L₂, L₃, t and r are exact fractions.

[curve_spec.ml](curve_spec.ml) has three functions that give one whole number near a real one, in the unit 10^-36: ln of a fraction, sin(πv) / (πv), and Λ(e). E is made of the first two. An edge is *reached* when Λ(e) + 10^-15 ≤ E, for the two numbers of the program, and *missed* when E + 10^-15 ≤ Λ(e). The program goes up from the edge of -`far` as long as the edges are reached. If the next one is missed, the last one is the index. If it is neither, the answer is reason 5.

For `a` = 100`b` the 801 edges above 0 are in [table_spec.ml](table_spec.ml). For another scale they are worked out, once for each question. No scale is left out. The table is long enough: with this scale `far` is at most 800, and the last edge is that of 801. The code would work out the edges behind it too, and no question asks for one.

| Number of the program | Real number | Error, proved |
|---|---|---|
| E | step 4 of the rule | 6.5 · 10^-16 |
| an edge by its two sums | Λ(e) | 2 · 10^-16 |
| an edge of the table | Λ(e) | 3 · 10^-16 |

## Files

| | |
|---|---|
| [asked_spec.ml](asked_spec.ml), [range_spec.ml](range_spec.ml), [curve_of_spec.ml](curve_of_spec.ml), [curve_spec.ml](curve_spec.ml), [table_spec.ml](table_spec.ml), [index_spec.ml](index_spec.ml), [question_spec.ml](question_spec.ml) | the definition: the question and its line, the refusals, steps 1 to 4, the bounds, the edges of the table, step 5 with the three lists, and the answer. It is also the code |
| [index.ml](index.ml), [run.ml](run.ml) | the name by which the reused program asks for an answer; and what opens files and writes, which is not proved |
| [plain_range.ml](plain_range.ml), [plain_curve.ml](plain_curve.ml), [plain_month.ml](plain_month.ml), [plain_index.ml](plain_index.ml), [rule_plain.ml](rule_plain.ml) | the second statement: the refusals, the sums and the reference, from the reference to the index, the reasons with the three lists, and the answer. Lean reads `plain_month.ml` too |
| [reading_laws.ml](reading_laws.ml), [pair_laws.ml](pair_laws.ml), [sum_laws.ml](sum_laws.ml), [index_laws.ml](index_laws.ml), [list_laws.ml](list_laws.ml), [range_laws.ml](range_laws.ml), [rule_laws.ml](rule_laws.ml) | that both say the same, and that one answer is right |
| [lean/](lean/) | `Asked.lean` says what is proved of the real functions. `Parts`, `Sine`, `Normal`, `Edge`, `Curve`, `Numbers` and `Table` prove the bounds, and `Results` goes from them to the index of a list. `translate.py` writes `curve_spec.ml`, `table_spec.ml` and `plain_month.ml` in Lean, and `check.py` runs the check. `Said.txt` has what Lean has read |
| [build.sh](build.sh), [marks.py](marks.py), [said.txt](said.txt) | the checks, and the contract written out once more |
| [model.py](model.py), [examples.py](examples.py), [effects.py](effects.py), [runner_test.py](runner_test.py), [long_lines.py](long_lines.py), [against_reference.py](against_reference.py), [breaks.py](breaks.py) | tests |

## Proved in Vox

**The program** (`contract` in [build.sh](build.sh)). For each file it gives one line for each line, and each is right by the second statement for the line in its place. All proved code is total: it ends and raises nothing, as long as there is memory and stack. What ties the program that runs to this is the type of `Program.next`, which [run.ml](run.ml) asks for one line after the other and which `said.txt` has in full: the lines from a place on are the one that it gives and then those from the later place on, which is further on in the input, and it ends only where no line is left. `Program.first` is the start of the input. The loop in `run.ml` that asks it and writes each line is read and tested, and not proved.

**The format** (`written_is_read`, `read_is_written`). A question is read from a line exactly when the line is written for it.

**The second statement** says the rule in another way:

| | Definition | Second statement |
|---|---|---|
| a sum | added up along the list of the months | by the places of its months, back from the last |
| the reference | picked out of all sums | year by year, from `from` to `to` |
| L₁, L₂, L₃ | b₀, b₁, b₂ of the sorted list | all pairs and all threes, in any order |
| reason 3 | L₂ is 0 | the first sum stands m times |
| reason 4 | t is 1 or -1 | some sum stands m - 1 times |
| the index | the last edge that is reached, going up | all edges up to it are reached, and the next one is missed |
| reason 5 | the way up ends at an edge that is not missed | there is an open edge behind edges that are all reached |
| the lists | a filter over the months | the month of each entry, by its number in its list |
| refusals | what is in its range | what is outside |

So both ways of the rule give the same three means for every list of sums. Two laws say so together. `one_rising` is about any list and the list that `sorted` makes of it: this one rises, and each value stands in it as often as in the first, so it is the same list in order. Its number of sums, its total, its pairs and its threes are those of the first. `by_the_list` is about any rising list, and so about the sorted one: its pairs and threes are what the rule works out from b₀, b₁ and b₂. How often a value stands has to be said by itself, as 0, 10, 20, 30 and -1, 13, 17, 31 have the same number, total, pairs and threes.

`t_within` and `t_at_ends` are about every list, in any order: t is from -1 to 1, and it is one of both exactly when all but one are equal.

**One answer only** (`no_other`, `no_other_values`). Two answers that are right for a line are equal.

**There is an index whenever there must be** (`only_when_open`). With reason 5 the bounds do not decide. By `Asked.open_right` one of the edges from that of -`far` to that of `far` + 1 is then within 10^-14 of E, and the rule allows 10^-12.

**Reason 5 does occur**, in questions made for it. With a reference of -h, -h, h, h, where h is 3q / 2, t is 0 and a sum of p has E = p / q. For p = 1,573,331 and q = 197,187,574 this is 4 · 10^-18 from the edge of k = 1. The rule allows reason 5 there, and a program with finer bounds would give an index. One thousandth of a mm more or less gives an index here too. In balances made by chance the nearest edge was 1.3 · 10^-7 from E.

**For Lean** (`for_lean`). The reference and the sum of each month with an index or with reason 5, and the scale, meet the two premises of the theorems below, `has_curve` and `is_scale` of [plain_month.ml](plain_month.ml).

Both statements share the types of the question, how a line is read, the functions of [curve_spec.ml](curve_spec.ml) and the table. No law of Vox sees a mistake in the last two, nor one that is made in the definition and in [plain_month.ml](plain_month.ml) alike, such as t with the other sign. Lean does.

## Proved in Lean

The statements are in [Asked.lean](lean/Asked.lean). It has steps 3 to 5 of the rule for a list of whole numbers, the sum of a month and a scale, over the real numbers of Mathlib: L₂ as half the mean over all pairs, L₃ as a third of the mean over all threes, E, the integral N, Λ, and the nearest whole number with its cut. Pairs and threes are those of `List.sublistsLen`, and `log`, `sin`, `pi`, the integral and the normal distribution are Mathlib's.

| Theorem | |
|---|---|
| `normal_right` | N(z) = (1 / √(2π)) · ∫ e^(-u²/2) du is the distribution of `gaussianReal 0 1`. Λ grows strictly, and for each E there is exactly one z with Λ(z) = E |
| `curve_right` | t is above -1 and below 1, and `beyond` holds exactly when r ≤ 0 |
| `index_right` | what `is_index` takes for the index and the cut are the index and the cut of the rule: nearest(z · a / b) when it is from -`far` to `far`, else the end on its side, and with r ≤ 0 -`far` for t above 0 and `far` for t below 0 |
| `open_right` | when `is_undecided` holds, r is above 0 and \|Λ(e) - E\| ≤ 10^-14 for an edge e of a k from -`far` to `far` + 1 |

The table is not trusted: the kernel of Lean works out all 801 edges by the two sums and compares. The only axioms are `propext`, `Classical.choice` and `Quot.sound`.

**What Vox and Lean speak of is the same by one source.** `translate.py` writes [curve_spec.ml](curve_spec.ml) and [plain_month.ml](plain_month.ml) in Lean from the syntax tree of the compiler, and the table from its text. `is_index`, `is_undecided` and the two premises are in these files. So they are not said a second time in Lean, and nothing has to be laid side by side for them. `build.sh` has the checksums of the three files, of the statements and of the proofs for which the check passed, so a change to one of them ends the build. [Said.txt](lean/Said.txt) has what the theorems, the statements and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text.

**No theorem spans both systems.** That the index in the file is the one of the rule follows for a reader who believes that a definition of Vox and its translation mean the same, and who has read:

- [Asked.lean](lean/Asked.lean) against steps 3 to 5 of the rule;
- [rule_plain.ml](rule_plain.ml), which says what is right for a line, with [plain.ml](../watershed_texts/plain.ml) and [common_plain.ml](../images/common_plain.ml), whose words it uses: a value at a place, a number alone, and the first refusal that holds;
- in [plain_index.ml](plain_index.ml), that `is_entry` asks `is_index` for the list `reference` and the sum `run` when the reason is 0, and that `reason` gives 5 for `is_undecided`;
- [plain_curve.ml](plain_curve.ml), [plain_range.ml](plain_range.ml) and the rest of `plain_index.ml` against the rule: the sums, the reference, the reasons 1 to 4, the lists and the refusals. Lean says nothing of them;
- in [asked_spec.ml](asked_spec.ml), `question` and `written`: the format, and which number of a line is which;
- in [text_laws.ml](../watershed_texts/text_laws.ml) and [whole_laws.ml](../watershed_texts/whole_laws.ml), what makes a line right: `cut_into`, how the input is cut into lines, `line_right`, how the words of a line and the answer are read from their characters, and `all_right`, that each line has its answer in its place;
- in [build.sh](build.sh), `contract`, and that `for_lean` gives `has_curve` and `is_scale` for these same arguments.

## The conditions are met

`premises.ml` has a question of four years that is not refused, and a month of it with an index or reason 5. The program gives an index for it. The premise of `only_when_open`, a month with reason 5, is met by the questions below. That is seen by running the program and is no law.

`words.ml` and `letters.ml` have an equation for each of the 149 words of the format and of the second statement, and `marks.py` holds each against the text of its definition. The equations of `words.ml` were written by a script from the definitions and then read.

**What the statements are read as.** [said.txt](said.txt) is what the compiler reads in all statements of `contract.ml`, with every name in full. It has the 7 types that they reach, all types and laws of `program.ml`, the names of the 126 words, and checksums of the statements of `contract.ml` and `premises.ml`, of the equations and of the definitions of all words. [said.py](../said.py) makes it anew in each build and compares it with the text that is kept here. So when a statement, a type or a word gets another meaning, the build stops, however the change is written. Eight words with a star are an exception: their definitions are neither in it nor in its checksums. Seven of them are those of `curve_spec.ml` and `table_spec.ml`. `build.sh` has the checksums of these two files, and Lean says what they mean. For the eighth, the answer itself, `right_values` and `no_other_values` say what it is. Three words have no equation and stand there with their definitions: `sorted` and `put_in`, the sort of the definition, and `code_of`, which is a step on trust. After a wanted change the new text is `native/build/spei/said.txt`, and `said_whole.txt` beside it has in full what the checksums stand for.

## Trusted

Vox with its extensions and Z3, by checksum; the array library of Vox; the step `code_of` of native/zones, which takes a character as its number; Lean and Mathlib; `translate.py` with [vox2lean.py](../lean/vox2lean.py), and that a definition and its translation mean the same; and [run.ml](run.ml), with a checksum of the text that was read and tested.

Nothing here says that the rule is right, or that both statements read it right.

## Tested only

- `examples.py`: examples 21 to 26 with their answers written by hand, the exact case r = 0, three sums for which t = -10^-6 may not be taken for 0, six sums with reason 5 and the sums beside them, places where two readings of the words are near, `b` = 2 with `a` = 100, four sums beside the last edge, both ends of each range, lines that are no question, curves with t near 0, 1 and -1, and 1,000 questions made by chance. The other answers are those of `model.py`, the rule once more with fractions and 80 digits, by the same author.
- `effects.py` changes each of 219 words of three questions alone. Each leads to another answer.
- `long_lines.py`: series of 200 years, and lines of 3,000,000 months, which are refused.
- `runner_test.py`: bytes, files, pipes, names, signals, a full disk and a full stack. The code 3 is asked for with stacks of 8,000 and 4,000 words. With 1,000 words it asks only that the program does not end with 0 and that OUT stays as it was.
- `against_reference.py SEED COUNT` compares the program with [the second program](../../reference/spei/README.md), which another author wrote from the words of the rule alone. 2,000 questions with each of the seeds 1, 4 and 5: none of the 6,000 differs. They have 766,000 entries, 123,000 of them with an index. In some of them E is 10^-12 to 4 · 10^-12 from an edge. Reason 5 is given in none.
- `breaks.py` plants 208 mistakes and settings, and each is refused where it should be. In no case did the solver give up. 3 more changes are no mistake and are accepted.

| Kind | | Refused by |
|---|---|---|
| in the definition, which is the code | 65 | a proof in a law |
| in the second statement, which then says less | 19 | a law |
| in both alike, or in the format or the bounds, which both share | 29 | `words.ml`, and `examples.py` by an answer. Where the change is in a file that Lean reads, by a proof in Lean too: 10 of them. Two are in the bounds alone, which `words.ml` does not have: t up to a millionth taken for 0, as the R package does, and 90 terms for each edge |
| in the bounds and the table: numbers of the table, counts of terms, the margin, ln 2, π², √(π/2); and in `plain_month.ml`: the means, the edges, reason 5, the premises | 23 | a proof in Lean |
| in the statements for Lean, with proofs that fit: a notation behind `//-`, a name of its own in the place of a real one, a statement that says less | 3 | `lean/check.py`, by `lean/Said.txt` |
| an unpacked Mathlib that was made for other imports | 3 | `check.py`, before it uses the copy |
| in `run.ml` | 6 | `runner_test.py` |
| in the statements, or in a type or a word of them, so that they say less or could | 19 | `marks.py` or `said.py`. All proofs hold |
| steps on trust, laws that are false or say less, names hidden, a changed file of another folder or of Lean, emptied tests, another compiler, solver or interpreter | 41 | `build.sh` |

  That a proof fails does not show that the index would be wrong. The proved errors are far larger than the true ones, so Lean refuses also changes that no question would show, such as one number of the table moved by 10^-16. One of the 64 is like this too: with r = 0 taken as within the curve, ln of 0 comes out so far below that the answer is the same.

**A misreading that is everywhere alike**, so in both statements, `words.ml` and `model.py`, passes Vox. Then only an answer by hand, Lean or the second program can show it. A review made twelve such changes. Six of them were seen by the second program alone, and two by Lean alone: the table for `a` = 100 with `b` above 1, and too few terms. These eight have an answer by hand in `examples.py`, and they are planted. For the first seven `model.py` is changed along, and the example still finds them. So the second program alone sees none of the twelve. The one with a larger margin, 10^-11, is seen by Lean and by the second program, and by no example. Sixteen more misreadings were tried in `model.py`. Fifteen of them differ from an answer by hand. The other is about a sum exactly on an edge, and no question was found in which it matters. For a misreading that nobody thought of there is only the second program.

## Speed

Measured on a Mac mini (arm64) with other work on it, for 21 years, which are 357 entries:

| Scale | One pixel |
|---|---|
| `a` = 100, `far` = 800, from the table | 0.09 s |
| `a` = 100, `far` = 300, from the table | 0.07 s |
| `a` = 10, `far` = 80 | 0.11 s |
| `a` = 1,000, `far` = 8,000 | 5.2 s |

200 years with `a` = 100 take 0.9 s. The edges are the same for all pixels with one scale, but each question works them out anew. A logarithm takes 0.13 ms and an edge 0.5 to 0.8 ms.

## How the words were read

- *Size* is for each number of months that is not 12Y + 6 with Y from 1 to 200, so also for 6 months, 24 or none.
- `cut` is 0 when there is no index, and m is given with every reason.
- January to June of the year after the Y years have no entry for 1 and 3 months, but their sums are in the reference when `to` reaches them. So m is at most 201.
- "All but the largest are equal" leaves out a list in which all are equal. That has reason 3, which comes first.

## Reused, without a changed line

`common_plain` and `common_laws` of [native/images](../images/README.md), with `window_spec`, which they open; the reader and writer of lines of [native/watershed_texts](../watershed_texts/README.md); `real_spec`, `walk_spec` and `maps_spec` of [native/zones](../zones/README.md); and `vox2lean.py`, `look.py` and `Look.lean` of [native/lean](../lean/). `build.sh` or `check.py` has a checksum for each. The bounds of [native/gamma](../gamma/README.md) are for its own arguments. Those here are for ln of any fraction of the rule, so they are defined anew.

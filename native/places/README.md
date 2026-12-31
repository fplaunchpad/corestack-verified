# Places: which watershed, which village, which facility

The [rule](../../experiments/coverage/places/rule_1.md) in Vox, sections 3 to 9: the watersheds of a tehsil (3), the watershed of a mine, a site or a conflict (4), employment works in an area (5), facilities inside villages (6), the point that stands for a village (7), the nearest facility of each class (8), and the distance of a group of services (9). These are entries 130, 256, 350, 345 and 344 of the catalogue.

```
native/places/build.sh              # proves everything, links the program and tests it
native/places/build.sh lean         # the same, and then the distances on the sphere in Lean, with about 3 GB unpacked and removed again
python3 -I native/places/breaks.py  # deliberate mistakes, two at a time, after build.sh
native/build/places/places IN OUT   # one question: the answer or the reason why it is refused
```

| Exit code | Meaning |
|---|---|
| 0 | OUT is written, and `done` is printed. A refused question is an answer like others: the reason is in OUT |
| 1 | the words behind the program are not two names |
| 3 | a file cannot be read or written, the stack is full, or anything else fails. OUT is then as it was. When writing itself failed it is not complete. When only `done` cannot be printed, OUT is complete |
| 134 | the system has no more memory. The runtime of OCaml then ends the program. This has no test here |

OUT is opened when the whole answer is there, so IN and OUT can be one file. A file named `-` is a file. An ending by a signal is no success.

## IN

A row of whole numbers of 8 bytes with a sign, the lowest byte first (numpy `<i8`), and nothing else. Every question has the same form:

`section a b c`, then the *asked* rows, then list *one*, then list *two*.

| Thing | Its numbers |
|---|---|
| asked rows, a list | how many things there are, and then these |
| line of a list | a number, then its rows with their count in front, then a place |
| number | `0` for none (`M`), or `1 v` |
| row | `-1` for none (`M`), or its length and its numbers. A text is a row with the Unicode number of each character, a group is a row with its classes |
| place | `0` for none (`M`), `1 x y` for a position, or `2` and an outline. In units of 10^-15 degree |
| outline, part, ring | how many parts and then these; how many rings and then these; how many corners and then `x y` of each |

So a list without a line is the one number 0. The arguments and lists of each section:

| Section | a, b, c | Asked | One | Two |
|---|---|---|---|---|
| 3 | `meet`: 0 `share`, 1 `touch`; `least`; 0 | state, district, tehsil | tehsils: no number, three texts, an outline | watersheds: a number, no row, an outline |
| 4 | `pick`: 0 `largest`, 1 `first`; 0; 0 | none | watersheds, as in 3 | features: no number, no row, a position, an outline or none |
| 5 | 0, 0, 0 | none | the area: no number, no row, an outline | works: no number, no row, a position or none |
| 6 | 0, 0, 0 | none | villages: a number or none, no row, an outline | facilities: a number, one text, a position or none |
| 7 | 0, 0, 0 | none | one line: no number, no row, an outline | empty |
| 8 | `K`, 0, 0 | none | places: no number, no row, a position or none | facilities: the class as number, no row, a position or none |
| 9 | `take`: 0 `far`, 1 `near`; `gaps`: 0 `strict`, 1 `skip`; `K` | none | the distances of the classes 1 to `K`: a number or none, no row, no place | groups: no number, one row, no place |

[ask.py](ask.py) writes such files.

## OUT

Text. Each line ends with a line feed, and one space stands between two figures. `M` is a missing figure. The first line is 0, or the reason.

| Section | Behind the 0 |
|---|---|
| 3 | `found blank empty`: lines found, lines with a blank text, watersheds without an area. Then for each chosen watershed `number share` |
| 4 | for each feature `state number share others` |
| 5 | `in out missing`, then for each work `1`, `0` or `M` |
| 6 | `inside two repeats without`, then for each pair `facility village title`, the title 1 for the name and 0 for the number |
| 7 | `x y`, or `M M` |
| 8 | for each place and each class `state line metres tie` |
| 9 | for each group `distance class k n` |

A refused question has one line in OUT, with the first of these:

| Line | Reason |
|---|---|
| 1 | the file is no question: it ends too early or too late, a count is below 0, a mark is not listed, the section is not from 3 to 9, or a list has something that the table above does not give it. An argument that a section does not have has to be 0 |
| 10 | *Argument* |
| 11 | *Size* |
| 12 | *Range* |

## What is proved

The statements are written out in [build.sh](build.sh), which compiles them as `contract.ml`.

- The laws in front of these fix what the words of the second statement mean, with each limit and each number written there once more: the form of a file, what a line of each list has, the three reasons in their order with every limit, the signs between words, when an edge counts, the rectangle with its west and south side in, when outlines touch, that a half goes up, that lines with one number are one region, and what each line of the answer to each section has to be. The part "The other words" gives an equation, with full names, to the words that these laws leave out: the bytes of a number, how each thing is written in the file, the digits of a figure. It also makes each type of the second statement from any parts, as a type could carry a condition that leaves few values. `build.sh` ends when a word of the ten `_plain` files has no equation there. A side of a ring, a share and a nearest number are given by such equations for lists of any length and for any fraction, and not by examples alone. So the changes of these words that `breaks.py` makes alike in the definition, the code and the second statement end the build. The laws speak of answers of the right form: that a line with more or fewer cells is refused is by `no_other`.
- `right` is the top of the second statement, and is written out there too.
- `text_as_defined`: what the program gives is what the definition says.
- `everything`: for all bytes of IN, the characters that a copy of the loop of `run.ml` makes are the lines of an answer that is right by the second statement for the question in IN, refusals included, and `1` when there is no question. That `run.ml` does the same is not proved but tested.
- `one_question_or_none`: the file is one question, or none.
- `no_other`: two answers that are right by the second statement for one IN are the same, and so are their characters. For section 8 this and `everything` rest on the theorem `step_grows`, that the bounds grow with the metres. It is proved in Lean, and Vox takes it as an argument.

**The shared area** is the area of the set of points that are in both outlines, with "in" as in section 2 of the rule. That is what [native/overlaps](../overlaps/README.md) proves in Lean of `shared` in its `area_spec.ml` (`shared_is_area`, `area_in_degrees`), which is used here unchanged: `build.sh` compares its checksum, and does not run that proof. The laws here say that this function is used, with 10^13 units in a hundredth of a degree, on the corners as they stand in the file, and that a share is the quotient of two such numbers. Vox does not see that proof. So the definition takes 0 for a fraction that has no positive number below its line or is below 0, and that this never happens is by the proof in Lean and not known to Vox.

**Two edges that meet** are those of `number_spec.ml` in [native/near](../near/README.md), where Lean proves that they have a point in common; its file has a checksum in `build.sh` too. The contract also says it in formulas.

**Distances on the sphere**, in Lean ([Asked.lean](lean/Asked.lean)), for the distance of the rule itself, a real number:

- in state 1 the distance is the rounded one, the nearest whole number of metres; no facility of the class has a smaller one, and those counted for `tie` are exactly those that have the same;
- the smallest number of metres that the bounds allow can be unsure only when a distance is less than 10^-15 m from a half. State 4 is given then and in no other case;
- the rounded distance is from 0 to 20,015,114.

**Lean and Vox** share six words: `right`, `straight`, `found`, `sure`, `counted` and `grows`. [words.py](lean/words.py) has one text for each and writes it in both languages, for the contract and for Lean. In the contract, `metres_as_asked` says that the number of metres is `found`, and in doubt when it is not `sure`; `facilities_as_asked` says that in a question that is not refused each facility of a class is `counted`, with the smallest number of the class, unless that number is in doubt; and the argument of `everything` is `grows`. These are the premises of the theorems in Lean. `lean/check.py` compares the six texts that Lean got with those in the contract that Vox checked, sign by sign, and ends when they differ. The contract also says how large the doubt is, 10^41 in units of 10^-72: with a doubt 1,000 times as large all tests of version 2 passed.

Lean speaks of `sphere_spec.ml`, translated from the file. `Asked.lean` has the statements and is compiled before the proofs, which it does not know. [look.py](../lean/look.py) and [Look.lean](../lean/Look.lean) of native/lean then read all compiled files as data, give them to the kernel of Lean again, and look that each of the seven statements has its theorem in [Results.lean](lean/Results.lean), and that this rests on no axiom but the three of Mathlib. [Said.txt](lean/Said.txt) has what the theorems, the statements and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `lean/check.py` refuses any other text. So a file of the proofs that changes how Lean reads a text does not change what is asked, and a comment, a notation or a name that means something else than it seems to mean is seen. `lean/check.py` also refuses the words for such a change, as a second line. This part runs with `build.sh lean` only. Without it nothing but the size of the doubt and the tests holds the numbers to the distance, and the last lines of `build.sh` say so. That a distance never lies exactly on a half, as the rule says, is not proved and not needed.

The rule allows two answers near a half. `no_other` speaks of the bounds in `sphere_spec.ml`, so for these there is one answer, and another right program may differ from it there. State 4 comes when a distance that would round to the smallest number may round to the next. From the size of the bounds that should be within about 10^-17 m for distances of some metres. This figure is not proved. The tests have two such places, 10^-18 m from a half.

| Files | |
|---|---|
| `bytes_spec`, `form_spec`, `read_spec`, `name_spec`, `refusal_spec`, `shape_spec`, `region_spec`, `tehsil_spec`, `site_spec`, `within_spec`, `middle_spec`, `group_spec`, `sphere_spec`, `guess_spec`, `nearest_spec`, `answer_spec` | the definition, in the words of the rule |
| `read_code`, `shape_code`, `region_code`, `seen_code`, `refusal_code`, `tehsil_code`, `site_code`, `within_code`, `sphere_code`, `nearest_code`, `answer_code`, `program` | the code, proved equal to the definition. Sections 7 and 9 run their definition |
| `names_plain`, `shapes_plain`, `tehsil_plain`, `site_plain`, `within_plain`, `middle_plain`, `nearest_plain`, `group_plain`, `refusal_plain`, `whole_plain` | the second statement |
| `read_laws`, `shape_laws`, `region_laws`, `names_laws`, `plain_shapes`, `plain_regions`, `tehsil_laws`, `site_laws`, `within_laws`, `level_laws`, `sort_laws`, `piece_laws`, `middle_laws`, `nearest_laws`, `group_laws`, `refusal_laws` | what the definition says is right by the second statement, and nothing else is |
| `whole_laws` | one answer, and all of it together |

How the second statement differs: a name is its words, not a text that is cleaned step by step; the edges of a ring are counted from two lists of corners; regions are found from one number to the next larger one, without a list of them; the watershed of section 4 is one against which no other stands; the counts of sections 5 and 6 are taken from the input and not from the lines of the answer; in section 7 no longitude is sorted, and a piece is known by how many crossings are not east of its west end; in section 8 each distance is rounded first and the smallest is taken then; a refusal is said by what is wrong; digits are written from the first on.

## What has to be read

A change of the definition alone is caught by the proofs, but for `sphere_spec.ml`, which both statements share: there Lean has to catch it, so only `build.sh lean` does. A change of the second statement that still allows one answer is caught where a law of the contract speaks of it, and not elsewhere. So a reader has to read:

- the contract in [build.sh](build.sh), with `right` and the laws. Its equations have the same words as the files below, some in another order;
- [form_spec.ml](form_spec.ml): the types, `size`, `before`, `row_out`, `rows_out`, `corners_out`, `rings_out`, `parts_out`, `number_out`, `place_out`, `line_out`, `lines_out`, `question_out` and `holds`, which say what a file holds;
- [names_plain.ml](names_plain.ml), all: `in_word`, `low`, `begins_word`, `words`, `same_word`, `same_words`, `is_blank`, `is_same`;
- [shapes_plain.ml](shapes_plain.ml), all: `big`, `counts`, `turned`, `ends`, `how_many`, `odd`, `rings_with`, `is_in`, `between`, `ring_sides`, `sides`, `lies_on`, `common`, `some_common`, `some_pair`, `some_corner_in`, `touching`, `some_side_with`, `point_touching`, `at`, `ring_at`, `rings_at`, `parts_at`, `hundredth`, `sound`, `size_of`, `both`, `is_some`, `is_more`, `is_missing`, `says`, `is_nearest`, `is_share`, `onto`, `parts_of`, `has`, `land_of`, `after`, `lines_after`; the types `side`, `cell`;
- [tehsil_plain.ml](tehsil_plain.ml), all: `nameless`, `all_same`, `is_asked`, `lines_that`, `asked_land`, `belongs`, `row_says`, `rows_say`, `without_area`, `answers`; the types `which`;
- [site_plain.ml](site_plain.ml), all: `some_corner`, `somewhere`, `has_place`, `one`, `none`, `lies`, `all_of`, `meets`, `earlier`, `can`, `first_of`, `no_one`, `no_better`, `besides`, `some_line`, `number_in`, `row_says`, `answers`;
- [within_plain.ml](within_plain.ml), all: `in_area`, `is_work`, `works_that`, `works_say`, `works_answers`, `in_rest`, `villages_with`, `number_of`, `was_there`, `named`, `pair_says`, `villages_say`, `facility_says`, `all_say`, `is_kind`, `facilities_that`, `facilities_answers`; the types `work`, `kind`;
- [middle_plain.ml](middle_plain.ml), all: `can_be`, `at_least_as`, `as_all`, `found`, `seek`, `level`, `crossing`, `crossed`, `up_to`, `some_between`, `is_piece`, `width`, `goes_before`, `in_part`, `of_parts`, `from_west`, `best_piece`, `widest`, `near_to`, `row_says`, `answers`; the types `sought`, `piece`;
- [nearest_plain.ml](nearest_plain.ml), all: `straight`, `farthest`, `metres_from`, `metres`, `in_doubt`, `in_class`, `smallest`, `some_doubt`, `first_at`, `how_many_at`, `four`, `row_says`, `classes_say`, `answers`;
- [group_plain.ml](group_plain.ml), all: `distance`, `better`, `none_better`, `is_answer`, `classes_in`, `distances_in`, `number_in`, `row_says`, `group_in`, `answers`;
- [refusal_plain.ml](refusal_plain.ml), all: `count_of`, `has_number`, `is_outline`, `is_nowhere`, `one_row`, `no_row`, `line_is`, `lines_are`, `is_question`, `some_blank`, `beyond`, `bad_argument`, `rings_and_corners`, `all_things`, `things_of`, `long_row`, `long_line`, `is_there`, `twice_there`, `twice_in_row`, `twice_in_line`, `bad_size`, `far_corner`, `far_in_ring`, `far_in_part`, `far_in_outline`, `far_place`, `bad_number`, `bad_class`, `bad_row`, `bad_line`, `reason`;
- [whole_plain.ml](whole_plain.ml), all: `section_answers`, `alone`, `nothing_more`, `right`, `from_place`, `first_place`, `number_text`, `one_text`, `line_text`, `text`;
- the statements of [Asked.lean](lean/Asked.lean): `radius`, `rad`, `h`, `distance`, `whole`, `whole_range`, `found_sure`, `found_close`, `found_one`, `found_low`, `nearest_right`, `step_grows`, with the six words of [words.py](lean/words.py), and in [sphere_spec.ml](sphere_spec.ml) `beyond` and `short`, which the second statement uses with `across`, `along` and `up`.

**Shared by both statements**, so that a mistake there would be in both:

- the types of a question in `form_spec.ml` and of a cell in `shape_spec.ml`, and how a file is read: `question_out` with the bytes in `bytes_spec.ml`. The contract says these once more in numbers;
- `on_side` and `crossing` of near/`number_spec.ml`, which the contract gives as formulas and Lean in native/near explains;
- `area` and `shared` of overlaps/`area_spec.ml`, for which Lean in native/overlaps is the second statement;
- `sphere_spec.ml`, for which Lean here is the second statement.

`build.sh` compiles the files of the second statement once more in a folder where only these shared parts are, so they use nothing else of the definition. `marks.py` refuses a name of these files that is given twice or hides one of OCaml or of a file that is opened, as the contract could then speak of another word than the statement. Names of fields are left out of this, and `one` and `zero` of three files may hide those of the library of large numbers.

## What is not proved

- `run.ml`: reading, asking, writing, exit codes. `runner_test.py` tests it. The checksum of `run.ml` in `build.sh` only shows that it is the text that was read.
- That enough memory and stack is there, and that the time is short.
- What the rule itself leaves to others: whether a CHOICE is the right one, and whether the lists are complete and the outlines are those of the ground. Its section 11 says what a reader of the figures has to look at.

Trusted: the Vox compiler, its standard library and runtime, and Z3 (known by their checksums), the C compiler and linker of the system (not known by a checksum), Lean (known by one checksum of its program, libraries and compiled files, in the folder of the user's home that the system names) and Mathlib (a checksum is compared, and another one is said and is no error), the array library of Vox, `Fill.blank` of [native/library](../library/README.md), which is linked and not used here, `code_of` of [native/zones](../zones), `translate.py` of native/ground and `vox2lean.py` of native/lean, which it uses to read the syntax tree (both known by their checksums, as are the files in `lean` and in native/lean that check), the proofs in Lean of native/overlaps and native/near, which `build.sh` does not run, the Python at `/opt/homebrew/bin/python3`, and `build.sh`, `trusted.py`, `marks.py` and `lean/check.py` themselves.

## Tests

- `examples.py`: 303 examples, those of the rule and others, worked out by hand from its words: on and beside each limit, each reason and two reasons at once, each tie, each side of a rectangle, signs that look like others, and two places that are less than 10^-17 m from a half.
- `effects.py`: each number of eight questions changed alone. The list of those without an effect has to be the expected one.
- `runner_test.py`: files, pipes, exit codes, small stacks and large files, up to one of 271 MB with 9,600,000 works and an answer above 100 MB, a byte order mark, with up to a million works, 200,000 facilities or 130,000 facilities to choose from, in which all kinds are mixed and the nearest ones stand behind the first 100,000, and `model.py`, a second program in Python by the same author, on 8,000 made-up questions, on 2,500 distances and on both sides of a half for whole metres of each size.
- `breaks.py`: 381 planted changes, with the outcome that each has to have; the run takes 35 minutes. 223 are in the definition, the code or the second statement, and the proofs reject them. 20 are made alike in the definition, the code and the second statement, and a law of the contract rejects them. 30 are in `run.ml` or in numbers and are found by tests, 57 in the files of the build, 30 in what Lean checks and 2 with another home folder. 3 statements that hide a notation, have a name of their own in the place of a real one, or say less, with proofs that fit, are refused by the comparison with `lean/Said.txt`. 8 say the same in other words and have to pass. 8 are other settings, with and without the line that keeps each away.

[against_reference.py](against_reference.py) asks a [second program](../../reference/places/README.md), which another author wrote from the rule alone, the same made-up questions, and compares every number and reason: 42,000 questions, no difference, and no distance for which this program was not sure. It sees all of 33 mistakes planted in a copy of the second program. Lists that are too long are not compared.

**Reviews.** Two reviewers who did not write this folder tried to break it.

- The first planted 60 changes, and five attacks that fitted all files together. It found no wrong answer of the program. It found changes that `build.sh` let pass with a wrong result: a quotient cut off near a million, the last side of a long ring left open, a changed `area_spec.ml` of native/overlaps, and changes of `run.ml`. The general laws of the contract and the checksums are the answer to these.
- The second planted 60 changes in version 2, and found no wrong answer either. None of 40 changes to statements was accepted with a wrong result. It did get a wrong program past `build.sh lean`: a doubt of 10^44, a `words.py` that wrote an empty `right` for Lean only, and proofs fitted to that. The place (0, 0) and the facility (74832, 4496601818) then have `4 0 M 0` and not `1 1 0 0`. The comparison of the words, the law on the doubt, the checksums of the five files that translate and check, and an example with this question each stop it. The repairs of version 3 were not reviewed.

Four texts of `words.py` that ask more of Lean pass the contract, and Lean refuses each, as the proofs do not fit them. Three of these are false, which was proved in Lean once and is not kept here: without the bound below for 1 m, or without the bound above, two numbers of metres are `found`; and with any number of metres for a facility, `nearest_right` fails. The fourth, a longitude of 180 degrees and one unit, asks for more than the rule needs. It would do no harm, and was not proved.

## How the words were read

- An argument that a section does not have is no input of the rule. It has to be 0 here, or the file is no question.
- A number that is no Unicode character is a letter like others, but for very large ones: all from 2^62 - 1 on are read as one letter, and all from -2^62 down as another. So two texts that differ only there are the same name. No text of real characters has such numbers.
- *Size* for parts, rings and corners is one sum over both lists. The lengths of lists are looked at in all lists before the texts, which changes nothing, as all of these are one reason.
- In section 9 a class out of its range that stands twice is *Size*, as that comes first.
- In section 6 a village with a number from -10^9 to 0 is land without a number, and a facility in it and in no other village is paired with 0. The limit of -10^9 is looked at all the same.
- In section 7 the widest piece is compared as a fraction. Pieces of a part that crosses itself are taken from the west as they come.
- In section 8 state 4 is given for a class when the *smallest* number is in doubt, and not when the distance of a farther facility is.

## Lines, reuse and speed

| Definition | Laws | Code | Not proved | Tests |
|---|---|---|---|---|
| 1068 | 1768 | 527 | 11 | 1035 |

Lines without comments and empty ones, counted by `experiments/reuse/count.py`. The definition has both statements. The laws have the proofs in Lean with them. The tests are the files in Python, `marks.py`, `breaks.py`, `lean/check.py` and `lean/words.py` with them. `build.sh`, with the contract, is not counted.

**Reused, unchanged:** a point in an outline from [native/outline](../outline/README.md) (`outline_spec.ml`; its index works on 32-bit numbers and was not used); areas from native/overlaps (`area_spec.ml`; its program reads text and gives other figures); two sides that meet from native/near (`number_spec.ml`); `code_of` from native/zones. **With changes:** the reading of bytes from [native/sites](../sites/README.md), as `bytes_spec.ml`, since near has a file `number_spec` too; the way to translate and check from native/ground; `marks.py`, `build.sh`, `breaks.py` and the runner from native/sites.

**Did not fit:** the nearest things and ties of native/near are those of a flat piece of the ellipsoid with squares of distances, and not of a sphere with rounded metres; the angles of native/ground are kept in units of 2^-80, some 10^-24, and here the square of a distance of some metres, with the radius 1, has to be known to about 10^-29; the points of [native/farm_crops](../farm_crops) are pixels of a map; native/zones counts pixels.

On a Mac mini, wall time with reading and writing. A watershed or village has as many corners as said.

| Input | Time |
|---|---|
| section 3, 114 watersheds of 100 corners and a tehsil of 1,000; of 200 and 2,000; of 400 and 4,000 | 2.2 s; 4.6 s; 14 s |
| section 4, 2,000 sites of 20 corners and 114 watersheds of 200 | 9.6 s |
| section 5, 1,000,000 works in 114 watersheds of 200 corners | 1.4 s, 0.3 GB |
| section 6, 100,000 facilities in 114 villages of 1,000 corners | 0.4 s |
| section 7, one outline of 10,000 corners | below 0.1 s |
| section 8, 300 places, 40 classes, 10,000 facilities; 1,000 places, 40 classes, 100,000 facilities | 2.2 s; 15.5 s, 0.1 GB |
| section 9, 1,000 groups of 1,000 classes | 0.7 s |

**Sections 3 and 4 are slow for ragged borders.** Nearly all of the time goes into making fractions short in `area_spec.ml`: in each hundredth of a degree of latitude a fraction has a factor for each edge at one height. So the time grows much faster than the number of corners, also for the area of one watershed alone, and leaving out latitudes without an edge of one of the two would not help, as an outline in one piece has an edge at each of its latitudes. With borders that go in and out by 2 percent:

| Tehsil and watershed | Time |
|---|---|
| 1,000 and 500 corners | 1.6 s |
| 4 and 1,000 | 15 s; 22 s for a reviewer |
| 1,000 and 1,000; 2,000 and 1,000 | 30 s; 31 s |
| 8,000 and 1,000 | none after 100 s |
| all villages of Chintamani as one watershed | 99 s |

The last two are measurements of a reviewer. Such outlines have to be simplified first, which changes shares a little. The largest inputs that the rule allows, as 10^8 corners, were not run.

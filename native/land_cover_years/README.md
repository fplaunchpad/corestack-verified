# Land cover of the years

The [rule](../../experiments/coverage/land_cover_years/rule.md) in Vox: part C (version 4, the maps in use), part B (version 3) and part A (the merge), with all arguments.

```
native/land_cover_years/build.sh            # proves everything and links the runner, about 50 s
python3 native/land_cover_years/counts.py   # tests: lines and maps written by hand, the runner, counts that the rule states, maps against single histories, about 25 s
python3 native/land_cover_years/breaks.py   # 125 deliberate mistakes: 103 that a proof rejects, 5 that the types reject and 17 that a test finds, about 4 min
python3 native/land_cover_years/against_reference.py   # test: 100,000 made-up cases against a program that another author wrote from the rule
```

## Input and output

`native/build/land_cover_years/run lines` reads one case on each line and writes one line for each. Numbers are decimal, with blanks between them. The first number says which part.

| Line | Answer |
|---|---|
| `1 built water bare plant crop usual` | A: the class |
| `2 year`, then `built water bare plant usual` of 2017, the same five of the year itself, and `crop` | A for any year: before 2017 with the maps of 2017. The other five only have to be whole numbers |
| `3 c2017 c2018 c2019 crop` | A, old variant: the class |
| `4 third wet town n y1 .. yn m crop1 .. cropm` | B: n classes |
| `5 later same again`, the table, `n y1 .. yn m crop1 .. cropm` | C: n classes, then n statuses, 1 final and 0 provisional |

The table is 49 numbers, 0 or 1. Line: the kind A that stays. Column: the kind B that may be corrected to A. Both in the order 1, 2, 6, 7, 8, 12, 13, line after line, and 0 where a kind meets itself. That of the code is in [table.ml](table.ml).

`refused`: a value or a number of years is out of range, or n and m differ. `unread`: the line is not in this format: a character that is no digit, minus, space, tab or return, a word that is no number, too few numbers or too many, a length below 0, or another first number. An empty line is a line, and gets `unread`. A number beyond 63 bits counts as the nearest one of 63 bits. The program reads all lines before it answers.

`run map IN OUT` does part C for a whole map. All values are single bytes.

| IN, from byte | |
|---|---|
| 0 | n, the number of years, 6 to 40 |
| 1, 2, 3 | `later`, `same`, `again` |
| 4 to 52 | the table |
| 53 | for each pixel n raw classes and then n crop classes, 0 for none |

OUT has n bytes with the statuses, which are the same for all pixels, and then n classes for each pixel, in the order of IN. In numpy, OUT after its first n bytes is `reshape(pixels, n)`. If anything in the file is not accepted, it prints `refused`, ends with 2 and writes no file. If a file cannot be read or written, also for want of room, the reason goes to standard error and the program ends with 3. OUT can then be there in part. It ends with 1 for an unknown command.

## Files

| | |
|---|---|
| [years_spec.ml](years_spec.ml), [rounds.ml](rounds.ml), [corrected.ml](corrected.ml) | definition of C |
| [merge_spec.ml](merge_spec.ml), [three_spec.ml](three_spec.ml) | definitions of A and B |
| [words.ml](words.ml), [lines_spec.ml](lines_spec.ml), [map_spec.ml](map_spec.ml) | what a line, a text of lines and a file mean, and what is written |
| [years.ml](years.ml), [merge.ml](merge.ml), [three.ml](three.ml), [program.ml](program.ml), [lines.ml](lines.ml), [map.ml](map.ml) | the code. For B it checks the input and runs the definition |
| [plain.ml](plain.ml), [plain_three.ml](plain_three.ml), and the second half of `merge.ml` | the second wording |
| [laws.ml](laws.ml), [lists.ml](lists.ml), [agree.ml](agree.ml), [three_laws.ml](three_laws.ml), [words_laws.ml](words_laws.ml), [map_laws.ml](map_laws.ml) | proofs |
| [told.ml](told.ml), [told_three.ml](told_three.ml), [places.ml](places.ml), [line_laws.ml](line_laws.ml), [map_told.ml](map_told.ml), [values_told.ml](values_told.ml), and the second half of `lines_spec.ml` | the laws about what is returned |
| [edges.ml](edges.ml), [edges_three.ml](edges_three.ml) | the 28 examples of the rule, proved from the values. A script wrote the calls in the longer proofs |
| [edges_lines.ml](edges_lines.ml), [edges_maps.ml](edges_maps.ml) | 16 lines from their characters to those of the answer, and a map of two pixels from its bytes to those of OUT, proved. The lines, the map and the answers were written by hand, the calls by a script |
| [run.ml](run.ml) | reads and writes, not proved |

## Proved

**The code gives the definition.** `Lines.next` gives the answer to the line at a place in the input, and the place of the next line. `Map.next` gives a row of OUT, first the statuses and then each pixel, and the place of the next row. They begin with the first line and row, go on by one, and say that there is no other only after the last. A place can be used once: asking twice for the same answer is rejected by the types. All proved code is `@ total`: it ends, and it cannot stop the program or write anything. That `run.ml` asks to the end and writes each answer once is tested, not proved.

**From the characters to the answer** ([line_laws.ml](line_laws.ml), [places.ml](places.ml), [lines_spec.ml](lines_spec.ml)):

- `clean_is`: a text gives numbers exactly when it has only digits, blanks, and a minus between a blank and a digit. There are as many numbers as begin in the text.
- `numbers_told` ([values_told.ml](values_told.ml)): the value of each one, digit by digit by ten, with a minus or not, also with zeros in front, and the nearest number of 63 bits beyond these.
- `says`: the numbers of the line stand in the case in the places of the table above. The line is unread exactly when it has no numbers or `Words.read` finds no case, and `no_case` says that then no case is written like it. The answer is one of the two words or numbers with one space between them, without a needless 0, and they are read back as the numbers of the answer.
- `right`: these numbers in the words of the second wording, for all five kinds of line. `why` and `nothing_wrong`: a line is refused exactly when a value is wrong.
- `line_says`, `all_lines`: line j is a piece of the input without an end of line, the next one begins after it, and nothing is left over.

**From the bytes of a map to those of OUT** ([map_told.ml](map_told.ml)), for files up to 10^12 bytes:

- `what_wrong`, `nothing_wrong`: a file is refused exactly when it is short, one of its first 53 bytes is wrong, a class or crop class is wrong, or the last pixel is cut. This is said on the numbers of the bytes.
- `how_many`: a file of k pixels has 53 + 2nk bytes.
- `pixel_says`: year t of pixel p is right for the bytes of this pixel, the three arguments and the table. Its row has n numbers. `status_says`: the row of statuses. That the rows stand in OUT one after another follows from how `run.ml` writes, which is tested.

**Part C, for the answer `o` of every accepted history** ([told.ml](told.ml)):

- `says`: each year in other words. Step 2 is written as words of six letters (X Y X Y X, and so on), without single years and runs. `again` is five rounds. For later years the kind follows from the *result* of the year before. A year that keeps its kind keeps its class.
- `no_new_kind`: gives a year that had the kind. `no_data`: a year is 0 exactly when it was 0.
- `one_change`: a history that changes its kind once comes back unchanged, with every class.
- `nothing_left`, and `Laws.step_3_twice`: step 3 done a second time changes nothing.
- `one_more_year`: class and status of all final years stay when a year is added.
- `rounds_end`: with `again`, one more round changes nothing. It is about the answer for six years. `Laws.rounds_end` has it for step 2 of any history, and `Rounds.fewer` that each round that changes something takes away a change of kind.

**Part B:** `Told_three.says` gives the whole answer in other words: gaps from the raw classes alone, the table as triples of kinds, passes as lists of visits. `kinds`: the kind of each year is one that a year had, or barren with `wet` = 0. **Part A:** `merge_told`, `extended_told`, `old_told`.

**Refusals:** without an answer there is a stated reason (`why`), and with an answer there is none (`no_reason`), for B and C. The same is said in one law for A. For lines and files see above.

## Holes that reviews found before

| Kind | Here |
|---|---|
| Refuses everything | `why` gives a wrong value for each refusal. For a line, `read_back` shows that every case can be written and read, and `edges_lines.ml` has the whole way for all five kinds |
| Empty after a refusal | the parts do not depend on one another. In a map one bad pixel refuses the whole file, as the rule says for an input |
| Same mistake twice | the second wordings of the three parts use the types of the definitions, `Values.item`, which reads a place of the table, and none of their steps. The laws about lines and maps do name `Words.read`, `history_at`, `rule_in` and `Digits.numbers`; `places`, `pixel_says`, `clean_is` and `numbers_told` tie these to the numbers, bytes and characters. One author wrote both wordings. [against_reference.py](against_reference.py) compares the program with one by another author: a test. Two reviews planted 80 mistakes, and what was accepted is in `breaks.py` |
| One direction | refusals, unread lines, 0, and the changes are said both ways: `says` fixes every class |
| Length or outside | lengths of all lists in `says`; `whole_file` for a file. Nothing is said about year 0 or n + 1, which are in no list |
| Empty hypothesis | `one_change` takes a proof about all years from the caller. `Edges.cleared` applies it to trees that are cleared after year 3. `places` asks for lists of at most 10^12 numbers, and the laws of `map_told.ml` for a file of at most 10^12 bytes |
| Claims too much | that 8 and 2 can be guesses is not in the result. The rule says so too. |
| Unlinked argument | the lists of a history are linked by their length. Nothing links `crop` to `y`: a crop class for a year with trees is accepted |
| The runner is not proved | `run.ml`, 24 lines of code: it opens files, goes from place to place, writes the numbers that it gets as characters, prints messages and chooses the exit code. It could leave an answer out or write it twice. `counts.py hand` tests it, also without room for the output, and TEST in `breaks.py` tests that test |
| May stop or never end | all proved code ends. How long it takes and how much memory and stack it needs is not proved: a test gives a line of 40 years 20 s, and 12.5 million pixels of 9 years took 3.3 s and 240 MB. The loops in `run.ml` are not proved to end |

## Trusted and not said

- Vox and Z3; the array library of Vox and its view of a string, whose primitives are in C; `Map_spec.code`, which takes a character as its number from 0 to 255. `build.sh` ends when [trusted.py](../trusted.py) finds any other such step in this folder.
- That the rule is what the team wants: its choices are arguments. That the code of CoRE Stack does the same was not compared here.
- For part B, the code is the definition, so only the second wording and the examples guard it.
- The number that a byte stands for is what the trusted `Map_spec.code` gives, so `edges_maps.ml` begins from the numbers of the bytes. `counts.py hand` begins from a file.
- Counts of section 6 of the rule are tested by `counts.py`, not proved.

## How unclear words are read

- Old variant: the three classes may be 0 to 12, with 5, and not 13. 0 votes like any other class. A 5 without a crop class gives 0 (section 9 of the rule).
- Years before 2017: the five maps of the year itself are no input, so a value out of range there refuses nothing. They still have to be whole numbers. In the same way the maps of 2017 are no input from 2017 on (section 9 of the rule, point 5).
- The 7 diagonal places of the table have to be 0.
- A map with one bad value is refused as a whole. A map without a pixel is accepted.
- The first year in step 4 of part C: "in year 1 it is 2" holds for all n.

## Library

Used unchanged: `values` (reading an array), `best` and `mode` (the old variant). `digits.ml` is a copy of the one in `native/indicators`.

| Did not fit | On what | Smallest change |
|---|---|---|
| `pairs` | the table is one array of 49 numbers, and `pairs` wants lines as arrays and codes without gaps | an answer from one array and a constant width, and a function for the place of a code |
| `codes` | kinds as a table: a proof in another file cannot see the numbers of an array | a law for each table that gives its lines, as `place_of` in `merge_spec.ml` does |
| `fill`, `spelled` | histories are lists here, as a pixel has 6 to 40 years and step 3 goes through them once. `spelled` reads arrays of words | the same blocks for lists |
| `best` in `merge` | the first map above 0 is one `if` for each map | none needed |

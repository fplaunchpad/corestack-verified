# Land cover of the years

The [rule](../../experiments/coverage/land_cover_years/rule.md) in Vox: part C (version 4, the maps in use), part B (version 3) and part A (the merge), with all arguments.

```
native/land_cover_years/build.sh            # proves everything and links the runner, about 40 s
python3 native/land_cover_years/counts.py   # counts that the rule states, and maps against single histories, about 25 s
python3 native/land_cover_years/breaks.py   # 62 deliberate mistakes, about 1.5 min
```

## Input and output

`native/build/land_cover_years/run lines` reads one case on each line and writes one line for each. Numbers are decimal, with blanks between them. The first number says which part.

| Line | Answer |
|---|---|
| `1 built water bare plant crop usual` | A: the class |
| `2 year`, then `built water bare plant usual` of 2017, the same five of the year itself, and `crop` | A for any year: before 2017 with the maps of 2017 |
| `3 c2017 c2018 c2019 crop` | A, old variant: the class |
| `4 third wet town n y1 .. yn m crop1 .. cropm` | B: n classes |
| `5 later same again`, the table, `n y1 .. yn m crop1 .. cropm` | C: n classes, then n statuses, 1 final and 0 provisional |

The table is 49 numbers, 0 or 1. Line: the kind A that stays. Column: the kind B that may be corrected to A. Both in the order 1, 2, 6, 7, 8, 12, 13, line after line, and 0 where a kind meets itself. That of the code is in [table.ml](table.ml).

`refused`: a value or a number of years is out of range, or n and m differ. `unread`: the line is not in this format: a word that is no number, too few numbers or too many, a length below 0, or another first number.

`run map IN OUT` does part C for a whole map. All values are single bytes.

| IN, from byte | |
|---|---|
| 0 | n, the number of years, 6 to 40 |
| 1, 2, 3 | `later`, `same`, `again` |
| 4 to 52 | the table |
| 53 | for each pixel n raw classes and then n crop classes, 0 for none |

OUT has n bytes with the statuses, which are the same for all pixels, and then n classes for each pixel, in the order of IN. In numpy, OUT after its first n bytes is `reshape(pixels, n)`. If anything in the file is not accepted, it prints `refused`, ends with 2 and writes no file.

## Files

| | |
|---|---|
| [years_spec.ml](years_spec.ml), [rounds.ml](rounds.ml), [corrected.ml](corrected.ml) | definition of C |
| [merge_spec.ml](merge_spec.ml), [three_spec.ml](three_spec.ml) | definitions of A and B |
| [words.ml](words.ml), [map_spec.ml](map_spec.ml) | what a line and a file mean, and what is written on a line |
| [years.ml](years.ml), [merge.ml](merge.ml), [three.ml](three.ml), [program.ml](program.ml), [map.ml](map.ml) | the code. For B it checks the input and runs the definition |
| [plain.ml](plain.ml), [plain_three.ml](plain_three.ml), and the second half of `merge.ml` | the second wording |
| [laws.ml](laws.ml), [lists.ml](lists.ml), [agree.ml](agree.ml), [three_laws.ml](three_laws.ml), [words_laws.ml](words_laws.ml), [map_laws.ml](map_laws.ml) | proofs |
| [told.ml](told.ml), [told_three.ml](told_three.ml), [places.ml](places.ml) | the laws about what is returned |
| [edges.ml](edges.ml), [edges_three.ml](edges_three.ml) | the 28 examples of the rule, proved. A script wrote the calls in the longer proofs |
| [run.ml](run.ml) | reads and writes, not proved |

## Proved

**The code gives the definition.** `Program.line` for each line of text, for all parts, from the characters read to those written. `Map.pixels_of` and `Map.each` for a file of maps. `Program.line` and `Map.pixels_of` always end.

**Part C, for the answer `o` of every accepted history** ([told.ml](told.ml)):

- `says`: each year in other words. Step 2 is written as words of six letters (X Y X Y X, and so on), without single years and runs. `again` is five rounds. For later years the kind follows from the *result* of the year before. A year that keeps its kind keeps its class.
- `no_new_kind`: gives a year that had the kind. `no_data`: a year is 0 exactly when it was 0.
- `one_change`: a history that changes its kind once comes back unchanged, with every class.
- `nothing_left`, and `Laws.step_3_twice`: step 3 done a second time changes nothing.
- `one_more_year`: class and status of all final years stay when a year is added.
- `rounds_end`: with `again`, one more round changes nothing. It is about the answer for six years. `Laws.rounds_end` has it for step 2 of any history, and `Rounds.fewer` that each round that changes something takes away a change of kind.

**Part B:** `Told_three.says` gives the whole answer in other words: gaps from the raw classes alone, the table as triples of kinds, passes as lists of visits. `kinds`: the kind of each year is one that a year had, or barren with `wet` = 0. **Part A:** `merge_told`, `extended_told`, `old_told`.

**Refusals:** without an answer there is a stated reason (`why`), and with an answer there is none (`no_reason`), for B and C. The same is said in one law for A, and by `Map_laws.fault` and `no_fault` for a file.

## Holes that reviews found before

| Kind | Here |
|---|---|
| Refuses everything | `why` gives a wrong value for each refusal. For a line, `read_back` shows that every case can be written and read |
| Empty after a refusal | the parts do not depend on one another. In a map one bad pixel refuses the whole file, as the rule says for an input |
| Same mistake twice | the second wordings use none of the definitions, only their types. But one author wrote both. The table, step 2 and the passes are also held by the examples |
| One direction | refusals, 0, and the changes are said both ways: `says` fixes every class |
| Length or outside | lengths of all lists in `says`; `whole_file` for a file. Nothing is said about year 0 or n + 1, which are in no list |
| Empty hypothesis | `one_change` takes a proof about all years from the caller. `Edges.cleared` applies it to trees that are cleared after year 3. `places` asks for lists of at most 10^12 numbers |
| Claims too much | that 8 and 2 can be guesses is not in the result. The rule says so too |
| Unlinked argument | the lists of a history are linked by their length. Nothing links `crop` to `y`: a crop class for a year with trees is accepted |
| The runner is not proved | `run.ml`, 29 lines. `Map.each` says that what it hands over for pixel p is right, not that it hands over every pixel. The order of the bytes of OUT is not proved. `counts.py` tests both |
| May stop or never end | `Map.each` and `run.ml` are not `@ total`. Memory and stack are not looked at by Vox: a line of 6 million numbers ran |

## Trusted and not said

- Vox and Z3; the array library of Vox and its view of a string, whose primitives are in C; `Map_spec.code`, that a character is a byte from 0 to 255.
- That the rule is what the team wants: its choices are arguments. That the code of CoRE Stack does the same was not compared here.
- For part B, the code is the definition, so only the second wording and the examples guard it.
- Counts of section 6 of the rule are tested by `counts.py`, not proved.

## How unclear words are read

- Old variant: the three classes may be 0 to 12, with 5, and not 13. 0 votes like any other class. A 5 without a crop class gives 0 (section 9 of the rule).
- Years before 2017: both sets of maps must be in range, also the one that is not used.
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

# Water bodies, villages and census: a second program

The rule is in [rule.md](../../experiments/pipelines/C/rule.md). `second.py` was written from its words alone, before the data notes, the
faults or any code of CoRE Stack were read. It uses whole numbers only. It is a test of the rule and of other programs. Nothing here is a proof.

| File | |
|---|---|
| `second.py` | the rule: all arguments, all refusals with a reason |
| `examples.py` | the 18 worked examples of the rule |
| `cases.py` | 4,000 random small inputs, every refusal, the largest numbers. `cases.py write FOLDER N` writes inputs and results for another program |
| `inputs.py` | makes the input of Chintamani from the layers |
| `check_inputs.py` | checks that input against the layers with other code |
| `published.py` | compares with functions of CoRE Stack, run from the checkout, and with the published layers |
| `breaks.py` | 43 planted mistakes, and one run without |

`inputs.py`, `published.py` and `breaks.py` need geopandas. The others run with `.tools/venv/bin/python`. The data goes to
`native/build/villages-data/`, which git ignores. From the works it keeps a region, a year and a category, and nothing else.

## Format

**Input.** Whole numbers separated by white space. First the 12 arguments: `slack parts carry first last unknown shared have least unit noarea
keep`. Then 11 tables. Each is its number of entries, and then the entries.

| Table | Numbers in one entry |
|---|---|
| watersheds | area |
| villages | area |
| village rows | village, people, literate, SC, ST |
| overlaps | watershed, village, area |
| works | watershed, year, category |
| works in villages | work, village |
| water bodies | area |
| bodies in watersheds | body, watershed |
| bodies in villages | body, village |
| census points | spread area, capacity, depth |
| points near bodies | point, body |

**Output.** The status. If it is 0, one line for each result: its name and then its numbers, in the order of `RESULTS` in `second.py`. A table
goes region by region, then year by year, then categories 0 to 7. The reason of a refusal goes to standard error.

`keys.json` has the identifiers of watersheds, villages and bodies in the order of their numbers.

## Results

**Examples and random inputs.** All 18 examples agree. The random inputs reach all 144 combinations of the six arguments with two or three values, and with the
refusals every line of the rule in `second.py`. `cases.py` checks each result against conditions that are written without the functions of
`second.py`. For each limit it tries the last value that is accepted and the first that is not. The largest product is 10^18.

**Input.** 114 watersheds, 338 villages with 443 rows, 876 overlaps, 84,891 works, 2,676 bodies. `check_inputs.py` has its own map projection and
its own geometry. Areas agree within the rounding, 688 overlaps within 25 m² by lines 1 m apart, the other 188 within 1.1 m² by lines 10 cm apart, and all other tables exactly.

**CoRE Stack**, `published.py`:

| Step | Compared | Agrees | Differs, and why |
|---|---|---|---|
| 1 | share of a watershed, 876 pairs | 870, within 0.007 points | 6 villages in parts: the code has the share of the last part, up to 10.7 points off. It lists one more pair, below half a square metre |
| 2, 3 | people, SC, ST and four shares, 338 villages | all with `parts` = 1 | with `parts` = 0 the 7 villages with several rows, which the code adds up |
| 3 | shares in the village report, 443 rows | 1,329 | 0 in the code and -1 here where nobody lives. All such rows have the village number 0 |
| 7, 8 | works of watersheds, 2005 to 2025 | 20,854, in every year and category | not in the code: 1,013 of category 2, 2,056 of category 0, and rows for 7 watersheds without works |
| 7, 8 | works of villages, `shared` = 1, `unknown` = 2 | 15,920, in every year and category | the town: 26 here, 832 in the code. 1,008 in shapes without a number, which are no villages in the rule |
| 9 | names of the villages of 2,676 bodies | all, from our numbers | the code counts names: one fewer for 7 bodies. It also counts shapes without a number, for 139 |
| 9 | watersheds of 2,676 bodies, published layer | all | 24 bodies also name 18 watersheds that are not in our data |
| 10 | area of the 212 published census records | all, within 1 m² | |
| 10 to 12 | 6,632 made-up points, 4,915 bodies | all, with `noarea` = 0, `keep` = 0, `unit` = 1 | ties: the code has no rule |

The code leaves the last year out for watersheds, so it is run with a last year one later. With the years as they are, works of the last
year would be missing.

**Totals.** The numbers in the last section of `boundary.md` come out the same: people, works, watersheds that are low, and people carried by each `carry`.

**Mistakes.** Each of the 43 is caught by all the tests that are named for it in `breaks.py`. Tests that are not named were not run on it.

## What this cannot show

- **Census points.** The census file is not available. No real point was matched, and the made-up points leave out what is within 2 m of the limit
  of 90 m, and differences of area that are less than 3 m² apart.
- **Steps 4 and 5**, people of a watershed. CoRE Stack has no such total. Only the examples and `cases.py` test them. The same holds for `main`,
  `home`, `open`, `double`, `rest`, and `carry` 1 and 2.
- **`low` and the shares by category.** The code for them is inside long functions that read a workbook. Not run. `extract_nrega` gives the
  totals of villages, and these agree up to the town.
- **What both sides share.** `published.py` uses the same layers and the same geometry library as the code. If a layer is wrong, or a village
  row does not mean what we think, all agree. `check_inputs.py` has other geometry but reads the texts of the categories by their first words.
- **Dates.** They are read in two ways, and the project's own function agrees by year. Whether the date is the start of the work is not known.
- `cases.py` was written by the author of `second.py`. A misreading of the rule would be in both.
- One tehsil only.

## Where the words were unclear

| Step | Question | Read as |
|---|---|---|
| Status 4, `parts` = 1 | do the known people of a village count towards 10^7 if another row has -1? | no: the sum is -1, so there is none to refuse |
| Status 4 | are rows with the village number 0 checked? | yes, as all rows. They do not count towards the 10^7 |
| Status 4, `parts` = 0 | is a village refused whose rows add up to more than 10^7? | no |
| 1 | the area of a village "of all its parts together", and the overlap: rounded how? | to the nearest whole number, half up. The rule says only that less than half becomes 0 |
| 5 | `rest` if a village takes no part and `carry` = 2 | all its people, as with 0 |
| 7 | the column of category 0 with `unknown` 1 or 2 | it is there, and 0 |
| 8 | eight shares or seven | eight, with one for category 0 |
| 10 | is a spread area of 0 a missing one? | yes, by "at least 1" |
| 11 | `noarea` = 1 with a point whose capacity gives 0 | it has no area |
| Appendix A | is a clock time needed, and are capitals of the month free? | the time is needed. Capitals are free. This never matters here: all 84,891 dates can be read |

**For the rule.** 1,090 works lie in shapes without a village number, 1,008 of them with a known category. The rule counts them as *outside*, together with works
outside the tehsil. The code shows them under the name of the shape. Neither the rule nor `boundary.md` says so.

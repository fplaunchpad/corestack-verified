# Water use and drought of a pixel of 30 m

The rule is `experiments/coverage/evapotranspiration/rule_2.md`, all of it, with its section 7. The program takes one pixel with
1 to 100 crop years and all arguments. It gives annual totals, growth, GPP, MAI, RWDI, WUE, their annual means, the return period
and the intensity of drought, or a refusal.

    ./build.sh                          # proofs in Vox, the runner, the timer and examples.py: 40 s
    python3 -I lean/check.py            # proofs in Lean, unpacks 2.8 GB for the time of the check; `keep` keeps it
    python3 examples.py                 # the fourteen worked examples, the ends of each range, and the text, run
    python3 compare.py 3000             # random pixels against a second program in exact fractions
    python3 breaks.py                   # planted mistakes: each must be rejected
    ../build/water_use/speed 50000

## Input and output of the runner

`build/water_use/run` reads whole numbers from standard input, with spaces or line ends between them. Pixels follow one another:

    first again land months least limit dry need blank
    C  month_1 ... month_C                       the season: how many, then calendar months
    Y                                            how many years, then for each:
        12 aet...   12 pet...                    each row is its length and then its numbers
        14 ndvi...  14 sun...  14 warm...  14 cold...  14 damp...  14 press...
        kind

Units and order are those of the rule. Rows of 12 begin in July, and rows of 14 in June. -1000000000000 means missing, in results too.
The runner writes a line for each result, a name and then numbers:

    pixel N                                      from 1
    refused                                      or:
    return_period, intensity
    year Y, aet, pet, g (14), gpp (12), mai (12), rwdi (12), wue (12), gpp_mean, mai_mean, rwdi_mean, wue_mean       for each year

`g` is step 3 before the fill, from June to July. `gpp` is after it.

- Blanks are the characters 9, 10, 13 and 32. A number is a minus or nothing, and digits. Any other character ends the reading, and a
  number that it touches does not count.
- A row of a wrong length, 0 or more, is a refusal of that pixel, and the next pixel begins behind the numbers that the length counts.
- **A length or a number of years below 0 is no length**: nothing says where the next pixel would begin. It is treated as text that ends
  inside a pixel, and so is a length that leads beyond the last number.
- When the text ends inside a pixel or has something that is no number, the pixels before that one are written, a message goes to
  standard error, and the exit code is 2. The pixels behind it get no answer. Otherwise the exit code is 0, also with refused pixels.
  The message is one line and ends with two numbers: how many numbers belong to the pixels that were written, and how many the text has.
- After an exception, as when there is no memory or the results cannot be written, the exit code is 3, and what was written is not all.
  The system can also stop the program with a signal, and then there is no message.

`pixels.py` writes this input and reads these lines.

## Files

| | |
|---|---|
| `water_spec.ml`, `air.ml`, and the class and `is_close` in `light.ml` | the definition, in the order of the rule |
| `product.ml`, `scaled.ml`, `vapour.ml`, `light.ml`, `water.ml` | the code |
| `digits.ml`, `format.ml`, `program.ml` | characters, numbers and lines. `digits.ml` is a copy from `native/indicators` |
| `plain.ml`, `plain_years.ml`, `plain_input.ml` | the rule a second time, and the laws |
| `plain_words.ml`, `plain_lines.ml` | the characters, the places in the text and the lines a second time |
| `told.ml` | these laws for what the program returns |
| `edges.ml` | worked examples, proved |
| `lean/` | the exponential. `translate.py` writes `air.ml` in Lean, `Air.lean` has the proofs, `Results.lean` what is claimed. `Said.txt` has what the theorems and the translated definitions say as Lean has read them, without notations and with the full names. It was read beside the files that it comes from, and `check.py` refuses any other text. |
| `text_check.sh` | a search in the text for ways round the proofs. `build.sh` runs it |
| `run.ml`, `speed.ml` | not proved |

## Proved

**One contract.** `Program.run_in`: for every text, the words are its numbers, the pixels are read from their places, each has the
answer of the definition, and the pages, the message and the exit code are those of the answers. `Water.pixel`: an answer if and only if the input is valid.
**`run_says` in `told.ml`** says for what `run_in` returns: every figure, no flaw in an accepted input, the text, the places, the pages and
the lines, and the message. `run_refused` does so for refusals. `show_says` and `run_is` say what `run.ml` gets from the two functions
that it calls, `Program.show` and `Program.run`: the second only for when it returns. The laws that compare two pixels, and `tail_law` and `all_there_law`, stand beside them.

**The exponential.** Lean shows for every `warm` from 180,000 to 340,000 that `Air.saturation` is within 2·10⁻⁹ Pa of
611.2 exp(17.67 c / (c + 243.5)), with `Real.exp`. It also shows that every g with `Air.close` has |g - G| ≤ 1, and is 0 where G is 0.
`growth_told` says what `growth` in `Results.lean` is a second time, for each factor by an equation and by its two ends, so that a
cap of 0.95 for the leaf in all files does not pass.
Vox shows that the program computes this `saturation` for each of the 160,001 temperatures, and returns a g with `close`.
Below 0 °C the exponential never changes a result: there es is at most 611.2 Pa, so V is less than 650, the lowest Vlow, and fV is 1.
There the bound of es is proved, but no figure depends on it.

**Laws**, for every accepted input, on the values of input and answer:

- every figure in other words (`year_says`, `drought_says`): R by its two inequalities, a fill as the number between its neighbours,
  sums and counts with all twelve months written out, February by the last digits of the year, the class table by columns,
  the season as a set of months, D, N, period and intensity from the MAI of the answer;
- one fill never reaches further than one month (`one_month`), and between two missing months a missing one stays (`stays_gone`);
- with `again` = 0, two pixels with the same arguments, and two years of them with the same class of land that agree in all values of a
  month and in the NDVI of the months beside it, have the same g, GPP, MAI, RWDI and WUE in that month (`month_alone`);
- **the text**: what each character does in each state (`character_law`), and the array holds the numbers one by one (`array_law`);
- **the places**: which of the first nine numbers is which argument, where the season stands, how many years there are, and where each
  year, row and value of them stands, for rows of any length (`input_law`). A pixel is read when all its lengths are at least 0 and all
  its numbers are there, and only then (`pixel_ends`);
- **the pages**: pixel c begins where the c before it end, and has page c + 1. The program goes on to the end of the text or to words that
  are no pixel, `whole` is true when that was the end and no number was wrong, and the exit code is 0 then and 2 otherwise (`cases_law`,
  `run_says`, `all_there_law`);
- **the lines**: the name and each number of every line for every year, and that there is no line more (`page_law`). The characters of a
  line are read back as its numbers (`tail_law`), and its only line end is the last of them (`tail_one_line`). The name before them is
  written by `run.ml`;
- RWDI and MAI add up to 1,000,000 where MAI is at most that, and RWDI is 0 elsewhere (`rwdi_says`);
- the drought results do not depend on the order of the years (`order_law`), nor on that of the season;
- an accepted input has no flaw (`no_flaw`), and a refused one has one that is named (`flaw_of`).

## Trusted

- Vox with Z3, Lean with its three usual axioms, the OCaml compiler, and the array library of Vox.
- **`lean/translate.py`** and `native/lean/vox2lean.py`. They write `air.ml` in Lean from the syntax tree that the compiler prints. No
  proof joins the two languages. `translate.py` stops at an `open` that is not exactly `open Bigint`, and at every attribute but
  `[@def]`. That `+ - * /` and `<` of large whole numbers mean the same in both is assumed, and that the translator writes each number as
  it stands.
- **By reading alone**: `growth_says` in `plain.ml` gives the eleven values of a month to `Air.close` in the order in which `growth` in
  `lean/Results.lean` takes them, and `growth` is the G of the rule. The class numbers go to it by columns. edges.ml proves the
  usual weather and twelve others, each different from it in one value, or a few. They hold the order and the units at these places, and no more.
  Two of them are the NDVI just below the cap of the leaf, 941,935, and all from 941,936 up.
- `run.ml`, 8 lines: that all bytes are read, that every line and the message are written with their names, and the exit code. And that
  `Program.run`, which makes the two arrays, returns. examples.py runs these: each of the 256 bytes, 1,500 pixels, seasons of 1 to 12
  months, the message. Breaks.py plants mistakes there. A mistake that shows only in a text of another kind is found by nothing.
- **`text_check.sh` and the list of words in `lean/check.py` search the text.** They refuse `external`, `Obj`, `Marshal`, `assume`, extensions,
  all attributes but four, and exceptions and output in proved files in Vox, and `macro`, `notation`, `axiom`, `instance` and others like them in Lean. They know no more of the languages,
  so a way round the proofs that has none of these words is not found.

## Not said

- Whether the choices of the rule are right, or whether the stored data are.
- How long it takes. No law speaks of time. examples.py has a limit of 20 s for 1,500 pixels.
- How much the stack and the memory have to hold. The runner keeps the whole text as a list: 20,000 pixels of ten years need 4.9 GB.
  A larger set has to be given in parts.
- `Program.run` is not proved to end. It can stop in two places: `Fill.blank`, when there is no memory for an array, and where the
  numbers are more than an array can have. `Program.length` says that this is only so above the largest `int`. Its type would allow it to
  stop anywhere: that it has one `raise` is a search in the text. All other proved functions are total, but can use up the stack.
  examples.py runs 107,000 numbers in 9 pixels and 11.7 million in one, and a file of 23 million, 146 MB, was run by hand in 12 s.
- `Program.run_in` does not say which of the up to three allowed g is printed. `Water.pixel` does, so `month_alone` is about it.

## Kinds of hole

| Kind | What holds it here |
|---|---|
| Refuses everything | `run_refused` names a flaw in the input of each refused pixel, so an input without a flaw is accepted. `pixel_ends` says when a pixel is read at all. That an accepted input exists is shown by examples.py, a test |
| Empty after a refusal | a refused pixel is followed by the next one (`cases_law`). After words that are no pixel nothing is answered, and the exit code is 2 |
| Same mistake twice | the table below. The second statement uses of the definition `gone`, `item`, `has`, the types, and `Air.close`, which Lean holds. A wrong reading of the rule in both statements, or in both `growth` and `growth_told`, is held by nothing but the examples |
| One direction | refusal, missing values, unknown and drought years, reading, and the exit code are said in both directions |
| Length or outside | the length of each row, the number of years, pages and lines, and no line more |
| Empty hypothesis | `run_in` takes the scanned text and two arrays, and `run` gives them. The table of vapour has a type that says each value |
| Claims too much | `close` says g within 1 and not the nearest number. compare.py is called a test |
| Unlinked argument | the order of the eleven arguments of `Air.close` in `growth_says` is read by eye, and held by the examples of edges.ml. No theorem links it to `growth` |
| The runner is not proved | `run.ml`, and that `Program.run` returns: tests only |
| May stop or never end | `run_in` is total. Stack and memory are held by nothing, and `run` may raise as said above |
| Trusted types | `build.sh` makes warning 228, an `external` whose type is believed, an error in our own files, and `text_check.sh` refuses what can turn it off. The array library has some |

## What fails when definition and code are wrong together

| Part | Law |
|---|---|
| `first` and the eight arguments, their places | `input_law`. Their ranges: `no_flaw` and `flaw_of` |
| `again` | `gpp_says`, `mai_says`, `wue_says` |
| `land`, `kind` | `month_missing`, `table_says` |
| `months`, `least` | `total_says`, `mean_says` |
| `season`, `limit`, `dry`, `need`, `blank` | `drought_says`, `state_says` |
| The place of the season, of the years and of each row and value | `input_law`. The ranges and lengths: `no_flaw` and `flaw_of` |
| `aet`, `pet`, `ndvi` | `total_says`, `mai_says`, `wue_says`, `green` |
| `sun`, `warm`, `cold`, `damp`, `press` | `growth_says` with Lean, `growth_told`, and an example for each in edges.ml |
| Characters, wrong characters, very large numbers | `character_law`, `array_law` |
| The end of a pixel, a text that is cut, lengths below 0 | `pixel_ends`, `stops_right` |
| Order and number of pixels, a page for a refused one | `cases_law`, `page_law` |
| `year`, `aet`, `pet`, the rows, the means, `return_period`, `intensity` | the value: `year_says`, `drought_says`. The name, the order and the number of lines: `page_law`. The characters: `tail_law`, `tail_one_line` |
| Exit code, message | `run_says`. That run.ml uses them: tests |

## Checks

On an arm64 Mac, 28 December 2026:

| | |
|---|---|
| `build.sh` | passes in 40 s, with the examples. Two warnings 222 say that a proof is slow |
| `lean/check.py` | all proved, 15 s after the unpacking. Only `propext`, `Classical.choice` and `Quot.sound` |
| `breaks.py` | 165 mistakes, none accepted: 21 in the code alone and 89 in definition and code together, rejected by Vox. 16 in what is not proved, each found by examples.py. 10 ways round the proofs, refused by `text_check.sh`. 26 in what Lean checks, five of them refused by the search in the text. 3 statements that have a condition that nothing meets, once in sight and once behind `//-`, or say less, with proofs that fit, refused by the comparison with `lean/Said.txt` |
| `examples.py` | 567 examples, 0 wrong, of which 318 look at the text, the message and the exit code |
| `against_reference.py` | seeds 1 to 3 with 1,500 pixels each: all agree, and g is within 0.5 of G |
| `compare.py 20000 2` | the figures are the same, and g is within 0.5 of G |
| `speed 50000` | about 10 s for a million pixels of ten years on one core, without text. With reading and printing the runner needs about 550 s for a million, given in parts |

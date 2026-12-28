# Water use and drought of a pixel of 30 m

The rule is `experiments/coverage/evapotranspiration/rule_2.md`, all of it, with its section 7. The program takes one pixel with
1 to 100 crop years and all arguments. It gives annual totals, growth, GPP, MAI, RWDI, WUE, their annual means, the return period
and the intensity of drought, or a refusal.

    ./build.sh                          # proofs in Vox, the runner and the timer: 20 s
    python3 -I lean/check.py            # proofs in Lean, unpacks 2.8 GB for the time of the check; `keep` keeps it
    python3 examples.py                 # the fourteen worked examples and the ends of each range, run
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

`g` is step 3 before the fill, from June to July. `gpp` is after it. A row of a wrong length is a refusal of that pixel. When the
text ends inside a pixel or has something that is no number, the pixels before it are written, a message goes to standard error and
the exit code is 2. `pixels.py` writes this input and reads these lines.

## Files

| | |
|---|---|
| `water_spec.ml`, `air.ml`, and the class and `is_close` in `light.ml` | the definition, in the order of the rule |
| `product.ml`, `scaled.ml`, `vapour.ml`, `light.ml`, `water.ml` | the code |
| `digits.ml`, `format.ml`, `program.ml` | characters, numbers and lines. `digits.ml` is a copy from `native/indicators` |
| `plain.ml`, `plain_years.ml`, `plain_input.ml` | the rule a second time, and the laws |
| `told.ml` | these laws for what the program returns |
| `edges.ml` | worked examples, proved |
| `lean/` | the exponential. `translate.py` writes `air.ml` in Lean, `Air.lean` has the proofs, `Results.lean` what is claimed |
| `run.ml`, `speed.ml` | not proved |

## Proved

**One contract.** `Program.run_in`: for every text, the words are its numbers, the pixels are read from their places, each has the
answer of the definition, and the lines are those of the answers. `Water.pixel`: an answer if and only if the input is valid.

**The exponential.** Lean shows for every `warm` from 180,000 to 340,000 that `Air.saturation` is within 2·10⁻⁹ Pa of
611.2 exp(17.67 c / (c + 243.5)), with `Real.exp`. It also shows that every g with `Air.close` has |g - G| ≤ 1, and is 0 where G is 0.
Vox shows that the program computes this `saturation` for each of the 160,001 temperatures, and returns a g with `close`.

**Laws**, for every accepted input, on the values of input and answer:

- every figure in other words (`year_says`, `drought_says`): R by its two inequalities, a fill as the number between its neighbours,
  sums and counts with all twelve months written out, February by the last digits of the year, the class table by columns,
  the season as a set of months, D, N, period and intensity from the MAI of the answer;
- one fill never reaches further than one month (`one_month`), and between two missing months a missing one stays (`stays_gone`);
- with `again` = 0, two pixels that agree in a month, and in the NDVI of the months beside it, have the same g, GPP, MAI, RWDI and WUE
  there (`month_alone`);
- RWDI and MAI add up to 1,000,000 where MAI is at most that, and RWDI is 0 elsewhere (`rwdi_says`);
- the drought results do not depend on the order of the years (`order_law`), nor on that of the season;
- an accepted input has no flaw (`no_flaw`), and a refused one has one that is named (`flaw_of`).

## Trusted

- Vox with Z3, Lean with its three usual axioms, the OCaml compiler, and the array library of Vox.
- **`lean/translate.py`**, 56 lines. The definition that Lean proves about is written from `air.ml` by exchanging words. No proof
  joins the two languages: that `+ * /` and `<` of large whole numbers mean the same in both is assumed.
- **By reading alone**: `Light.is_close` gives its arguments to `Air.close` in the order and the units in which `growth` in
  `lean/Results.lean` takes them, and `growth` is the G of the rule.
- `run.ml`: the bytes, and the way from a line to its characters.

## Not said

- Whether the choices of the rule are right, or whether the stored data are.
- How much the stack and the memory have to hold. The runner keeps the whole text as a list: 5,000 pixels of ten years need 1.4 GB.
  A larger set has to be given in parts.
- `Program.run` is not proved to end, because `Fill.blank` stops the program when there is no memory. `run.ml` is not proved at all.
  Everything else is total.
- `Program.run_in` does not say which of the up to three allowed g is printed. `Water.pixel` does, so `month_alone` is about it.

## Kinds of hole

| Kind | What holds it here |
|---|---|
| Refuses everything | `run_refused` names a flaw in the input of each refused pixel. `pixel_is_read`: words with right lengths are read as a pixel. `flaw_of`: an input without a flaw is accepted. That there is one is shown by examples.py, a test |
| Empty after a refusal | pixels are answered one by one, and a refusal says nothing about the others. After words that are no pixel nothing is answered: `whole` is false and the exit code 2 |
| Same mistake twice | `answer_law`, which uses no helper of the definition except `gone`, `item`, `has` and `Light.is_close`. A mistake in `is_close` and `air.ml` is held by Lean, by `no_growth` and by one worked example. A wrong reading of the rule in both statements is not held |
| One direction | refusal, missing values, unknown and drought years are said in both directions |
| Length or outside | `year_says` has the length of each row, `nth_law` the number of years. A row has no other places |
| Empty hypothesis | `run_in` takes the scanned text and two arrays, and `run` gives them. The table of vapour has a type that says each value |
| Claims too much | `close` is stated with `g` within 1 and not as the nearest number. compare.py is called a test |
| Unlinked argument | the order of the arguments between `is_close` and `growth` is held by reading, the example of the usual weather, and compare.py. No theorem links them |
| The runner is not proved | `year_stands` and `written_out` give the place of each number and the name of each line, the latter for one year. `run.ml` is held by nothing but the tests |
| May stop or never end | `run_in` is total. Stack and memory are held by nothing |

## Checks

On an arm64 Mac, 28 December 2026:

| | |
|---|---|
| `build.sh` | passes in 20 s. Two warnings 222 say that a proof is slow |
| `lean/check.py` | all proved, 10 s after the unpacking. Only `propext`, `Classical.choice` and `Quot.sound` |
| `breaks.py` | 87 mistakes, all rejected: 17 in the code alone, 56 in definition and code together, each by a law, and 14 in what Lean checks |
| `examples.py` | 243 examples, 0 wrong |
| `compare.py 20000 2` | the figures are the same, and g is within 0.5 of G |
| `speed 50000` | 9.5 s for a million pixels of ten years on one core, without text. With reading and printing the runner needs about 500 s for a million, given in parts |

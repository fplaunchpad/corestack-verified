# The week of monsoon onset of a watershed

From the daily rain of the stations and cells of all years since 1981 and the rain cell under each pixel to the day and week of onset of each season. The rule is in `rule.md`, with the settings for the southern peninsula.

## Run

    ./build.sh                                          # proofs and run, about 15 s
    ../../.tools/venv/bin/python compare.py             # Chintamani against reference/inputs and the published layer, 15 s
    ../../.tools/venv/bin/python test.py                # 69 known answers, 500 made-up inputs, 35 s
    ../../.tools/venv/bin/python core_stack.py          # CoRE Stack's own functions on the same rain, 15 s
    ./joined.sh                                         # in front of ../source/season, 60 s
    ../../.tools/venv/bin/python joined_test.py         # 60 s
    ../../.tools/venv/bin/python breaks.py KIND         # code, rule, run, join:, joined: up to 2 min each

`joined_test.py` needs `sky.bin`, which `../source/season/prepare.py` writes.

## What is proved

| File | Contents |
|---|---|
| `onset_spec.ml` | the rule, what is refused, and what an answer is |
| `onset_laws.ml` | first laws, which the program uses |
| `onset_meaning.ml` | the rule a second time, in both directions, with its numbers and places written out |
| `listed.ml`, `onset_kernel.ml` | the program |
| `onset_handover.ml` | from the outline to the onset, and on to the weather of the seasons |

- **Answer.** `onset` is a total function: every input has an answer, and it is right. Only the stack and the memory of the machine can stop it. For each season it gives the Kerala day, onset day, week, how many pixels have their onset on that day, how many of those are fallbacks, how many pixels in all have a fallback, and the mark `Rain`, `Rain_and_fallback` or `Fallback`.
- **What the mark says.** It speaks of the pixels with their onset on the day. Pixels on fallback before that day count towards the half, so they can bring the day forward also with `Rain`. The usual lag includes years that were fallbacks themselves.
- **Refusals.** Each names a condition that is false. `enough` says in other words what input is answered, and `needed` that an answer needs it.
- **Second description.** `onset_meaning.ml` reads the images itself.
  - A day is wet in Kerala when at most 6 of 12 stations have less than 15 mm, and in a cell when 441 cells, each at its place in the image, have 441 times 500 micrometres.
  - The Kerala date is the first day from 22 May on that is wet after a wet day, and no other such day is earlier. The same holds for a cell from its earliest day on.
  - The earliest day is the least that covers the way from 10 degrees north and is not below the mean of the two middle lags less 5 days. The lags are those of the years before the season. Each middle lag has its place counted from below and from above.
  - A pixel has the cell at its place, row by row from the west.
  - Late pixels, and pixels with rain, are counted apart, and give the day, the mark and the three numbers of pixels.

## How it goes into ../source/season

`Weather_spec.season.onset` is the week. `Onset_handover.run` takes the input of the weather and the rain for the onset. It works out the rain cells from the outline (`Cells_spec.listed`), asks for the onset with the place and years of the weather, puts the weeks in and runs `Weather_kernel.run`. The law `set_in` says that the week the drought classes read is the one of `onset_spec.ml` for that year. The weeks given by the caller are not used, but have to be from -1 to 53. -1 does.

- The drought classes take a week only. The answer of `Onset_handover.run` has the marks beside the weather, and the rain cells.
- The law `both_say`: in each year from 1981 that both records have, each cell has the same rain in both on each day from 7 May to 26 August. 27 to 31 August are not compared: `native/indices/real.py` puts the total of week 35 on its first day.
- `Onset_handover.run` is not total. `Weather_kernel.run` and the array of the seasons are filled by library code and then compared, and the program stops when they differ. It also does not say that the weather is accepted.

## What is given, and what the contract does not say

- **The numbers of the stations are not compared with anything. The input has nothing that could show that they are of another day, year or place.** The record names a day for each image, and an image under a wrong day is refused. When rain of the next year stands under the days of this one, the answer has other weeks and no refusal. `data.py` takes the days from the year of the file and the number of the band.
- The same holds for the 10 cells around the part, and for all cells from 27 August on.
- That the watershed is in the southern peninsula. Other regions have other settings.
- `run.ml`, `joined.ml` and `data.py` are not proved.

## Tests

- **Chintamani**, 114 watersheds, 2017 to 2025: day and week equal `reference/inputs` in all 1,026, and the day equals the published one in all. No pixel has a fallback there.
- **Joined**: all 1,026 weeks and 6,579 rain cells are those of `reference/inputs`. With rain taken away in two years the marks 1, 2 and 3 all occur and are those of `second.py`. Changes of one micrometre in 1981, 1990, 2016 and 2025 are refused.
- **Made-up**: 69 answers with values on and beside each limit, and each of the seven refusals. 500 inputs against `second.py`, in fractions and calendar dates, no difference. Seasons with rain 1,674, fallback 877, both 239, 31 August 153.
- **CoRE Stack's functions**: the same day in all 792 cells and seasons.
- **Mistakes**: `breaks.py` plants 86, one at a time, and all are found.
  - 36 in the program and 12 in `onset_handover.ml`: Vox rejects them.
  - 30 in definition, program and proof steps alike: 7 by `onset_laws.ml`, 23 by `onset_meaning.ml`.
  - 8 that Vox accepts, found by tests: 4 in `run.ml`, 1 in `joined.ml`, 2 in which input of the hand-over goes where, and 1 that makes the hand-over stop.

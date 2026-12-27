# The week of monsoon onset of a watershed

From the daily rain of the stations and cells of all years since 1981 and the rain cell under each pixel to the day and week of onset of each season. The rule is in `rule.md`, with the settings for the southern peninsula.

## Run

    ./build.sh                                          # proofs and run, about 15 s
    ../../.tools/venv/bin/python compare.py             # Chintamani against reference/inputs and the published layer, 15 s
    ../../.tools/venv/bin/python test.py                # 58 known answers, 500 made-up inputs, 35 s
    ../../.tools/venv/bin/python core_stack.py          # CoRE Stack's own functions on the same rain, 15 s
    ./joined.sh                                         # in front of ../source/season, 60 s
    ../../.tools/venv/bin/python joined_test.py         # 70 s
    ../../.tools/venv/bin/python breaks.py KIND         # code, rule, run, join:, joined: about 1 min each

`joined_test.py` needs `sky.bin`, which `../source/season/prepare.py` writes.

## What is proved

| File | Contents |
|---|---|
| `onset_spec.ml` | the rule, what is refused, and what an answer is |
| `onset_laws.ml` | the rule in other words |
| `onset_kernel.ml` | the program. `onset i` is right for every input |
| `handover.ml` | from the outline to the onset, and on to the weather of the seasons |

- **Answer.** For each season: Kerala day, onset day, week, how many pixels have their onset on that day, how many of those are fallbacks, and how many pixels in all have a fallback. The mark is `Rain`, `Rain_and_fallback` or `Fallback`.
- **Refusals.** Each names a condition that is false. Input that meets all six is answered.
- **Second descriptions.** The day found is the second of two wet days and no earlier day from the start on is. Days 0, 15 and 116 are 7 May, 22 May and 31 August by the lengths of the months. The day lies in its standard week as `native/indices` has it. Half of the years or more are not above each middle lag, and half or more not below. Half of the pixels or more have onset by the day, less than half by the day before, and some pixel has it on the day. Every season is from its Kerala date to 31 August, in weeks 21 to 35.

## How it goes into ../source/season

`Weather_spec.season.onset` is the week. `Handover.run` takes the input of the weather and the rain for the onset. It works out the rain cells from the outline (`Cells_spec.listed`), asks for the onset with the place and years of the weather, puts the weeks in and runs `Weather_kernel.run`. The law `set_in` says that the week the drought classes read is the one of `onset_spec.ml` for that year. The weeks given by the caller are not used, but have to be from -1 to 53. -1 does.

- `../source/season` has a week only, so a fallback looks like any other onset to the drought classes. The answer of `Handover.run` has the marks beside the weather.
- The two records of rain are compared for each cell and day from 7 May to 26 August, in all years that both have. A record of another place, year or day is refused. 27 to 31 August are not compared: `native/indices/real.py` puts the total of week 35 on its first day.

## What is given, and what the contract does not say

- That the 12 series are those of the stations of Kerala, and that the 10 cells around the part are the right ones. A mistake there is not seen.
- That the watershed is in the southern peninsula. Other regions have other settings.
- `Handover.run` does not say that the weather is not refused. It stops if library code fills an array wrongly.
- `run.ml`, `joined.ml` and `data.py` are not proved.

## Tests

- **Chintamani**, 114 watersheds, 2017 to 2025: day and week equal `reference/inputs` in all 1,026, and the day equals the published one in all. No pixel has a fallback, so only made-up input tests that part.
- **Joined**: all 1,026 weeks and 6,579 rain cells are those of `reference/inputs`.
- **Made-up**: 58 answers with values on and beside each limit, and each of the six refusals. 500 inputs against `second.py`, in fractions and calendar dates, no difference. Seasons with rain 1,698, fallback 918, both 204, 31 August 169.
- **CoRE Stack's functions**: the same day in all 792 cells and seasons.
- **Mistakes**: `breaks.py` plants 55, one at a time, all found. 25 in the program and 6 in `handover.ml` by Vox. 16 in definition and program alike, 9 by the laws and 7 by tests. 4 in `run.ml` and 4 in the definition of the hand-over by tests.

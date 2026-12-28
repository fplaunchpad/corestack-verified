# A plain program for how rain, fire, wind and drought stress a forest

It follows the words of `experiments/coverage/hazards/rule.md` and nothing else. It is a test for other programs: it is not verification and proves nothing. All numbers are whole numbers or exact fractions. No root is taken: 1000 z is compared through its signed square, so there is no error to bound.

- `hazards.py`: `pixel` (sections 2, 3 and 5), `areas` (section 4), `balance` (section 7), `fire` (section 8). `Refused` has all reasons that hold, in `reasons`.
- `examples.py`: every worked example of the rule, then a few inputs that the rule does not work out, then the ends of all ranges. 94 checks, 10 seconds. All agree.
- `made_up.py SEED [COUNT]`: made-up inputs, with counts of what they reach. 20,000 cases take 10 seconds. `case(seed)` gives the kind and the arguments of one case and `answer` what this program says, both ready for JSON.

Run with `.tools/venv/bin/python`. Only the standard library is used.

## Where the words left room

First those that change a figure:

1. **Normal years after `end`, with `always` 1** (step 4). `start` to `stop` may go beyond `end`. Read: they count, as only the condition on the forest period would keep them out. Other reading: nothing after `end` is used. `way` 1, `edge` 10, `index` 0, 20, 0, `green` 500,000, 400,000, 700,000, 0, `end` 2, `always` 1: baseline 600,000, or 500,000. In the code this happens whenever the user chooses an `end` before 2024.
2. **The greenness after `end`** (steps 2 and 5). "Only years from 1 to `end` are looked at" stands in step 2. Read: it is about `tree` alone, so an event in year `end` takes the `green` of the next year. Other reading: state 3. `index` 0, 20, 0, `end` 2, all `green` present: state 4, or 3.
3. **c where there is no baseline** (step 4). "Returned as R(S, c), with c." Read: the baseline is `M` and c is the count all the same. Other reading: c is 0 or `M`. Example 8 with `least` 3: c is 2.
4. **z after `end`** (section 5). Read: z has Y values and all others `end`. Other reading: z ends at `end` too. Y = 3, `end` = 2: three values, or two.

Those that change what is refused:

5. **Refusals outside section 2.** The words are there only for a pixel. Read: they hold for sections 4, 7 and 8 as well. FRP of -1: refused.
6. **Results that no pixel can have** (section 4), such as state 3 with class 2, or class 1 without a resilience class. Read: refused, for each year alone. Other reading: taken as they are, and then the four classes do not add up to state 4. Not looked at: whether the states of a pixel fit each other, as in 4, 0, 4.
7. **Pixels in no watershed** (section 4). Read: their area counts for the 10¹⁸, and they are checked like the others. 10¹⁸ cm² in watershed 1 and 1 cm² in none: refused, or not.
8. **`spread` with `way` 1 to 3.** "Only for `way` 0". Read: it has no effect, but 2 is refused. `M` for any argument is refused.
9. **The arguments of the examples.** "Those of the code for fire" have `stop` 21, which is above Y in nearly all examples and would be refused. Read: `stop` and `end` are Y unless named. The examples also leave out `green` or `tree`.
10. **The example of section 7** has four months, and the shortest input has 18. Read: the first four, with `M` after them.
11. **"Or `M`" in section 8.** Read: for FRP and for the days. FRP without fire days is not refused.
12. **`end` of a watershed** (section 4). It is not in the list of inputs, but is needed if there are no pixels. Read: an argument, 1 to 60.
13. **Several reasons to refuse.** The rule gives no order. A comparison should look at whether both refuse, and not at the reason. A bad `way` is reported alone.

Clear, but easy to miss: the sign of resistance and resilience is put on after rounding, so a half goes away from 0 there, and up for z. A year with a missing map can be filled. A missing `index` outside the forest is state 0 and not 1.

## Planted mistakes

47 mistakes were planted, one at a time, in a copy. `examples.py` finds all. The worked examples of the rule alone find 41. They miss:

- a normal year without `green`, whose `M` is added to the sum;
- areas that are rounded down (900.4999 and whole numbers do not show it);
- pixels in no watershed that are added to another one;
- a gap that is filled from a year after `end`;
- normal years after `end` that are left out with `always` 1;
- a missing `index` outside the forest that gives state 1.

The checks that follow the worked examples are for these.

## What the made-up inputs reach

Every name in the list of `made_up.py`, and every value of every argument but `edge`, with 20,000 cases from seed 1. What was reached is worked out with functions of `hazards.py`, so a mistake there can also hide a gap in the counts.

Not reached: 1,000,000 watersheds and 10¹⁸ cm² (`examples.py` has both), and more than 30 pixels.

## What a comparison with this program cannot show

- That the rule is right, or what the team wants. Both programs follow the same words, with their mistakes. Where both read an unclear place in the same way, nothing shows.
- That CoRE Stack does the same. Its code was not read.
- Anything about the inputs: the maps, the kNDVI, the cells of rain and fire, SPEI, the area of a pixel and its watershed.
- That two programs agree everywhere. Cases are drawn, and most are near limits; they are not like real histories.
- Speed, memory, or the size of whole numbers in the other program beyond the values that are drawn.

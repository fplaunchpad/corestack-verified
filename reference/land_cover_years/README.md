# A plain program for the land cover of the years

It follows the words of `experiments/coverage/land_cover_years/rule.md` and nothing else. It is a test for other programs. It is not verification and proves nothing.

- `years.py`: part A is `merge`, `merge_before_2017` and `merge_before_2017_old`, part B is `version_3`, part C is `version_4`. Each raises `Refused` when the rule gives no result.
- `examples.py`: the 28 examples of section 7 with every variant, the histories in the text of section 6, and ten of its counts. About six seconds. `examples.py quick` leaves out the counts.
- `made_up.py SEED [COUNT] [FILE]`: made-up inputs, with counts of what they reach. 200,000 cases take about seven seconds. FILE gets one case on each line as JSON, about 60 MB for 200,000.

Run with `.tools/venv/bin/python`. Only the standard library is used.

All 28 examples agree, in all variants. So do the counts. Of the 262,144 histories of six years, 1,152 change in a second round and 3,136 end otherwise backwards in time.

## Where the words left room

In the order of how much they can change an answer:

1. **No data in the old variant for years before 2017** (section 4). Read: 0 is a value like others in the vote. So 0, 0, 8 gives 0, and 0, 8, 9 is a tie that gives 0. It could also be left out of the vote.
2. **5 without a crop class in the old variant.** The rule says "take `crop`", and here `crop` is -1. Read: 0, as in point 5 of the merge. It could also be 5 or -1.
3. **Water of unknown season in year 6, when there are more than six years** (section 3, step 4). Step 4 takes the corrected class of year 5, as step 3 decides year 6. Point 4 of section 8 says that the raw class decides "in the first six years". Read: step 4. With the arguments of the code it matters for one history of kinds: 3 3 6 3 6 6 3 gives 3 in year 6, and with the raw class 2.
4. **Which classes the old variant accepts.** Read: those of version 3, and 5. So 13 is refused.
5. **Arguments out of range.** Section 2 refuses "a value" out of range. Read: this holds for arguments too, and for a pair in `may` with kind 0, with two equal kinds, or with a number that is not a kind.
6. **The crop class of 2017, for a year before it.** Read: it is not an input, so a wrong one there refuses nothing.
7. **8.0 and true.** Read: refused, as they are not whole numbers in the input.

One wording: in the table of section 6, "the same" means the same as the raw history, not the same as the column beside it.

## What the made-up inputs reach

Every branch and every refusal. Rare ones are reached about 50 to 150 times in 200,000 cases: a run of two with a single year apart, two pairs with `same`, a second changing round with `again`, and a tree year in a town that becomes built-up.

They miss:

- The history of point 3 above is not aimed at, and may be absent from a file.
- 8.0 and true are not in a file, as other languages may read them as whole numbers.
- A case is refused for one reason most of the time, so the order of the checks is hardly tested. The answer is the same in any order.
- The histories are not like those of real pixels, so the counts say nothing about real maps.

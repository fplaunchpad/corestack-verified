# Predictions for pipeline D

Written on 28 December 2026, after the [rule](rule.md) was settled, after pipelines A, E and C were finished and after version 2 of B, and before any proof of this one. Not changed afterwards.

The library is that of the tag `library-D`. It is the same as `library-B`: nothing was added after B, whose last version is made at the same time as version 1 of this one. So D does not gain from B. The checklist and the brief for reviewers are the same as before.

Reuse is counted in two ways since B: all lines of each library file that the build compiles, and only the items that are used by name, with what they need ([used.py](../../reuse/used.py)). For B these were 45.9% and 24.4%, for version 1 of C 10.9% and 6.2%. B is made of means and shares, as the library is. C is made of joins. D is nearer to C: a table built from the data, a rate looked up in it, and an amount spread with a limit for each pixel.

| | Prediction |
|---|---|
| Share of proved lines from the library (whole files), version 1 | 20%, between 12 and 30 |
| The same, by items used | 8%, between 4 and 14 |
| Whole files, version 3 | 10%, between 6 and 16 |
| Blocks that fit unchanged | rounding, filled arrays |
| Blocks that fit in part | levels (the 29 limits are worked out from the data, and the class falls as the distance grows), sums by key (counts by region and by class), best (the nearest class with a rate) |
| Blocks that do not fit | codes, pairs, means, ratios, shares, mode, tree share |
| What is missing in the library | a histogram with a threshold on its sum, powers without a bound, a table of the keys that occur, spreading an amount in proportion with an upper limit |
| New lines, version 1 | definition 300 to 500, law 900 to 1,600, proved code 500 to 900 |
| *Composition* and *contract* | about half of the new lines |
| Hardest part | the spreading: that repeating the round ends at the one set of full regions, that this set is unique, and that the pixels add up to the amount less the rest |
| Of the first reviewer's 40 changes, accepted by version 1 | 9 to 16, at most three in the proved code alone |
| Of the same changes, accepted by version 2 | 1 to 5 |
| Of the second reviewer's 40 changes, accepted by version 2 | 4 to 11 |
| Of both reviewers' changes, accepted by version 3 | 0 to 3 of 80 |
| Kinds of holes, most frequent first | same mistake twice, then empty after a refusal: the two stages are refused each on its own, and four statuses give different parts of the result |
| New faults in CoRE Stack | none from the proof itself |

The reason for expecting fewer accepted changes than in B, where version 1 took 14: here the amounts have to add up, and a pixel cannot lose more than its area. These laws say something about the result without repeating the definition. If they do not lower the number, laws of this kind protect less than we think.

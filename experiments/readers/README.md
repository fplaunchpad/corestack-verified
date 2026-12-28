# Can somebody else read the specifications?

A trial with four independent readers, 28 December 2026. It asks whether a specification can be understood without its author, and whether a reader can tell that a formal definition says something else than the rule. The specifications are the deviation of the rain with its class, and the older onset ([rule](../coverage/drought/rule_1.md), sections 4 to 6, and [proof](../../native/onset/rain/README.md)).

| Reader | Was given | Task | Result |
|---|---|---|---|
| 1 | [the definition](one/definition.txt), without comments | explain it, then answer 60 questions | 60 of 60 |
| 2 | [the second statement](two/statement.txt), without comments, proofs and the definition | the same | 60 of 60 |
| 3 | [the rule in words](three/rule.md) and the layout of the files | the same | 60 of 60 |
| 4 | the rule, and the definition with [six planted mistakes](planted.json) | find where they differ, by reading alone | all six, and no false one |

The answers that count are those of the proved program ([answers.json](answers.json)). Readers wrote their explanation before they computed anything.

## What it does not show

- **The readers are AI agents.** They read code better than a hydrologist does. That they understand the definition does not show that a scientist would. The same material can be given to a person.
- **One trial for each.** Two short calculations of one author, and the names of functions were left in. Everybody got everything right, so the trial cannot say which form is easier to read.
- **Four of the answers of reader 3 do not count as understood from the text.** The questions gave away which reason of refusal was meant ([changed.md](three/changed.md)). The point of section 7 that says it was missing from the material.
- Readers 1 and 2 saw titles of commits of this repository, among them "older monsoon onset". So their guess what the second calculation is for is not independent.

## What the readers found

*In the rule*: three open places. Two of them, which reason holds when the number of lists is not one more than the past years, and that the day is also looked for when no bin reaches the limit, are answered in section 7 of the rule. That section was left out of the material by mistake, so these are no fault of the rule. The third is one: section 6 did not say that the season is the last year. It does in the present version.

*In the definition*: it does not say how the division of whole numbers rounds below 0. It rounds down. Units and names of classes are only in the comments.

*In the second statement*: it fixes the deviation as a number, and not which fraction for it is written.

*In the science*, named by all three readers who saw only one text:

- The week of the older onset comes from all years together, so a late monsoon does not move it by more than days ([#40](https://github.com/fplaunchpad/core-stack-backend/issues/40)).
- Any rise of the rain from one day to the next counts, however small.
- With `skip`, the rain of the season and the normal can come from different cells, which can make a deficit that is not there.
- One missing day in one past year takes the normal of that week from a cell.
- The limits -19 and -59 look like those of a table of whole percents that are used for exact numbers.

The first, third and fourth stand in the rule as choices or as faults of the code. That readers find them in the formal text alone says that the text carries the science and not only the arithmetic.

## Run it again

`make.py FOLDER` writes the four sets of material and the key into FOLDER. Keep the key away from the readers.

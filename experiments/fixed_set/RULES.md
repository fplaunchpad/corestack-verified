# One set of mistakes for every proof

Fixed on 2026-12-29, before any mistake of this set was planted. Nothing has been run yet.

## Question

Which mistakes does each layer of a proof stop: the proof of the code, the second statement and the laws, the equations of the words, the examples and tests, and the comparison with a second program? So far each proof has met other mistakes, chosen by its own author and reviewers, so the counts of two proofs cannot be compared.

## The twelve kinds

| | Kind | Example |
|---|---|---|
| 1 | A limit takes in its own value, or no longer does | `<` for `<=` |
| 2 | A limit or constant is off by one in its last digit | 7,501 for 7,500 |
| 3 | Missing is read as 0 | a year without data counts as nothing sown |
| 4 | Missing is passed over where the rule asks for a refusal, or the other way round | the mean of the known years |
| 5 | The first or the last of a list is left out | the last year |
| 6 | One place too early or too late | the week before |
| 7 | Two inputs of one type are exchanged | sown and usual |
| 8 | Rounding goes the other way | up at one half, and down |
| 9 | A factor of a unit | hectares and square metres |
| 10 | The other one wins a tie | the later class |
| 11 | The wrong whole: another denominator or group | all land for the land with data |
| 12 | One thing counted twice, or two as one | a village with two lines |

## How a mistake is placed

- For each proof and kind, all places in the definition where the kind applies are listed first, in the order of the build and of the lines. A generator with the fixed seed 20261229 picks one. No one picks by hand.
- A kind without a place in a proof is written down as such. It is not replaced by another.
- Each mistake is planted at three depths: in the code alone; in code and definition; in code, definition, second statement and laws. The equations of the words, the examples and the second program stay as they are.
- A place where the depths cannot be told apart, as when the code is the definition, is planted once and marked.

## What is counted

- A mistake counts only if an input is found on which the changed program gives another answer than the present one. The search has a fixed limit of 100,000 made-up questions, and the examples. A mistake without such an input is listed as "no effect found".
- A change that does not compile for a reason of types or syntax is repaired without a change of its meaning. If that cannot be done it is stopped by the types.
- Every layer is run by itself, also when an earlier one has stopped the mistake. So the table says what each layer would stop alone, and what only that layer stops.
- A stop is an error that names the changed place or an answer that differs. Any other failure, such as a full disk or a time limit, is run again and never counted as a stop.
- The unchanged proof is built first. It has to pass, and each comparison has to see one mistake planted on purpose.

## Order

1. A pilot on five proofs, taken by the same generator from the list of finished folders, gives the time for each build and shows where these rules are unclear. A change of the rules after the pilot is written below with its reason, and the pilot is then run again from the start.
2. All finished proofs, in the state of one commit that is written down before the run.

## What we expect

The proof of the code stops nearly all mistakes in the code alone. It stops none that stand in code and definition alike, unless a law contradicts them. The equations of the words stop most of those at the third depth, and the examples stop fewer: they miss mistakes at limits that no example touches (kinds 1, 2 and 10). The older proofs, which have no equations of words, let more pass at the second and third depth.

## What this cannot show

- Whether the rules are right for land and water. No hydrologist has read them.
- How often people make these mistakes. The kinds come from the reviews so far and from the faults in CoRE Stack, and each has the same weight.
- Anything about proofs of other people. All of these have one team of authors, and most were written by agents.

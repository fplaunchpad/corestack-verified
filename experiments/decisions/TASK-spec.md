# Specify a calculation

`DESCRIPTION.md` describes a calculation. Write a formal specification of what it should compute, in Lean 4 (core and Std only), in this folder: types for the inputs, definitions of the outputs that run, proofs of the properties that someone who relies on the result would expect, and the worked example as a check. `lake build` must pass, without `sorry` or new axioms.

Where the description leaves something open, or you think that it should be otherwise, make a choice in the specification.

## What to hand over

`DECISIONS.md`: a numbered list of the decisions about meaning that the calculation rests on and that someone responsible for it should confirm or change. Give at most 15, the most important first. For each, in at most 50 words: the question, what the description does at present, and what you think it should do, with the reason. Each entry holds one decision. Leave out matters of code style, speed and layout.

Work from `DESCRIPTION.md` and your own knowledge only.

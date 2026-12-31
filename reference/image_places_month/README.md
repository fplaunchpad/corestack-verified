# A plain program for the evapotranspiration of a month, from the place of the pixel

One question of `evapotranspiration of a month` (entry 35), whole: from the longitude and latitude of a pixel, the block of stored weather, the scenes and the stored trees to the figure of each month. It follows the words of `experiments/coverage/images/rule_11.md`, sections 2, 3, 4 and 6, and of what they name in rules 1, 8 and 10. It is a test for another program: it is not verification and proves nothing. Only the standard library of Python is used, and all is worked out in exact fractions.

**What its author had seen.** The rule. Of [native/image_places/month_et](../../native/image_places/month_et/README.md) the README, `et_asked.ml` and `et_format.ml`, which say the form of a line, and the first lines of `runner_test.py`. Not the arithmetic of the place, the proofs, `model.py`, `chains.py` or the other tests. It was written for the first review of that folder. The order of the two means of a whole degree was open then, and was settled later by a run of Earth Engine.

- `image_places_month.py IN OUT`: one question in each line of IN, one answer in each line of OUT. `answer(line)` gives one answer.
- `examples.py [PROGRAM]`: questions with the answer worked out by hand, asked of this program or of another one.
- `made_up.py SEED COUNT`: made-up questions, one in a line, and how often each case is among them.
- `made_up.py SEED COUNT PROGRAM`: the answers of this program against those of `PROGRAM IN OUT`. It ends with an error when one differs.

The form of a question and of an answer is in the README of native/image_places/month_et.

## What the made-up questions reach

The limit of a tree is often exactly the feature of a scene, or a billionth beside it, so a wrong weight, cell or hour gives another leaf. Scenes and images lie near the ends of the windows, and 12 hours beside each other. Of four questions one has a fault or two, for each pair of the ten faults.

`answer(line, order='cell')` takes the mean over the images of the day for each stored cell first, and then the mean of the 16 cells of a whole degree. This is not the rule, which takes the cells of each image first, as seen in Earth Engine with stored images of MODIS. For GLDAS both orders gave the same where we looked (rule 8, section 3, *Missing cells of GLDAS*). `made_up.py` counts the questions that tell the two apart, and ends with an error when they are fewer than 10 in 1,000 or more. With the seeds 1 to 20 and 1,000 questions each they are 14 to 37, and no answer of native/image_places/month_et differs.

## Not reached

- The largest questions. The most here are 4 scenes, but for a fault of *Size*.
- A mistake in the rule itself.
- A reading of the rule that both authors share.

# Tasks

The research question sets the order: can a small library of reusable specs keep independent implementations of an environmental model faithful to one definition?

## Priorities (updated 2026-12-28 14:55 IST)

### Needs KC
- [ ] P1 Find a person to review one of the five pipelines with the same brief as the agents ([plan](experiments/pipelines/README.md)).
- [ ] P0 Make sure that the CoRE Stack team gets the note about the security faults (#932 to #945). It is in #fpl-esg on Slack, with the details.

### To do
- [ ] P2 (KC: later) Draft one page for the CoRE Stack team with the 20 faults that change published figures the most. The fork has more issues and pull requests than anyone will read.
- [ ] P2 Take the area sown and the usual area over the pixels with data in all the years compared, if KC agrees. One 10 m pixel without data in the first eight years makes the area sown normal in every season. None in Chintamani.
- [ ] P1 (KC) Cover all of the science: the 351 calculations of the catalogue ([what counts, and the order](experiments/coverage/README.md)). State: 190 proved, 20 in part, 93 open, 48 that depend on satellite images or a classifier and can only be covered in part.
- [ ] P1 (KC) Prove the pipelines end to end, from the raw data to the published figure ([gaps](experiments/coverage/README.md#end-to-end)). State: the four missing steps are proved, each repaired after two reviews: [pixels in a watershed](native/outline/README.md), [moving a map to another grid](native/regrid/README.md), [landforms](native/landforms/README.md), [drought indices](native/indices/README.md). All three finished pipelines have one contract from files to figures, under review: [crops, drought, runoff and balance](native/source/whole/README.md), [change](native/source/change/README.md) and [terrain](native/source/terrain/README.md). The first now also has the [drought indices from rain and images](native/source/season/README.md), and the [ground area of a pixel](native/ground/README.md) is proved. The third now starts at the [heights of the land](native/source/relief/README.md). The [bounds of the gamma distribution](native/gamma/README.md) are now worked out inside the SPI, and the [ground area](native/source/grounded/README.md) inside all three. The area is inside the third too, and the week of onset and the cropland pixels inside the first. Left: both layers of the first put together, reviews, and reports.
- [ ] P1 Test whether an independent satellite embedding (TESSERA) shows where the land cover map is wrong, and carry the doubt into the figures: the proved programs give a range for each watershed instead of one number. Start with one window of farmland, a blind sample judged from images, and the map before and after the correction over the years. Waits for: the answer of Smayan in #fpl-esg.
- [ ] P1 (KC) Test whether TESSERA finds the errors of the land cover maps against a field survey, better than random choice, map v3 against v4, Sentinel or position ([pilot](experiments/rabi_pilot/README.md)). State: run by a protocol on 5,551 fields. TESSERA finds 196 errors among 250 fields, a plain Sentinel-2 series 134, chance 87; with all bands and radar Sentinel reaches the same. In Uttar Pradesh the winter of the survey does better than another winter, for both (+28 errors among 250, 95% from 5 to 54 for TESSERA). A correction: visiting the map's fallow fields first, with no model, finds as many errors as our first ranking by TESSERA. And with [50 surveyed fields](experiments/rabi_pilot/protocol_fields.md) a model shows no gain over that rule. Next: why the map misses winter mustard in Uttar Pradesh. Waits for: KC, whether to follow this.
- [ ] P2 Say for each proved calculation where its definition comes from: a published equation with its citation, a published procedure, or only the code. Then record with each run the hashes of its inputs, its options and the version of the program.
- [ ] P2 Check the tools in one place for all proofs: the checksums of the compiler, of z3 and of `native/areas/voxc`, no settings from outside (`OCAMLLIB`, `OCAMLPARAM`, `VOX_VERIFY_CACHE`, `PYTHONOPTIMIZE`), and the search for trusted steps. 31 older build scripts do not call that search themselves. Waits for: the reviews and repairs that are running. Done when: one command builds all proofs from a clean copy under these checks.
- [ ] P2 Write out in each contract what the words of its second statement mean, so that an empty one ends the build. Today the READMEs only ask a reader to look. Found in the [drought layers](experiments/coverage/reviews/README.md), which are repaired first. Also in every build script: `CDPATH`, a fixed `python3`, an empty environment.
- [ ] P2 Prove a reader of GeoJSON. Most holes in the first reviews are in reading and writing, and every proof starts after the file is read.
- [ ] P2 Finish the calculations that are proved in part ([counted](experiments/coverage/counted.csv), [joins](experiments/coverage/joins.csv)). Several lack one sum or product.
- [ ] P2 Replace the search tree that groups pixels in `native/whole` with an array indexed by class, soil and slope, and prove it. In one profile the tree takes 57% of the time from pixels to figures. Done when: the figures are the same and the time is measured.
- [ ] P2 Repeat the cloud mask comparison in a wetter tehsil and in 2023-24 (#915). About 6 EECU-hours a tehsil and pair of years.
- [ ] P1 (KC) Build the whole pipeline in Vox, or Lean and Vox, stage by stage. Done for a stage when: the shipped code is proved to meet its specification, its output matches the project's on real tehsils or each difference is explained, two reviewers have tried to break it, and its speed is measured against the Python.
      State: the computation of all five stages is proved, from the land cover map to crops, runoff, water balance and drought, and runs in the browser ([page](native/web/README.md), [stages](native/STAGES.md)). Water (#15) is a choice in the specification. Left: the speed of the new stages against the Python.
- [ ] P2 Decide whether the block that builds one map from several goes into the library. It pays from a third use on, and terrain would be the third. Reviewed: no wrong map or area got past it. Before it goes in, it needs a law that valid sizes are accepted and one that `Everywhere` holds in both directions; both are written and checked in `native/build/zone-review/`. The library is frozen for the first of the five new pipelines, so this waits until that one is counted.
- [ ] P2 Have a new reviewer attack the runoff stage with Lean ([trial](native/voxlean/README.md)) and the generator after its second round of fixes. Then decide whether the other stages gain from it.
- [ ] P1 State the equations of the source papers in Lean with their numbers, and prove that the running code computes them. Done for runoff ([equations](equations/README.md)) and for the drought classes ([printed rules](spec/README.md#the-drought-manual-as-printed)). Left: SPI, VCI and MAI, which the drought code takes as inputs, and a second reader to compare the printed rules with the manual.
- [ ] P1 (KC) Verify the code itself, for the seasonal water totals and the soil areas: types, refinement types (Vox) and a Lean proof, against the same later versions. The guards so far, Lean included, only compare figures on chosen inputs. Done when: a change to the code breaks the proof, or we know why this cannot be done at a fair cost.
- [ ] P1 Measure what it costs to update each kind of guard when a definition changes on purpose, as with the land-cover class added on 17 November 2026.
- [ ] P1 Sort the confirmed faults by what would have prevented them: a type, a refinement, a specification, a check at run time, or nothing of the kind. This says how much of the pipeline a verified library can protect.
- [ ] P2 Fix #17 (missing crop data written as 0). Alina agrees that 0 is wrong and lists where it matters.
- [ ] P2 Check the other new findings of the checklist test on Earth Engine, and draft issues for those that hold ([others.csv](experiments/checklist/others.csv)).
- [ ] P2 Check each spec against past fixes: it should reject the code before a fix and accept the code after. State: done for runoff, cropping intensity and surface water. The local drought rules have had no fix.
- [ ] P2 Design the fair comparison for the paper: people who have not seen these faults review the same code with and without the library.
- [ ] P2 Ask a hydrologist to read the runoff and drought definitions.
- [ ] P2 Measure #20 on real watersheds. The published layers do not hold the vegetation and moisture values it needs.
- [ ] P3 Merge the last glue of the [joined pipelines](native/source): numbers with grid and outline, and the cell under a centre. About 220 lines fewer, by an estimate. It answers no question of ours.

### Running
- Repair after the first review: [pixels, figures, storage, mask and tiles of a drought layer](native/drought_layers/README.md), 5 calculations, proved.
- Proof: [the indicators of a village](experiments/coverage/report_indicators/rule_2.md) (4 calculations).
- Second program: places, facilities and village records ([positions](experiments/coverage/places/rule_1.md), [records](experiments/coverage/places/rule_2.md)), 11 calculations.
- Second program: water bodies, shapes and shared helpers ([shapes](experiments/coverage/shapes/rule_1.md), [grids and tables](experiments/coverage/shapes/rule_2.md)), 22 calculations. After these, 40 calculations have no rule: the 38 figures in the text of the reports, and what is missing of entries 289 and 292.
- First review: [farm boundaries and the crops of a farm](native/farm_crops/README.md), 5 calculations, proved.
- Proof: [streams, rocks, recharge and CLART classes](experiments/coverage/sites/rule_1.md) (7 calculations).
- Proof: [aspect, soil figures and planting sites](experiments/coverage/sites/rule_2.md) (5 calculations).
- Second review: [the indicators of a watershed in the reports](native/report_indicators/README.md), 11 calculations, proved.

### Waiting on others
- CoRE Stack team: how to treat water (#15), before any fix to #13 and #14. What was intended in #20. The other issues without a PR end with a question or say what is missing.

### Done recently
- [x] 2026-12-28 Proved nine calculations of [the water use of a pixel](native/water_use/README.md) (tag `water-use-v3`).
- [x] 2026-12-28 Proved seven calculations from [rain to wells](native/wells/README.md) (tag `wells-v3`).
- [x] 2026-12-28 Proved eleven calculations of [land cover over the years](native/land_cover_years/README.md), versions 3 and 4 among them (tag `land-cover-years-v3`).
- [x] 2026-12-28 Proved ten calculations of [areas of groups of classes](native/class_areas/README.md), cropping intensity among them (tag `class-areas-v3`).
- [x] 2026-12-29 Proved [the water and drought of a farm](native/farm_water/README.md), 5 calculations, after two reviews.
- [x] 2026-12-28 Proved [the forest maps before the model](native/forest_maps/README.md), 6 calculations, after two reviews.
- [x] 2026-12-28 Proved [the weeks of a drought and its causes](native/dry_weeks/README.md), 3 calculations, after two reviews.
- [x] 2026-12-28 Proved [the onset of the monsoon and the rain against the normal](native/onset/rain/README.md), 5 calculations, after two reviews.
- [x] 2026-12-28 Proved [what a water body or a point lies near](native/near/README.md), 7 calculations, after two reviews.
- [x] 2026-12-28 Proved the [check of a forest model](native/judged/README.md), 4 calculations, after two reviews.
- [x] 2026-12-28 [The compiler is asked](native/total.py) which functions of a proof are total. No theorem of a finished proof lacks it. [Readers](experiments/readers/README.md) understood two specifications without their author, and found all six planted mistakes.
- [x] 2026-12-28 One [search](native/trusted.py) lists every step that the proofs take on trust, in all folders. Two second reviews had silenced the warning about such a step. No committed proof does, and every allowed step is a character's code, a length, a tested read, or outside the proofs.
- [x] 2026-12-28 Took [eight calculations](native/completions/README.md) from proved in part to proved (tag `completions-v3`).
- [x] 2026-12-28 Finished the [plan of five pipelines](experiments/pipelines/README.md): [results](experiments/pipelines/results.md). All five are proved, with two reviews each.
- [x] 2026-12-28 Merged the glue of the [joined pipelines](native/source): 819 lines fewer in two parts. Vox proves the [old and new contracts equal](experiments/reuse/merge/README.md) for every input and answer. No figure changed.
- [x] 2026-12-28 Proved the [indicators and trends of the reports](native/indicators/README.md), pipeline B, from the characters that are read to the lines that are written (tag `B-v3`). None of the 96 changes of two reviewers gets through.
- [x] 2026-12-28 Proved [villages, works and water bodies](native/villages/README.md), pipeline C, from the numbers that are read to those that are written. Of 105 mistakes by two reviewers 4 get past the proofs, and the examples find these.
- [x] 2026-12-28 Repaired the [drought join](native/source/drought/README.md) and the gamma bounds after two reviews. Each weekly class says whether it is certain when an index is missing. In Chintamani all are.
- [x] 2026-12-28 Repaired the [ground area layer](native/source/grounded/README.md) after two reviews. None of the 40 changes that both reviewers made to definition and code together gets through, from 28.
- [x] 2026-12-28 Plantation suitability is through the plan (tag `E-v3`). Version 3 accepts none of the 100 changes of two reviewers, and 30 lines are not proved. Next in the plan: pipelines C, B and D.
- [x] 2026-12-27 The week of onset and the cropland pixels are [joined to the drought classes](native/source/drought/README.md). No weekly class of Chintamani changed. A watershed with a pixel seen in fewer than eight years is refused; none is in Chintamani.
- [x] 2026-12-27 The ground area is worked out inside terrain too, with landforms given and with heights.
- [x] 2026-12-27 Repaired the [terrain figures from heights](native/source/relief/README.md) after two reviews. Slopes are taken on the grid of the heights, as CoRE Stack does. No label of Chintamani changed.
- [x] 2026-12-27 The driest windows of rain now get an SPI class, which our gamma bounds had left open. The bounds are inside the SPI, and none of 22,572 windows of Chintamani is open. Lean and Vox are tied by a proof, with a trusted translator.
- [x] 2026-12-27 Repaired the drought indices, the [week of onset](native/onset/README.md) and the [cropland pixels](native/cropland/README.md) after two reviews each. No figure of Chintamani changed. The week of onset is proved to give an answer for all good input.
- [x] 2026-12-27 The [ground area of a pixel](native/source/grounded/README.md) is worked out inside the contracts for crops, runoff, balance, drought and change. The figures are proved to be those with the areas given.
- [x] 2026-12-27 Third reviewer of the water areas ([log](experiments/pipelines/log.md)). Version 3 accepts 20 of 40 new changes, 10 of them in the runner and 6 made in both descriptions of a figure. We had expected 0 to 3. So a second description catches slips, and does not end the search.
- [x] 2026-12-27 Proved version 1 of plantation suitability ([what is proved](native/suitability/README.md)). It gives every number of the second program that was written apart from it. 16% of its proved lines come from the library, and we had predicted 37%.
- [x] 2026-12-27 Proved the [week of monsoon onset](native/onset/README.md) and the [cropland pixels](native/cropland/README.md), the last two calculations that the drought classes took as given. Both give the values in use for Chintamani. They led to #991, with a fix (#992).
- [x] 2026-12-27 Repaired the contract from files to [crops, runoff, balance and drought](native/source/whole/README.md) after two reviews. No figure of Chintamani changed.
- [x] 2026-12-27 First reviewer of the water areas ([log](experiments/pipelines/log.md)). Of 40 changes, version 1 accepts 15, the version after a second look 8, and the one after the checklist 1. All five planted holes were found.
- [x] 2026-12-27 Two reviews and a repair for each of the four missing steps. They found a wrong mean in our landforms without clipping, and a drought class that could be too severe at exactly 40%. Neither changed a figure of Chintamani that we had compared.
- [x] 2026-12-27 Wrote second programs for all five pipelines, from the words of the rules alone ([log](experiments/pipelines/log.md)). They agree with CoRE Stack's functions but for known faults. This is a test, not a proof. It led to #989 and #990, and to one more case in #986.
- [x] 2026-12-27 Built the third pipeline, land cover on terrain ([what is proved](native/terrain/README.md)). It gives all published labels of Chintamani. 36% of the proved lines are reused after two reviews, and we had predicted 60% ([result](experiments/reuse/terrain.md#results)). A reviewer got 32 of 61 changes past the first version, all fixed.
- [x] 2026-12-27 Measured whether we need the Apple GPU. Runoff and ring means on elevation do not. For nine years of Chintamani, grouped runoff in plain C takes 0.18 s on one core, against 0.24 s for every pixel on the GPU. Making land cover maps from satellite images was not measured. Notes: `native/build/gpu/README.md`, not in the repository.
- [x] 2026-12-27 Wrote the rules for the other four pipelines, B to E ([log](experiments/pipelines/log.md)). They led to #976 to #978, #980 to #985 and #988, three with a fix (#979, #986, #987).
- [x] 2026-12-27 Wrote the rule for water areas by season ([rule](experiments/pipelines/A/rule.md)). It led to #970 to #973, two with a fix (#974, #975).
- [x] 2026-12-27 Wrote the terrain rule as a second program ([comparison](reference/terrain/README.md)). It gives all published labels of Chintamani: 114 for terrain, 114 for plains and 5 for slopes. This is a test, not a proof. It led to #968, with a fix (#969).
- [x] 2026-12-27 Stated the terrain rule in Lean, with a proof of when rounding cannot change a label ([Terrain](spec/Envspec/Terrain.lean)). A test finds no difference from the definition in Vox, and no proof ties the two.
- [x] 2026-12-27 Read CoRE Stack's terrain code and the reports that use its labels. Posted #962 to #965 (#963 and #964 wait for a decision of the team), with fixes for #962 and #965 (#966, #967). The comparison in #957 is computed and shown nowhere.
- [x] 2026-12-27 Had the map builder attacked. One contract was too weak: the program could refuse every input and still compile. A fix is written.
- [x] 2026-12-27 Built the second pipeline, change of land cover ([what is proved](native/change/README.md)). 36% of its proved lines come from the library, and we had predicted more than half ([result](experiments/reuse/README.md#results)). A reviewer found two contracts that were too weak, both fixed.
- [x] 2026-12-27 Proved the way from the pixels of a watershed to its figures in one program ([whole](native/whole/README.md)). A reviewer found that runoff could be accepted for pixels that are not those of the map. Fixed, with tests for files that do not belong together.
- [x] 2026-12-27 Wrote general blocks and twelve calculations from the catalogue with them ([library](native/library/README.md)). 5 of the 12 need no rule of their own.
- [x] 2026-12-27 The browser page uses the proved joins, in place of `chain.js`.
- [x] 2026-12-27 Proved the joins between the stages after the class areas: dates, seasons, codes, units and what is handed on ([joins](native/join/README.md)). 48 wrong joins are rejected, among them rain and runoff swapped. Two reviewers found contracts that were too weak and one wrong definition, all fixed. Chintamani takes 5.2 s on one core and 0.7 s on eight.
- [x] 2026-12-27 Read the 2016 edition of the drought manual. Its rule does not have the fault, so the update of 2020 brought it in. The Earth Engine code follows 2016 but leaves out "or severe". Both are proved ([details](spec/README.md#the-drought-manual-as-printed)), and #20 has the finding.
- [x] 2026-12-27 Compared the drought rules on Chintamani, 2017 to 2025 ([output](reference/drought/rules_compared.txt)). The manual's rule as printed finds 347 weeks of moderate or severe drought, and CoRE Stack's local rule 1,264.
- [x] 2026-12-27 Stated the rules of the 2020 drought manual in Lean as printed. The manual's rule can get milder when things get worse. CoRE Stack's local rule is proved to be the mildest repair. Corrected our README, which had called "mild" a class of the manual.
- [x] 2026-12-27 Moved the runoff stage to the Vox and Lean trial. The compiled function is proved to be the printed equation, rounded down. The mistake of the Earth Engine code passes every bound, and only the proof about the equation rejects it.
- [x] 2026-12-27 A new reviewer got wrong contracts past the generator in seven ways, for example with `export` and local `csimp`. Those from code that can be checked are refused. A Lean file that attacks the build is not, and the README says so.
- [x] 2026-12-26 Two reviewers got false contracts past the generator of the Vox and Lean trial, for example with numerals that have another meaning. Lean's kernel now checks each statement that is written for Vox, and all their cases are refused.
- [x] 2026-12-26 Compiled a Lean function and Vox code to one program, with the Vox contracts written from the Lean theorems ([trial](native/voxlean/README.md)). Changing a theorem, a contract or the code stops the build.
- [x] 2026-12-26 Compared model 6 of Mishra et al. 2005 with model 2 in Chintamani ([result](reference/model6/README.md)). Dry years get two to four times the runoff.
- [x] 2026-12-26 Checked the runoff equation against Mishra et al. 2005: model 2 of table I is the equation that we proved.
- [x] 2026-12-26 Proved that the runoff program computes the printed curve number equation over the real numbers, with no formula kept equal by hand. Two reviewers found no wrong figure. They found one statement that was too weak and a translator that was too lenient, both fixed.
- [x] 2026-12-26 Found why the published rain is about 4 km off and opened #946 with a fix (#947): the download starts its grid at the corner of a box and not at a GSMaP cell.
- [x] 2026-12-26 Ran the pipeline on Chintamani in the browser with the proved code. Two reviewers tried to break it: no wrong figure in the proved part, one wrong column on the page and several claims that were too strong, all corrected.
- [x] 2026-12-25 Measured what the missed clouds do in Chintamani (#915): with another mask, 38% of the cropland points change class in 2022-23, against 14% in 2020-21 ([details](reference/landcover/README.md)).
- [x] 2026-12-25 Confirmed the security faults on a local copy, opened 14 placeholders and sent the details to #fpl-esg.
- [x] 2026-12-25 Brought `main` of our fork up to upstream (39b93419, the revision that was read).
- [x] 2026-12-25 Labelled the issues on the fork by state (`needs-decision`, `fix-ready`), area and impact, and posted 39 additions and corrections.
- [x] 2026-12-25 Read every code file of the backend, 273,845 lines in 736 files, and posted what a second run confirmed ([findings](reference/findings/README.md)). A blind second reading of 5% found about 3 real faults that the first one had missed, next to 26 that it had.
- [x] 2026-12-25 Finished the class areas stage: proved in Vox, reviewed twice, and 1.6 times as fast as the project's function on Chintamani ([what is proved and what is not](native/areas/README.md)).
- [x] 2026-12-24 Read the local code with seven agents. Posted #42, #44, #46, #48 and #50, with fixes for the first four on our fork. #42: the groundwater total starts from 0 every year in the published layers.
- [x] 2026-12-24 Compared a Lean specification used as a test oracle with tests and a Python reference: no difference found, in a test that was too easy. No guard verified the code itself ([experiments](experiments/README.md)).
- [x] 2026-12-24 Opened a pull request for #16 on our fork (#41), after Alina confirmed that every year should count.
- [x] 2026-12-24 Posted #40: the monsoon onset in the Earth Engine drought layers is nearly the same every year.
- [x] 2026-12-24 Posted #37 and a fix for land under clouds, which had no runoff.
- [x] 2026-12-24 Checked the cropped share in two published drought layers. The first year is not always 100%, as the Earth Engine code would give, so nothing was posted. These layers probably come from the local pipeline.
- [x] 2026-12-24 Posted #35 and a fix for areas and river lengths in the reports. The missing terrain section is not a fault that anyone sees: nothing uses `gen_multi_mws_report.py`.
- [x] 2026-12-24 Measured and posted #33: VCI in the GEE drought layers is low where crops are green. The fix is open as a pull request on our fork.

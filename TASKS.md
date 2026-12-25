# Tasks

The research question sets the order: can a small library of reusable specs keep independent implementations of an environmental model faithful to one definition?

## Priorities (updated 2026-12-25 06:55 IST)

### Needs KC
- [ ] P0 Make sure that the CoRE Stack team gets the note about the security faults (#932 to #945). It is in #fpl-esg on Slack, with the details.
- [ ] P1 Decide how the team should get the results: the fork has 535 issues and 398 open pull requests, more than anyone will read. Suggestion: one page with the 20 that change published figures the most.

### To do
- [ ] P2 Repeat the cloud mask comparison in a wetter tehsil and in 2023-24 (#915). About 6 EECU-hours a tehsil and pair of years.
- [ ] P1 (KC) Build the whole pipeline in Vox, or Lean and Vox, stage by stage. Done for a stage when: the shipped code is proved to meet its specification, its output matches the project's on real tehsils or each difference is explained, two reviewers have tried to break it, and its speed is measured against the Python.
      State: [area of each class per watershed](native/areas/README.md) is done. Next is rain to runoff, then the water balance, and drought. Waits for: how to treat water (#15), or both ways as an explicit choice in the specification.
- [ ] P1 (KC) Verify the code itself, for the seasonal water totals and the soil areas: types, refinement types (Vox) and a Lean proof, against the same later versions. The guards so far, Lean included, only compare figures on chosen inputs. Done when: a change to the code breaks the proof, or we know why this cannot be done at a fair cost.
- [ ] P1 Measure what it costs to update each kind of guard when a definition changes on purpose, as with the land-cover class added on 17 November 2026.
- [ ] P1 Sort the confirmed faults by what would have prevented them: a type, a refinement, a specification, a check at run time, or nothing of the kind. This says how much of the pipeline a verified library can protect.
- [ ] P2 Fix #17 (missing crop data written as 0). Alina agrees that 0 is wrong and lists where it matters.
- [ ] P2 Check the other new findings of the checklist test on Earth Engine, and draft issues for those that hold ([others.csv](experiments/checklist/others.csv)).
- [ ] P2 Check each spec against past fixes: it should reject the code before a fix and accept the code after. State: done for runoff, cropping intensity and surface water. The local drought rules have had no fix.
- [ ] P2 Design the fair comparison for the paper: people who have not seen these faults review the same code with and without the library.
- [ ] P2 Ask a hydrologist to read the runoff and drought definitions.
- [ ] P2 Measure #20 on real watersheds. The published layers do not hold the vegetation and moisture values it needs.

### Running
- Nothing.

### Waiting on others
- CoRE Stack team: how to treat water (#15), before any fix to #13 and #14. What was intended in #20. The other issues without a PR end with a question or say what is missing.

### Done recently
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

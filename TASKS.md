# Tasks

The research question sets the order: can a small library of reusable specs keep independent implementations of an environmental model faithful to one definition?

## Priorities (updated 2026-12-24 21:24 IST)

### Needs KC
- [ ] P2 Approve a comment on #37 that credits Alina: a comment on #15 noted first that missing land cover is treated as water.

### To do
- [ ] P1 (KC) Confirm the remaining findings and post those that hold, with fixes where the right behaviour is clear ([findings](reference/findings/README.md)). Then read the 36,500 lines that nobody has read, about 3,000 lines for each agent.
- [ ] P1 (KC) Build the whole pipeline in Vox, or Lean and Vox, stage by stage. Done for a stage when: the shipped code is proved to meet its specification, its output matches the project's on real tehsils or each difference is explained, and its speed is measured against the Python.
      Proposed first stage: area of each class per watershed, with ground area per pixel. Then rain to runoff, the water balance, and drought.
- [ ] P1 (KC) Verify the code itself, for the seasonal water totals and the soil areas: types, refinement types (Vox) and a Lean proof, against the same later versions. The guards so far, Lean included, only compare figures on chosen inputs. Done when: a change to the code breaks the proof, or we know why this cannot be done at a fair cost.
- [ ] P1 Measure what it costs to update each kind of guard when a definition changes on purpose, as with the land-cover class added on 17 November 2026.
- [ ] P2 Fix #17 (missing crop data written as 0). Alina agrees that 0 is wrong and lists where it matters. The layer itself also writes 0 for watersheds without data.
- [ ] P2 Check the other new findings of the checklist test on Earth Engine, and draft issues for those that hold ([others.csv](experiments/checklist/others.csv)).
- [ ] P1 Check each spec against past fixes: it should reject the code before a fix and accept the code after. State: done for runoff ([spec/history.py](spec/history.py)), cropping intensity ([spec/check_cropping.py](spec/check_cropping.py)) and surface water ([spec/check_water.py](spec/check_water.py)). The local drought rules have had no fix, only a test table that records the team's decisions.
- [ ] P2 Design the fair comparison for the paper: people who have not seen these faults review the same code with and without the library.
- [ ] P2 Ask a hydrologist to read the runoff and drought definitions.
- [ ] P2 Measure #20 on real watersheds. The published layers do not hold the vegetation and moisture values it needs.
- [ ] P3 Find which pipeline made each of the 792 published drought layers. A first survey was stopped because the public server was slow. Ask the CoRE Stack team instead.

### Running
- Nothing.

### Waiting on others
- CoRE Stack team: how to treat water (#15), before any fix to #13 and #14. What was intended in #20.

### Done recently
- [x] 2026-12-24 Read the local code with seven agents. Posted #42, #44, #46, #48 and #50, with fixes for the first four on our fork. #42: the groundwater total starts from 0 every year in the published layers.
- [x] 2026-12-24 Compared a Lean specification used as a test oracle with tests and a Python reference: no difference found, in a test that was too easy. No guard verified the code itself ([experiments](experiments/README.md)).
- [x] 2026-12-24 Opened a pull request for #16 on our fork (#41), after Alina confirmed that every year should count.
- [x] 2026-12-24 Posted #40: the monsoon onset in the Earth Engine drought layers is nearly the same every year.
- [x] 2026-12-24 Posted #37 and a fix for land under clouds, which had no runoff.
- [x] 2026-12-24 Checked the cropped share in two published drought layers. The first year is not always 100%, as the Earth Engine code would give, so nothing was posted. These layers probably come from the local pipeline.
- [x] 2026-12-24 Posted #35 and a fix for areas and river lengths in the reports. The missing terrain section is not a fault that anyone sees: nothing uses `gen_multi_mws_report.py`.
- [x] 2026-12-24 Measured and posted #33: VCI in the GEE drought layers is low where crops are green. The fix is open as a pull request on our fork.
- [x] 2026-12-24 Tested a checklist from the library on 15 known faults: reviewers found 28 of 30 with it and without it ([experiments](experiments/README.md)).
- [x] 2026-12-24 Opened the five fixes as pull requests on our own fork. Upstream pull requests only when KC asks for one.
- [x] 2026-12-24 Closed our five upstream pull requests (1634 to 1638), which were opened too early.
- [x] 2026-12-24 Compared writing a specification with a review on three cases: the reviews raised more of the later decisions, at less cost ([experiments](experiments/README.md)).
- [x] 2026-12-24 Reported the slope in degrees ([#26](https://github.com/fplaunchpad/core-stack-backend/issues/26)) and the extra day ([#27](https://github.com/fplaunchpad/core-stack-backend/issues/27)) in the Earth Engine runoff, and opened a pull request.
- [x] 2026-12-24 Specified curve numbers and the first five days of runoff, and checked them against the fix of 11 December 2026.
- [x] 2026-12-24 Reported that the rain index marks weeks of normal rain as drought in the Earth Engine layers ([#25](https://github.com/fplaunchpad/core-stack-backend/issues/25)), and opened a pull request.
- [x] 2026-12-24 Picked five cases with sealed answers for the test of specification against review.
- [x] 2026-12-24 Checked 40 random entries of the catalogue: 5 of 40 formulas and 10 of 40 lists of building blocks are wrong ([catalogue](reference/catalogue/README.md)).
- [x] 2026-12-24 Measured the effect of 29-day rain totals: 143 of 3,000 rain classes change. The onset search is not measured, because Earth Engine refused the request as too large.
- [x] 2026-12-24 Reported that the drought code uses the wrong dates for the 8-day evapotranspiration images ([#24](https://github.com/fplaunchpad/core-stack-backend/issues/24)).
- [x] 2026-12-24 Specified the season calendar. The local code agrees with it for 2000 to 2030.
- [x] 2026-12-24 Compared well depth specifications written with and without the library: no difference ([experiments](experiments/README.md)).
- [x] 2026-12-24 Tried Vox on the five-day rain loop ([experiments](experiments/README.md)).
- [x] 2026-12-24 Opened a pull request to CoRE Stack for #22 ([1636](https://github.com/core-stack-org/core-stack-backend/pull/1636)).
- [x] 2026-12-24 Reported that water bodies seen only in the last year are lost ([#22](https://github.com/fplaunchpad/core-stack-backend/issues/22)) and that the kharif share is always 100 per cent ([#23](https://github.com/fplaunchpad/core-stack-backend/issues/23)).
- [x] 2026-12-24 Specified surface water by season, and checked it against two past fixes.
- [x] 2026-12-24 Reported that extending a cropping intensity layer leaves old years on the old area ([#21](https://github.com/fplaunchpad/core-stack-backend/issues/21)).
- [x] 2026-12-24 Specified areas and cropping intensity, and checked them against the December 2025 fix.
- [x] 2026-12-24 Opened pull requests to CoRE Stack for #18 and #19.
- [x] 2026-12-24 Checked published maps for #19: no lost drought weeks in 1,631 dry spell seasons from four Earth Engine layers ([published.py](reference/drought/published.py)).
- [x] 2026-12-24 Replayed the December runoff fix against the spec.
- [x] 2026-12-24 Pushed fixes for #18 and #19 to our fork, and posted a warning on #14.
- [x] 2026-12-24 Specified the weekly drought classes, and reported #19 and #20.

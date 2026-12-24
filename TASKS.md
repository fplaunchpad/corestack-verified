# Tasks

The research question sets the order: can a small library of reusable specs keep independent implementations of an environmental model faithful to one definition?

## Priorities (updated 2026-12-24 19:16 IST)

### Needs KC
- [ ] P1 Approve the text of the pull request for the water index in VCI (#33), to our fork.
- [ ] P2 Decide when to ask Alina for a view on #13 to #20. #13 has the largest measured effect.

### To do
- [ ] P1 (KC) Test whether a formal model keeps fixes in place as the code changes, better than regression tests do. Done when: frozen specifications and frozen tests have both been run on later changes, with the faults that each stops and the correct changes that each rejects.
- [ ] P2 Check the other new findings of the checklist test on Earth Engine, and draft issues for those that hold ([others.csv](experiments/checklist/others.csv)).
- [ ] P1 Check each spec against past fixes: it should reject the code before a fix and accept the code after. State: done for runoff ([spec/history.py](spec/history.py)), cropping intensity ([spec/check_cropping.py](spec/check_cropping.py)) and surface water ([spec/check_water.py](spec/check_water.py)). The local drought rules have had no fix, only a test table that records the team's decisions.
- [ ] P2 Design the fair comparison for the paper: people who have not seen these faults review the same code with and without the library.
- [ ] P2 Ask a hydrologist to read the runoff and drought definitions.
- [ ] P2 Measure #20 on real watersheds. The published layers do not hold the vegetation and moisture values it needs.
- [ ] P3 Find which pipeline made each of the 792 published drought layers. A first survey was stopped because the public server was slow. Ask the CoRE Stack team instead.
- [ ] P2 Draft issues for two confirmed faults in the reports: forest and lake areas are 13 per cent too large at 20 degrees north, and the terrain section for a group of watersheds is always missing.

### Running
- Choosing the cases for the test of whether a model keeps fixes in place.

### Waiting on others
- CoRE Stack team: how to treat water (#15), before any fix to #13 and #14. What was intended in #16, #17 and #20.

### Done recently
- [x] 2026-12-24 Measured and posted #33: VCI in the GEE drought layers is low where crops are green. Fix pushed as `fix-vci-water-index`.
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

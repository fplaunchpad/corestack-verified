# Tasks

The research question sets the order: can a small library of reusable specs keep independent implementations of an environmental model faithful to one definition?

## Priorities (updated 2026-12-24 18:25 IST)

### Needs KC
- [ ] P2 Decide when to ask Alina for a view on #13 to #20. #13 has the largest measured effect.

### To do
- [ ] P1 Test whether writing a specification brings out more of the decisions the team later made than a careful review does. Several calculations, more than one agent on each side, and descriptions written by someone who has not seen the fixes.
- [ ] P1 Check each spec against past fixes: it should reject the code before a fix and accept the code after. State: done for runoff ([spec/history.py](spec/history.py)), cropping intensity ([spec/check_cropping.py](spec/check_cropping.py)) and surface water ([spec/check_water.py](spec/check_water.py)). The local drought rules have had no fix, only a test table that records the team's decisions.
- [ ] P2 Design the fair comparison for the paper: people who have not seen these faults review the same code with and without the library.
- [ ] P2 Ask a hydrologist to read the runoff and drought definitions.
- [ ] P2 Measure #20 on real watersheds. The published layers do not hold the vegetation and moisture values it needs.
- [ ] P2 Specify the first five days of runoff. It has a past fix to check against.
- [ ] P2 Settle the smaller date differences in the Earth Engine drought code: 29 days read as 28, and the onset search.
- [ ] P3 Find which pipeline made each of the 792 published drought layers. A first survey was stopped because the public server was slow. Ask the CoRE Stack team instead.
- [ ] P3 Specify curve numbers and retentions. Runoff takes retentions as inputs, so the spec cannot see fixes to soil, slope or land cover.
- [ ] P3 Check a random sample of the catalogue by hand.

### Running
- Nothing.

### Waiting on others
- CoRE Stack team: review of the rounding fix ([1634](https://github.com/core-stack-org/core-stack-backend/pull/1634)), the dry spell fix ([1635](https://github.com/core-stack-org/core-stack-backend/pull/1635)) and the last year of water bodies ([1636](https://github.com/core-stack-org/core-stack-backend/pull/1636)).
- CoRE Stack team: how to treat water (#15), before any fix to #13 and #14. What was intended in #16, #17 and #20.

### Done recently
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

# Tasks

The research question sets the order: can a small library of reusable specs keep independent implementations of an environmental model faithful to one definition?

## Priorities (updated 2026-12-24 22:03 IST)

### Needs KC
- [ ] P2 Approve a comment on #37 that credits Alina: a comment on #15 noted first that missing land cover is treated as water.

### To do
- [ ] P1 (KC) Read all the backend code, and post every confirmed fault on our fork, with a fix where the right behaviour is clear. Done when: each file in [files.csv](reference/findings/files.csv) is read in full or skipped with a reason, each finding in [findings.csv](reference/findings/findings.csv) is filed, refuted, a duplicate or a question, and a second reader has checked a random 5%.
- [ ] P1 (KC) Build the whole pipeline in Vox, or Lean and Vox, stage by stage. Done for a stage when: the shipped code is proved to meet its specification, its output matches the project's on real tehsils or each difference is explained, two reviewers have tried to break it, and its speed is measured against the Python.
      First stage: [area of each class per watershed](native/areas/README.md). State: proved, and equal to the project's figures on Chintamani. The reviews and the speed remain. Then rain to runoff, the water balance, and drought.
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
- Reading the code in full, fixing what is found, and two reviews of the class areas stage.

### Waiting on others
- CoRE Stack team: how to treat water (#15), before any fix to #13 and #14. What was intended in #20.

### Done recently
- [x] 2026-12-24 Proved the class areas code in Vox, with the same definitions in Lean. All 13,338 areas of Chintamani agree with the project's function to within 0.16 square metres.
- [x] 2026-12-24 Read the local code with seven agents. Posted #42, #44, #46, #48 and #50, with fixes for the first four on our fork. #42: the groundwater total starts from 0 every year in the published layers.
- [x] 2026-12-24 Compared a Lean specification used as a test oracle with tests and a Python reference: no difference found, in a test that was too easy. No guard verified the code itself ([experiments](experiments/README.md)).
- [x] 2026-12-24 Opened a pull request for #16 on our fork (#41), after Alina confirmed that every year should count.
- [x] 2026-12-24 Posted #40: the monsoon onset in the Earth Engine drought layers is nearly the same every year.
- [x] 2026-12-24 Posted #37 and a fix for land under clouds, which had no runoff.
- [x] 2026-12-24 Checked the cropped share in two published drought layers. The first year is not always 100%, as the Earth Engine code would give, so nothing was posted. These layers probably come from the local pipeline.
- [x] 2026-12-24 Posted #35 and a fix for areas and river lengths in the reports. The missing terrain section is not a fault that anyone sees: nothing uses `gen_multi_mws_report.py`.
- [x] 2026-12-24 Measured and posted #33: VCI in the GEE drought layers is low where crops are green. The fix is open as a pull request on our fork.
- [x] 2026-12-24 Tested a checklist from the library on 15 known faults: reviewers found 28 of 30 with it and without it ([experiments](experiments/README.md)).

# Which defects do specifications and tools catch?

24 December 2026. A blinded pilot on past CoRE Stack changes, with 6 faults and 2 controls.

One agent chose the cases by a fixed rule, walking back from revision d5cdc25d, and sealed the fixes. A second agent saw only the earlier code and a README of stated requirements. It wrote specifications, Hypothesis tests, Lean theorems and Vox contracts, which were frozen with checksums. We then ran the frozen tests on the original and fixed code. Caught means that a test failed on the original and passed on the fix.

| Case | Truth | Outcome |
|---|---|---|
| 1. Hydrological year of a run | fault | caught |
| 2. Unknown aquifer yield counted as zero | fault | caught, other tests also reject the fix |
| 3. Land cover classes for runoff | control | false alarm from a guessed specification |
| 4. SCS-CN denominator | fault | caught, a second error in the formula was missed |
| 5. Missing soil group gives total runoff | fault | caught by a weaker suspicion, the main one was a documented choice |
| 6. Hazard class areas | control | cleared |
| 7. Years dropped from a sheet | doubtful fault | caught with low confidence |
| 8. Corrected crop pixel becomes no data | fault | caught, all 19 tests pass on the fix |

The writer noticed every suspicion by reading. The tools confirmed them and found nothing new. Plain examples caught cases 1, 2, 4 and 8. Vox could not decide case 2 for general yields, which needs a product of two variables.

## Limits

* Four of the six faults come from one commit. The cases are not independent.
* The selector knew the faults when writing the READMEs, and some sentences point close to them. The writer saw recent commit titles of this repository. The orchestrator had seen upstream commit titles.
* The specifications were written after reading the code. The Vox contracts were written after the faults were known.
* Lean and Vox were not run on the fixed code. Whether proofs would stop these faults returning is untested.
* Some kernels ran with NumPy or small stand-ins for CuPy, GeoPandas and rasterio.

The packets, sealed answers and frozen checks contain or port CoRE Stack code under AGPL-3.0 and are not in this repository.

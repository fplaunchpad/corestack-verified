# Findings from reading the CoRE Stack code

The code is read at revision 39b93419. "issue" and "PR" are numbers on [our fork](https://github.com/fplaunchpad/core-stack-backend/issues). Reading and running show faults. They do not show that the rest of the code is right.

## Files

[files.csv](files.csv) lists the 775 code files that are not empty, with 303,380 lines, and says whether each was read in full or skipped, and why. Notebooks count with their code cells only. A first count had 765 files and 309,264 lines. All of these files are in the list (726 read, 39 skipped). The list also has 10 shell, SQL and R files with 4,087 lines, all read. Its 14 notebooks count 8,977 lines of code, where the first count had 18,948 lines with their stored output and layout: 309,264 + 4,087 - 18,948 + 8,977 = 303,380. Map styles, configuration, documents and data are not in the list.

- 736 files, 273,845 lines, were read in full. One reader went through every line of the file and listed it.
- 39 files, 29,535 lines, were skipped: 21 identical copies, 16 from copied libraries, and 2 that are generated.

The reading was done by model agents on 24 and 25 December 2026, in batches of about 3,000 lines. An earlier version of the list had 53 files (20,325 lines) as read although no reader had recorded them. The second reading below had covered two of them, and the other 51 were read again on 25 December.

## Findings

[findings.csv](findings.csv) has one row for each of the 761 findings, and each has come to an end:

- issue, 664 findings in 521 issues. 401 issues have a PR with a fix. 119 are questions to the team, as the right behaviour is not clear from the code, or because the code seems unused and could go. #14 waits for the answer to #15. Small findings that one person would fix together share an issue.
- refuted, 76: it does not happen, or the code does what its documentation says. The row gives the reason.
- duplicate, 21: the same cause as the issue that is named.

"re-run twice" means that someone other than the finder ran the project's own functions and saw the fault again. "run" means that the finder only read the code, and someone else ran it. "holds in part" means that one part of the finding was not seen in the run. "searched, no caller" means that the whole repository was also searched for a use of the code. Every filed finding was run or measured by someone other than its finder. "code read" means that nothing was run; this is left only for findings that are refuted or duplicates. Nearly all runs use small made-up inputs, and stand-ins for Earth Engine, GeoServer and the database, as the issues say. Security faults are not listed here.

## Found later

These are not among the 761. They were found on 27 December 2026 while the change of land cover and the terrain were being defined, and each was confirmed by a run, except where it says otherwise.

- [#948](https://github.com/fplaunchpad/core-stack-backend/issues/948) Tree loss and shrub change figures do not match their maps
- [#949](https://github.com/fplaunchpad/core-stack-backend/issues/949) The same land counts as lost farmland and as lost trees
- [#950](https://github.com/fplaunchpad/core-stack-backend/issues/950) Overall tree change loses a third of the tree loss
- [#951](https://github.com/fplaunchpad/core-stack-backend/issues/951) Reports give fixed years for the change of land cover
- [#952](https://github.com/fplaunchpad/core-stack-backend/issues/952) Missing land cover counts as no change
- [#957](https://github.com/fplaunchpad/core-stack-backend/issues/957) Terrain comparison uses the root of the divergence
- [#958](https://github.com/fplaunchpad/core-stack-backend/issues/958) Built-up land is always 0 in the terrain charts
- [#959](https://github.com/fplaunchpad/core-stack-backend/issues/959) Land cover maps on different grids stop change detection
- [#961](https://github.com/fplaunchpad/core-stack-backend/issues/961) Shrubland that became trees is reported as degradation
- [#962](https://github.com/fplaunchpad/core-stack-backend/issues/962) Terrain clusters are numbered from 1 in the data dictionary
- [#963](https://github.com/fplaunchpad/core-stack-backend/issues/963) Land cover on terrain uses SRTM, terrain clusters use FABDEM. Read in the source, not run on Earth Engine
- [#964](https://github.com/fplaunchpad/core-stack-backend/issues/964) Three different years become the class with the smallest number
- [#965](https://github.com/fplaunchpad/core-stack-backend/issues/965) Report calls a watershed without terrain data plains and slopes
- [#968](https://github.com/fplaunchpad/core-stack-backend/issues/968) Land cover on terrain drops pixels without data in the first year
- [#970](https://github.com/fplaunchpad/core-stack-backend/issues/970) Water bodies are divided equally among watersheds
- [#971](https://github.com/fplaunchpad/core-stack-backend/issues/971) Missing years are 0 ha in the surface water sheet
- [#972](https://github.com/fplaunchpad/core-stack-backend/issues/972) Total water area is 0 if `area_ored` is missing
- [#973](https://github.com/fplaunchpad/core-stack-backend/issues/973) Seasonal water areas are documented as percentages
- [#976](https://github.com/fplaunchpad/core-stack-backend/issues/976) Works in a town are counted once for each ward
- [#977](https://github.com/fplaunchpad/core-stack-backend/issues/977) Census points without an area go to the smallest water body
- [#978](https://github.com/fplaunchpad/core-stack-backend/issues/978) Unit of the storage capacity in the water body census
- [#980](https://github.com/fplaunchpad/core-stack-backend/issues/980) Missing years change the averages and trends in the filters
- [#981](https://github.com/fplaunchpad/core-stack-backend/issues/981) NDVI trends treat dates two weeks apart as independent
- [#982](https://github.com/fplaunchpad/core-stack-backend/issues/982) NDVI layers of Chintamani have six other watersheds
- [#983](https://github.com/fplaunchpad/core-stack-backend/issues/983) Deforestation allocation rarely converges if a pixel is full
- [#984](https://github.com/fplaunchpad/core-stack-backend/issues/984) Deforestation threshold is off at the end of a bin
- [#985](https://github.com/fplaunchpad/core-stack-backend/issues/985) Distances to the forest edge are not ground distances
- [#988](https://github.com/fplaunchpad/core-stack-backend/issues/988) Plantation weights need not add up to 100%

## How much did the reading miss?

Three readers read a random 5% of the files again (37 files, 7,151 lines) without seeing the first reports. [reread.csv](reread.csv) has their findings, compared with the first reading. Two security findings and two smaller ones that touch on access are left out.

- 26 of the 61 were known, and 2 were known in another place.
- 15 had been seen and dropped by the first reading. Three were dropped for a wrong reason.
- 18 were missed. Six of these are confirmed faults that somebody can see, and one more is confirmed in part. Four of the seven are in `computing/views.py`, which was one of the files without a record. The other three are #771, #773 and #782.
- The first reading had seven findings in these files that the second one did not have.

So the first reading missed about 3 real faults in 5% of the files, next to the 26 that it had. By that rate, there are some tens more in the rest. The sample is too small for a better figure.

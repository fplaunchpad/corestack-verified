# Would an area check have caught this workbook error?

24 December 2026. One retrospective case, selected after reading the fix. We ran the upstream workbook function in isolation. We have no evidence that a particular production workbook reached a user with this error.

## What to run

Use Python 3.12 and Lean 4.32.2 (via elan and the parent toolchain file). In this directory, with a full Git checkout of [the backend](https://github.com/core-stack-org/core-stack-backend) containing the three commits below, run

```sh
python -m pip install pandas==3.1.2 openpyxl==3.1.5
../../native/fetch.sh
python replay.py /path/to/core-stack-backend ../../native/chintamani.json run
lean --run Area.lean run/*.tsv
```

Skip the fetch if you already have the pinned file. If the server has changed, substitute [the input ZIP](https://drive.google.com/file/d/1xLy0xVHvKgpAymla4wV3B3gLT7OqybYe/view) (project Drive access) for the JSON argument. Use a fresh output directory. Compare the counts with [results.txt](results.txt). Each TSV row gives the watershed ID, starting year, area cropped once, twice and three times and the union over all years, in hundredths of a hectare. Typecheck the theorem without external data with `lean Area.lean`.

The script checks the input digests before extracting and running `create_excel_crop_inten` and two blocks of the indicator code. It supplies pandas, a logger and the workbook tab name. It writes real XLSX files in memory, reads them back and checks the watershed IDs and the annual intensities. Our run used the same pinned files obtained through GitHub and checked against the local Git object IDs. To run offline, pass a directory containing `<full commit>.py` for each of the three writers along with `bhavnagar.json` and the December `mws_indicators.py` in place of the Git checkout.

* [Parent](https://github.com/core-stack-org/core-stack-backend/commit/d156599c514b7a0bb5664892b27808e18dcf0847), 18 August 2026.
* [Fix with regression test](https://github.com/core-stack-org/core-stack-backend/commit/44ee50a961cd4f82e320982c315db1375b4d8c7b), 19 August 2026.
* [December comparison](https://github.com/core-stack-org/core-stack-backend/commit/d5cdc25d74709680d4616a6344f4fd75a90a5520), 17 December 2026. The writer matched main when checked on 24 December.
* [Bhavnagar](https://github.com/core-stack-org/core-stack-backend/blob/d156599c514b7a0bb5664892b27808e18dcf0847/docs/challenges/core_stack_innovation_2025/data/cropping_Gujarat_Bhavnagar_Bhavnagar.geojson) covers 2017–23. It contains both sum in square metres and the period union in hectares. The second run removes only sum. This is a constructed input.
* Chintamani covers 2017–25. The December export supplies the union in hectares without sum. It postdates the fix.

## Results

The old writer read sum, used zero when absent and divided by 10,000. The fix prefers the period union and retains the old fallback. The annual intensity is copied separately.

| Input | Watersheds flagged before | After | December |
| --- | ---: | ---: | ---: |
| Bhavnagar | 0/116 | 0/116 | 0/116 |
| Bhavnagar with sum removed | 116/116 | 0/116 | 0/116 |
| Chintamani | 114/114 | 0/114 | 0/114 |

The fix changed only the union column in these runs. All 1,026 annual intensity cells in Chintamani and 812 in each Bhavnagar run were unchanged. One defect can affect many rows. The number of affected decisions is unknown.

## Does this change any answers?

We passed the three workbook outputs through the same December calculations used to prepare Know Your Landscape filters. We ran the pinned [average crop shares](https://github.com/core-stack-org/core-stack-backend/blob/d5cdc25d74709680d4616a6344f4fd75a90a5520/stats_generator/mws_indicators.py#L380-L442) and [crop percentage](https://github.com/core-stack-org/core-stack-backend/blob/d5cdc25d74709680d4616a6344f4fd75a90a5520/stats_generator/mws_indicators.py#L1446-L1452) in isolation on each watershed row. In Chintamani all four quantities changed for all 114 watersheds. In 2_28284, the share ever cropped changed from zero to 65.30% (1,372.59 ha out of 2,102.03 ha). The unchanged intensity values alone would have missed this.

This is a controlled replay combining historical writers with a fixed downstream consumer. We did not run the web application. We have no evidence that this combination was deployed, that a user saw these numbers or that a decision changed.

## What Lean checks

For a given watershed, the disjoint areas cropped once, twice and three times in a year must sum to at most the area cropped at least once in the period. With four values rounded to the nearest 0.01 ha, the sum may exceed the displayed union by up to 0.02 ha. Lean proves that if the exact inequality holds and the rounding assumptions hold, this check cannot flag the row. Violations indicate a broken assumption or inconsistent output. Passing this one-sided check cannot establish the correct area. For instance an overlarge union may pass.

Python and Lean flagged the same rows. The extraction, units, identity of rows, real-world classification and assumptions about rounding and coverage remain outside the theorem. A plain assertion suffices to detect this example. Whether a verification process would have identified and enforced the right property before the fix is a separate question.

## A case this check cannot catch

We gave the December writer a synthetic record with only an ID and watershed area, then the same record with explicit zeroes for all the crop fields. The two worksheet rows were identical. The area inequality passes on both. If absence matters, preserve it when reading the input. Once the writer has filled the cells, a checker with only those cells has lost the distinction. This exercise tests the representation. Whether a particular missing field should block a report depends on the agreed input contract.

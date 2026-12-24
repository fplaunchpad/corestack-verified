# What CoRE Stack calculates

24 December 2026. A survey of the scientific calculations in CoRE Stack at revision d5cdc25d, made to decide which building blocks a specification library needs. [catalogue.json](catalogue.json) has 351 entries, each with its source lines, formula, inputs, units, time rule, treatment of missing values, patterns and differences between versions.

Four agents read about 300 files under one written brief. A script checked that every line range exists. We compared a dozen entries with the source by eye. Some entries describe the same shared code: merging entries that cite mostly the same lines leaves about 335.

| Building block | Covers | Entries |
|---|---|---|
| Missing values | what counts as missing, and what each operation does with it | 178 |
| Time | hydrological years, windows with exact ends, fortnights, runs of days | 112 |
| Rules and classes | thresholds, lookup tables, first match wins, votes and ties | 181 |
| Areas and zones | pixel areas, class areas, zonal totals and means, overlaps | 127 |
| Units, ratios and rounding | conversions, zero denominators, rounding, running totals | 152 |
| Series | trend, smoothing, gap filling | 22 |

Entries can need several blocks. 77 entries have more than one kind of implementation, usually Earth Engine and local.

## Limits

* The entries are descriptions by a model, not verified specifications. Read the source before relying on one.
* `note` holds questions about possible defects. Almost none has been checked.
* Methodology documents in the source were mostly not read.
* The report-side text and record extraction code was skimmed.

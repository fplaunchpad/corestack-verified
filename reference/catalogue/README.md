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

## How accurate is it?

Another agent checked 40 random entries ([sample.csv](sample.csv), drawn by [draw_sample.py](draw_sample.py)) against the source, with nine claims for each. 21 of the 356 claims that could be decided are wrong.

| Claim | Wrong | 95% interval |
|---|---|---|
| Formula | 5 of 40 | 5 to 26% |
| Building blocks | 10 of 40 | 14 to 40% |
| Each of the other seven | 0 to 2 of 40 | up to 17% |
| Any claim | 17 of 40 | 29 to 58% |

All ten errors in the building blocks are blocks left out, and eight of them are missing values. So the counts in the table above are lower bounds. The checker was one model reading code, and it ran nothing.

## Limits

* The entries are descriptions by a model, not verified specifications. Read the source before relying on one.
* `note` holds questions about possible defects. Almost none has been checked.
* Methodology documents in the source were mostly not read.
* The report-side text and record extraction code was skimmed.

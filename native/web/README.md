# Chintamani in the browser

A page that works out the figures of 114 watersheds from the published land cover and daily rain, with the proved code of each stage. Nothing is computed on a server.

```
make -C native page
python3 -m http.server -d native/build/web --bind 127.0.0.1 8770    # then open http://127.0.0.1:8770
make -C native chain-test
```

The built page holds the published maps and layers. It is not in Git, and it should not be published before their terms are checked.

| File | What it does |
|---|---|
| `bridge.js` | Writes arrays for the WebAssembly code and reads its results. |
| `stages.js` | The proved functions, with the shape of their arguments and results. |
| `chain.js` | Joins the stages for a watershed. |
| `worker.js`, `app.js`, `index.html` | Runs the chain away from the page, and draws. |
| `pack.mjs` | Puts the site together. |

## Not proved

The native program of [join/](../join/README.md) has the joins proved, and gives the same figures. The page does not use it yet.

`chain.js` is where the stages meet: which code of a map is which cover, which soil code is which group, which days belong to a season, the unit of each index. Many of the faults that we found in CoRE Stack are of this kind. `check_chain.py` works out the same figures from the same inputs without this code, in Python, and compares the areas, intensities, runoff, balances and drought classes. It shares some things with `chain.js`: the cover of each class in each season (`cover.bin`), the soil codes, the months of the seasons, the onset weeks and the retention table. A mistake in those would show in neither. The inputs have no gaps, so the handling of missing values is not tested here. The drawing in `app.js` was only looked at.

Choices made there:

- Runoff has three runs a year, as crops hold other water in each season: July to October, November to February, March to June. Each run gets the five days before it.
- Soils with high ground water (codes 11 to 14) count as drained. Land without a soil group counts as D.
- Sown land for drought is the kharif area over its mean of 2017 to 2024.
- All rain on water runs off, or none does. The page can switch (issue 15).

## Against the published layers

The published rain is on a shifted grid (issue 946), so a single watershed differs by up to 147 mm in a year.

Means over the 114 watersheds, for the nine years from July 2017:

| | This pipeline | Published |
|---|---|---|
| Rain | 8,024 mm | 7,909 mm |
| Runoff, all rain on water runs off | 864 mm | 840 mm |
| Runoff, none does | 782 mm | |
| Storage at the end | 218 mm | 127 mm if its changes are added up, 39 mm in its own total |

The published total does not add up its own changes: in all 114 watersheds it restarts after every 26 fortnights, at the end of June (issue 42).

Drought classes equal the published ones in 21,594 of 21,619 weeks. The other 25:

- 13 weeks, in four seasons of single watersheds, come from the sown share. The project counts whole cells of 500 m, and we use the boundary of the watershed itself. The two shares differ by 0.4 points in the median and 5 at most, and here they fall on two sides of the limit of 75% or 85%.
- 12 weeks, in three such seasons, also differ when the project's own way of counting is used. We have not found out why.

# Chintamani in the browser

A page that works out the figures of 114 watersheds from the published land cover and daily rain, with the proved code of each stage. Nothing is computed on a server.

```
make -C native page
python3 -m http.server -d native/build/web --bind 127.0.0.1 8770    # then open http://127.0.0.1:8770
make -C native chain-test
make -C native web-breaks
```

The built page holds the published maps and layers. It is not in Git, and it should not be published before their terms are checked.

| File | What it does |
|---|---|
| `bridge.js` | Writes arrays for the WebAssembly code and reads its results. |
| `stages.js` | The proved functions, with names for their arguments and figures. |
| `chain.js` | Takes the numbers of a watershed out of the files. |
| `worker.js`, `app.js`, `index.html` | Runs the code away from the page, and draws. |
| `pack.mjs` | Puts the site together. |
| `single.js`, `run.mjs` | For the tests: the stages by themselves, and the code of the page on made-up input. |

## What is proved

The page calls two files of proved code: `areas.wasm` for the class areas, and `join.wasm` for all that comes after them. The second has the joins of [join/](../join/README.md) behind three functions, `water`, `crops` and `drought`, in [`join_entry.ml`](../join/join_entry.ml). These take plain arrays of whole numbers. When an answer is not marked as refused:

- The input was good, and the figures are those that the join defines for the arrays given as rain, as evapotranspiration, as soil and so on. A mix-up inside the proved code is rejected.
- Each figure is in its place in the array that comes back. Rain is in column 2 of the balance and runoff in column 3, in every row, and there are no rows too many or too few. The same goes for the seven columns of the crops and for the onset, dry spell, weeks and windows of the drought.
- The land without data is given for each year, and all land of each year is the sum of its 14 areas.

`join_breaks.py` has 28 mistakes in this code, such as swapped arguments, columns or arrays. Vox rejects each.

## What is not proved

- **The names in `stages.js`.** That the third array is the gradient, and that column 3 is called runoff. Types cannot help here, because all arguments are arrays of whole numbers.
- **The rows that `chain.js` takes.** Which places of a file belong to a watershed, one gradient for the slope bin of each part of land, and nine years of areas put one after the other. An array of the wrong length is refused by the proved code. A wrong watershed is not.
- **The class areas on their way to the crops.** `areas_entry.ml` has no contract for the order of its 14 numbers.
- The largest gap over the years, which the page mentions, the years and fortnights that the page adds up for its tiles and maps, and the drawing in `app.js`, which was only looked at.
- `bridge.js`, the translation to WebAssembly ([wasm/](../wasm/README.md)), and what `join/` lists as not proved.

Tests for these:

- `check_chain.py` works out the figures of Chintamani again from the same inputs, in Python. It shares the cover of each class (`cover.bin`), the soil codes, the months of the seasons, the onset weeks and the retention table with the definitions, so a mistake in those would show in neither.
- `test_missing.py` compares with the second program of `join/` on 60 made-up inputs with days without rain data, fortnights without evapotranspiration, land without data and years without land.
- `join_breaks.py` also has 13 mistakes in `stages.js` and `chain.js`, such as swapped names or the wrong watershed. The comparison finds each.
- `test-depth.mjs` runs the longest series that the joins take and the largest watershed.

## Choices made

These are part of the definitions in `join/`:

- Crops hold other water in each season: July to October, November to February, March to June. The five days before a day can lie in the season before.
- Soils with high ground water (codes 11 to 14) count as drained. Land without a soil group counts as D.
- Sown land for drought is the kharif area over its mean of 2017 to 2024. A pixel without data in one of these years makes the mean missing, because the page has areas of classes and no pixels ([join](../join/README.md)). Chintamani has no such pixel.
- All rain on water runs off, or none does. The page can switch (issue 15).

## Speed

In Node on a Mac mini (M4 Pro), one process, middle of three runs, for 114 watersheds and nine years:

| | Joined in JavaScript | Joined in proved code |
|---|---|---|
| Class areas and crops | 1.7 s | 1.7 s |
| Runoff and balance, for both choices of water | 3.0 s | 5.6 s |
| Drought | under 0.1 s | under 0.1 s |
| Proved code to load | 79 KB | 92 KB |

`worker.js` alone, with unpacking, one choice of water and no second worker, takes 5.6 s, against 3.6 s with the JavaScript joins. Changing the choice takes 2 to 3.5 s, and the page divides both over up to four workers.

The difference is that the JavaScript added up parts of land that hold the same water, which leaves about 243 of 841 parts in a watershed. The proved code takes each part by itself. Adding them up would need a proof that the runoff stays the same.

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

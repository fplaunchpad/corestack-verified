# The onset, the rain and the causes of a drought: what is covered

For revision `d5cdc25d` of CoRE Stack. Paths are below `computing/drought/` unless said. All numbers were checked against the ids of the catalogue.

## Two rules

[rule_1.md](rule_1.md) is about the rain: regions, onset, deviation. [rule_2.md](rule_2.md) goes from pixels to a watershed, and from its weeks to the causes. They share only the test for a point in an outline. Each is meant for one agent.

| No. | Entry | Lines | In the rule | New beside what is proved |
|---|---|---|---|---|
| 50 | monsoon-onset-zone-percentile | `generate_layers.py:310-424` | 1, section 6 | all |
| 51 | monsoon-onset-pairs | `local/onset.py:158-300`, settings `40-74` | 1, section 3 | six regions, no test of the rain, cells outside India, missing rain, first year |
| 52 | onset-region-assignment | `local/onset.py:77-89`, `115-127` | 1, section 2 | all |
| 53 | rainfall-deviation-percent | `local/rainfall.py:84-95`, `134-136`; `generate_layers.py:441-500` | 1, section 4 | from daily rain, exact, over several cells |
| 54 | rainfall-deviation-class | `local/mws.py:460-469`; `generate_layers.py:1069-1075` | 1, section 5 | the limit of -19 |
| 68 | drought-week-counts | `local/mws.py:438-448`, `local/classify.py:92-109`, `local/rules.py:122-125`; `generate_layers.py:1333-1409` | 2, section 7 | how often, how strong |
| 70 | seasonal-indicator-mode | `drought_causality.py:29-150` | 2, section 8 | all |
| 71 | drought-causality | `local/mws.py:517-588` | 2, section 9 | all but the classes |
| 72 | mws-pixel-membership | `local/mws.py:227-265` | 2, section 2 | touched pixels, overlaps, area |
| 73 | mws-group-aggregates | `local/mws.py:175-221` | 2, section 3 | as figures for any values |
| 75 | india-mask-buffer | `local/download.py:490-507` | 2, section 5 | all |
| 76 | modis-tile-mosaic | `local/download.py:649-668` | 2, section 6 | all |
| 77 | int16-quantisation | `local/store.py:87-92`, `local/cropland.py:190-194` | 2, section 4 | all |

No entry is only a matter of images. For 50 the cover table says that it exists only on Earth Engine. That is right for the code, but only the daily rain of a zone comes from an image. The rest is a calculation, and it is here.

**If a rule has to be smaller.** From rule 1 leave out section 6: it is the older method, and nothing else uses it. Rule 2 falls into two halves, sections 2 to 6 on maps and 7 to 9 on weeks. They can be proved by two agents.

## Taken as given

| Step | Why |
|---|---|
| Daily rain of cells, stations and zones | products. How Earth Engine weighs the cells at the side of a zone is not known to us |
| The code of a state | a text in a file that we do not have. In the code it is a list of names |
| From degrees to the plane of MODIS | `flat`, in `native/source/season`, proved there |
| The rain cell under a pixel | the same |
| Dry spells, SPI, VCI, MAI, area sown | `native/indices`, `native/drought`, entries 55 to 63 |
| Reading files, names of columns | no calculation |

## Left out

- **The older script for the causes**, `drought_causality.py:159-281`: 21 numbered paths and six scores. It reads VCI the wrong way round and compares km² with percent ([#59](https://github.com/fplaunchpad/core-stack-backend/issues/59)), never sees scanty rain ([#61](https://github.com/fplaunchpad/core-stack-backend/issues/61)), calls moderate windows mild ([#175](https://github.com/fplaunchpad/core-stack-backend/issues/175)) and lists causes for every year ([#164](https://github.com/fplaunchpad/core-stack-backend/issues/164)). The local rule replaces it. By the bar of the cover table one of two rules is enough.
- The Earth Engine form of the deviation, 29 days from the onset on. Section 4 has its mean of ratios and not its 29 days.
- Download, waiting for tiles, and the check that a tile lies on the grid.
- `classified/` and `published/`: the same labels for pixels, and their copy on another grid.

## The project's own code, run here

`PY` is `.tools/venv/bin/python` (numpy, scipy), `P` a Python with numpy, rasterio, shapely and pandas. Nothing was asked of a server.

| File | What it does |
|---|---|
| `runs/rule_1.py`, `runs/rule_2.py` | the rules in Python, without the checks of ranges. **The author of the second program should not open them** |
| `python3 runs/examples.py` | the examples of both rules, each checked |
| `runs/project.py` | loads the project's code, with empty modules for what is not installed, and a small stand-in for Earth Engine |
| `PY runs/compare_1.py` and `P runs/compare_1.py` | rule 1. The second runs only the regions |
| `P runs/compare_2.py` | rule 2 |
| `P runs/faults.py`, `PY runs/faults_real.py` | the runs behind [faults.md](faults.md) |

All input is made up, but for `faults_real.py`, which has the images and rain of Chintamani.

| | Compared | Different |
|---|---|---|
| Region and mark for India of a cell, with our own search for the nearest | 24,902 cells | 0 |
| Nearest region, with the search of scipy | 109,584 cells, 17,750 with two regions equally near | 0 without a tie, **5,620** with one: the code does not settle it |
| Onset of a cell: day, earliest day, mark, in all seven regions | 17,011 cells and seasons | 0 |
| Deviation | 20,000 | 0, to 4 · 10⁻¹⁴; 2,861 missing in both |
| Class of it, local and Earth Engine | 17,137 each | 0. Values within a millionth of a limit were left out, and the limits tried on their own |
| Onset of a zone, both kinds of percentile | 184 | 0 |
| Pixels by their centre | 1,377 outlines | 0 |
| Pixels only touched | 715 outlines | 0 |
| Mean, ratio, median | 31,266 | 0 |
| Storage | 164,008 numbers | **575**, all within a billionth of a half, where the code rounds the product with `scale` first |
| Mask | 80,590 pixels | **517** more in the rule, between 9.66 and 10 km away |
| Tiles | 82,187 pixels | 0 |
| Counts and how often | 6,000 watersheds | 0 |
| How strong | 20,420 | **123**, all over 16 weeks: a half goes up here |
| Causes | 8,802 lists | 0 |
| Most frequent class | 900 | 0, with `limits` = `script` and `empty` = `worst` |

**Not compared,** as the code does not have them: `strict`, `largest`, `seven`, `on`, `own` 0, `each`, `limits` = `manual` in section 8, `least` other than 6. `ratios` and the counts of the Earth Engine code were read and not run. An earliest day after 31 August did not occur in this run. `native/onset/core_stack.py` has it. **Not run:** Earth Engine itself, and any file of the project.

## Data that is missing, not downloaded

The tehsils of India with their states, the outline of the mainland, and the tiles of MODIS. With the first one could see which names of states have no region, and whether tehsils overlap.

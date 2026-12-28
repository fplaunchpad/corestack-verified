# The onset, the rain and the causes of a drought: what looks wrong in CoRE Stack

Revision `d5cdc25d`. "New" means found neither in `reference/findings/findings.csv` nor in the issues of our fork on 28 December 2026, searched by words. Paths are below `computing/drought/`. The runs are in [runs/faults.py](runs/faults.py) and [runs/faults_real.py](runs/faults_real.py). Nothing has been reported.

## New

**1. The 500 m drought layer rounds VCI and MAI to whole percent before it compares them with their limits.** `local/vegetation.py:196` and `local/moisture.py:102` store them as whole numbers, and `local/classify.py:139-140` classifies what is stored. The limits are 40 and 60 for VCI, and 50 and 75 for MAI. Run through the project's functions:

```
VCI    stored   MAI    stored   area sown   class   with the values not rounded
39.6   40       45     45       80          2       3
59.7   60       60     60       100         1       2
50     50       75.3   75       100         2       1
```

In Chintamani, with the images and rain of 4,843 cropland pixels and nine seasons, the level of VCI changes in 12,071 and that of MAI in 9,807 of 958,914 values. 201 windows get another class, 194 of them a milder one, beside 17,776 windows with a drought class. 710 weekly classes change, beside 65,014 weeks with one. *Tried to refute.* A comment in `local/mws.py:419-422` says that values which are compared with a limit are not rounded, and why. It is about the watershed layer. That layer does not round its own VCI, but takes the mean of the rounded pixels. [#991](https://github.com/fplaunchpad/core-stack-backend/issues/991) is the same fault for the area sown, and [#210](https://github.com/fplaunchpad/core-stack-backend/issues/210) for SPI. Neither names VCI or MAI. The effect is small, about 1%. Best added to #991.

**2. A MODIS tile that is late for the whole year is never fetched.** `local/download.py:728` and `741`. A composite waits for its missing tiles for 45 days. But a tile counts as missing only when the same year has it on another date. If a tile is not there yet for any date of the year, the composites are written without it at once. They are then done, and the tile is never fetched. The manifest does not say that they are incomplete. With three tiles, on 20 May 2026:

```
h25v07 late for 1 and 9 May     both written without it; when it is out: nothing is fetched
h25v07 late for 9 May only      9 May waits; when it is out: 9 May is written with it
```

*Tried to refute.* The list of all tiles of the grid is there (`grid.tiles`), but some of them may lie over the sea, where NASA may have no tile. That explains the choice. The tiles of earlier years would be a safe list. The case needs a run while NASA is still publishing. It is most likely for evapotranspiration, which comes out once a year for the whole year. We have not seen it in real data. [#206](https://github.com/fplaunchpad/core-stack-backend/issues/206) is another fault: there the late image is fetched, and the layers are not made again.

**3. The onset on Earth Engine.** `generate_layers.py:310-424`. Two new points on a function with known ones ([#40](https://github.com/fplaunchpad/core-stack-backend/issues/40), [#166](https://github.com/fplaunchpad/core-stack-backend/issues/166)).

*An area in none of the five boxes gets the northern zone.* `argmax` of five zeros is 0 (line 321). For a box at 92 to 93° E, 11 to 12° N, in the Andaman Islands, the code takes the 75th percentile of the north, where Tamil Nadu has the 50th. The onset then comes from the rain between Rajasthan and Kashmir. *Tried to refute.* #166 says that there are gaps between the boxes, but not what happens there. Whether a drought layer was ever made for the islands we do not know.

*The day is one early, or that of the week's start.* The onset is the day before the rain rises. Only six of the seven days of the week are looked at (line 387). When the week of the onset starts on 4 June:

```
rain begins on   4 June   5 June   7 June   9 June   10 June   19 June
onset            4 June   4 June   6 June   8 June   4 June    4 June
```

*Tried to refute.* The day before the rise may be meant. The end of a date range is left out in Earth Engine, so the seventh day is most likely a slip. Beside #40, which moves the onset by weeks, it is small. Best as a comment there.

**4. The older script for the causes counts wrongly, but nobody reads it.** `drought_causality.py:54-55` and `89-97`. The number of dry spells adds up all columns with `dryspell` in their name, and `dryspell_length_<year>` is one of them: four windows and a length of 7 give 11. A watershed without any value of VCI, MAI and SPI gets the classes "poor", "poor" and "extremely dry", as all counts are 0 and the last class wins. *Tried to refute.* The columns stay in a table inside the script, and we found no reader. So no published figure is wrong. It matters if entry 70 is ever put to use.

## Small, and perhaps meant

- **A mean over 16 weeks** can be rounded down at a half: 0.0625 gives 0.062 (`local/mws.py:438-447`). Run.
- **Two watersheds on each other.** The first keeps no pixel by its centre and gets those that it touches (`local/mws.py:227-246`). Of three outlines of 9, 16 and 9 pixels, with the first and last the same, the pixels given are 9, 12 and 9. Run. We do not know whether watersheds overlap.
- **The margin of 10 km** around India is measured on the plane of MODIS (`local/download.py:497`). On the ground it is 6.8 to 14.7 km in the northeast. The guide says 10 km. Run. No figure depends on it.
- **The nearest region** is not settled for cells equally near to two (`local/onset.py:124`). Run: the choice of scipy is another than the northernmost in 5,620 of 17,750 such cells. It matters only for cells outside all states with a region.

## Known, and met again

| | |
|---|---|
| Onset nearly the same every year; wrong zone at a border | #40, #166 |
| Scanty from -59 on Earth Engine | #172. `rf_dev_table` run again: -59.5 is scanty |
| Missing deviation read as normal | #177 |
| Windows into November | #176 |
| SPI rounded before its limit | #210. It also decides whether SPI is named as a cause |
| Area sown rounded before its limits | #991 |
| Drought year from 5 or 6 weeks | #218 |
| The older causes | #59, #61, #164, #175 |

## Looked at and not wrong

- The way north is never a whole number of days for the seven regions, so rounding up never meets a limit there.
- A watershed's causes use the same class for each window as its labels do: 6,000 made-up seasons.
- Text order among equal causes looks arbitrary, but it is the same in every run.
- `calendarRange` with one number, in the normal rain, is a day of the year by default, as far as we remember the documentation.

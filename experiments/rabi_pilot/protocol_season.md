# Protocol: does the right year do better?

Written on 28 December 2026, while TESSERA of 2019 and 2020 was being read and before any score with those years, or with Sentinel of those winters, was made. The scores of 2021 and 2022 in [README.md](README.md) had been seen.

A model can find fallow fields because it sees the winter of the survey, or because it knows how a field is used in most years. The survey is taken to be of rabi 2021-22. Two inputs that differ only in the winter tell the two apart.

| | Right winter, 2021-22 | Wrong winter, 2019-20 |
|---|---|---|
| TESSERA v1.1 | 2021 and 2022 | 2019 and 2020 |
| Sentinel-2, six bands and three indices, and Sentinel-1 | July 2021 to June 2022 | July 2019 to June 2020 |

Labels, map v4, the fields without rice and sugarcane, the model, the squares of 20 km and the gap of 5 km are those of [protocol.md](protocol.md). As one division into folds was found to matter, each score is the mean over five divisions, seeds 0 to 4.

**The question that decides:** errors of the map among the first 250 fields in Uttar Pradesh, right winter less wrong winter, for each of the two inputs. 95% intervals from 2,000 draws of squares.

- TESSERA's interval is above 0: it sees the winter of the survey, beyond the usual use of a field.
- It holds 0 and that of Sentinel is above 0: the winter can be seen, and TESSERA adds nothing for it that we can show.
- Both hold 0: these labels do not separate the winter from habit, and the first run says nothing about seasons.
- An interval is below 0: the survey may be of another winter. No claim is made.

The same is said, as a description only, of the area under the ROC curve for cropped against fallow, of the single years 2019 to 2022, and of Bihar and Rajasthan. Odisha is left out, as the survey and the map do not seem to mean the same there.

**What it cannot show.** The map is itself made from the winter of 2021-22. The years also differ in rain, clouds and the quality of the images, so a better score of one year is not only the season. The winter 2020-21 is not used, as TESSERA of 2021 has a part of it.

## Changes after the run

None.

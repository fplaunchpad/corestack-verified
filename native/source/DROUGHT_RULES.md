# How a week is called a drought: the rules on one page

These are the rules we have implemented for a small watershed and one kharif season. They follow the local version of CoRE Stack's drought layer, which is based on the Manual for Drought Management. The proofs show that the program follows these rules. They do not show that the rules are good hydrology, and no hydrologist has read them yet.

**1. When we look.** We look at every four weeks in a row between 7 May and 28 October. Four weeks that begin before the week of monsoon onset are never a drought. The onset is worked out from each year's rain.

**2. Is there too little rain?** Four weeks can be a drought only if at least one of these holds:

- each of the four weeks has less than half its normal rain;
- the four weeks together have 40% of their normal rain or less;
- the standardised precipitation index (SPI) of the four weeks is below -1.5.

Normal rain is the mean of the same weeks from 1981 to the year before the season.

**3. Do the crops show it?** We then look at three signs. The first two are averages over the watershed's kharif cropland.

| Sign | Moderate | Severe |
|---|---|---|
| Vegetation (VCI): where this year's greenness and leaf water lie between the lowest and highest since 2000; the worse of the two counts | 40% to below 60% | below 40% |
| Moisture (MAI): water the crops used, out of what they could have used | above 50%, to 75% | 50% or less |
| Area sown in kharif, out of the 2017 to 2024 average | above 75%, to below 85% | 75% or less |

**4. The class of the four weeks**

| Class | When |
|---|---|
| None | rain is not too low by rule 2 |
| Mild | rain is too low, and at most one sign is moderate or severe |
| Moderate | rain is too low, and at least two signs are moderate or severe, but it is not severe |
| Severe | rain is too low, two signs are severe, and the third is at least moderate |

**5. The class of a week** is the worst class of any four weeks that contain it.

*Example.* The four weeks have 35% of their normal rain, VCI is 38%, MAI is 48% and the area sown is 80%. Two signs are severe and one is moderate, so it is a severe drought. With 90% sown it would be moderate.

## Questions for a hydrologist

1. **How much land must we be able to compare?** The area sown is compared only on land that the satellite maps cover in all eight years and in the season itself. There is no minimum, so a small part of a watershed can decide. We tried this on the 114 watersheds of Chintamani: hiding the north third of each in 2019 alone changed the area-sown level in 38 of 1,026 seasons.
2. **Should a season be part of its own average?** The seasons of 2017 to 2024 are. A bad year lowers the average it is compared with, so it is severe only at 72.4% of the other seven years, and not at 75%. Leaving each season out would give 31 of 912 seasons in Chintamani a worse area-sown level, and none a better one.
3. **Should a missing measurement count as normal?** It does. The program marks each class that a missing measurement could change.
4. **Is SPI worked out from the watershed's average rain?** We do that. CoRE Stack works out the SPI of each rain cell and averages those.

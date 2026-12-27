# Pipeline A: what looks wrong in CoRE Stack

At `d5cdc25d`. "Searched" means `reference/findings/findings.csv`, and the titles and texts of the 550 issues and 419 pull requests in our fork. The issues upstream were not searched. The runs used the project's own functions, taken from the checkout, in the scratchpad.

## Not known before

### 1. A water body is divided equally, however little of it a watershed holds

`stats_generator/utils.py:2669-2685` divides each area by the number of watersheds in the list. The catalogue asks about this, and there is no finding or issue. The sum over all watersheds is right. The single watersheds are not.

`create_excel_for_swb` on the published layer of Chintamani, against the water pixels of the same bodies inside each watershed, mean kharif area over nine years:

| Watershed | Sheet, ha | Pixels inside, ha |
|---|---|---|
| `3_3784` | 43.20 | 12.09 |
| `2_30156` | 13.18 | 36.27 |
| `3_5690` | 37.50 | 58.77 |
| `2_28284` | 19.40 | 36.51 |

It differs by more than 10% in 32 of 114 watersheds. In the watersheds that share no body, the largest difference is 0.03 ha. The figures follow: water against cropped land in kharif is 7.8% for `3_3784` and would be 2.2%, and 2.8% for `2_30156` and would be 7.7%. 11 bodies list a watershed that holds the centre of none of their pixels, and it still gets a full part.

Part of the table comes from [#99](https://github.com/fplaunchpad/core-stack-backend/issues/99), where a body cut by the tehsil boundary counts whole. Without the cut bodies, the extent still differs by more than 10% in 26 watersheds: 31.87 ha against 81.69 ha in `2_30156`.

It may be meant as an approximation. Then it is a question: should a watershed get the part that lies in it?

### 2. A year that the water layer does not have becomes a year without water

`utils.py:2663-2666` uses 0 for a missing property. If LayerInfo names later years than the layer has, those years are 0 ha, and the mean kharif area falls. A body with 8 ha in its only year, run with an `end_year` two years later:

```
end_year 2017   mean kharif 8.0 ha
end_year 2019   mean kharif 2.6667 ha
```

A share that is null in the layer also becomes 0 ha (`utils.py:2638`). A null area stops the sheet with a `TypeError` (`utils.py:2669`). The same kind of fault is known for other sheets, in [#17](https://github.com/fplaunchpad/core-stack-backend/issues/17) and [#589](https://github.com/fplaunchpad/core-stack-backend/issues/589), and [#895](https://github.com/fplaunchpad/core-stack-backend/issues/895) says how the years can come apart. None names this sheet. In the layer of Chintamani nothing is missing, so this shows only with a wrong `end_year`.

### 3. The total water area is 0 when only the extent is missing

`utils.py:2648` recovers a missing `area_ored` for the seasons, but `utils.py:2683` reads the property again. A body of 10 ha without `area_ored`:

```
kharif 8.0   rabi 5.0   total_swb_area_in_ha 0.0
```

With `area_ored` present but null, the sheet stops with a `TypeError`. Both published layers that we have give `area_ored` for every body, so this concerns older layers.

### 4. Cropped land that is partly missing makes the share of water too high

`mws_indicators.py:102-108` adds the crop areas that are present. With 1 ha of water and 10, 30 and 10 ha of crops the share is 2%. With the 30 ha missing it is 5%. The sheet of crops writes 0 for a missing property ([#17](https://github.com/fplaunchpad/core-stack-backend/issues/17)), which has the same effect, so repairing #17 alone does not repair this.

### 5. The data dictionary calls the seasonal areas percentages

`public_api/data_dictionary/get_tehsil_data.json:6171` and the entries after it describe `kharif_area_in_ha_...`, `rabi_...` and `zaid_...` as a "percentage of water availability", and some have the unit `%` (line 6202). The sheet holds hectares. Read, not run. The table that the report makes of them is headed in hectares.

### 6. Smaller points

- **Name of the ratio.** `mean_kharif_rabi_ratio` is rabi divided by kharif (`mws_indicators.py:608`), and the data dictionary does not list it. It does list `mean_kharif_water_surface_area` (`other_public_api.json:227`), which is calculated and never put into the result (`mws_indicators.py:1847` has only the ratio). Searched the checkout for both names.
- **Early rounding.** The sheet rounds to 0.01 ha and the indicators use these values. In `3_7038` the share in zaid is 37.7% and would be 39.1%.
- **Size class.** The limits are 499, 999 and 4,999 m² (`swb1.py:240-246`), so 499.5 m² is called 500-1000. The catalogue notes it. It cannot happen while each pixel counts as 100 m², and could after the repair in [#286](https://github.com/fplaunchpad/core-stack-backend/issues/286).

### 7. To check on Earth Engine: a gap in one year may remove a pixel from the extent

`swb1.py:93` joins the years with `Or`. As far as we know, Earth Engine masks the result of `Or` where either side is masked. If a yearly map is masked at a pixel in one year, the pixel would then leave the extent for all years. **Not run**, and we have not seen a yearly map with such a gap: in Chintamani the pixels without data are the same in all nine years.

## Known, and confirmed here

| Fault | Known as | What we saw |
|---|---|---|
| The extent leaves out the last year (`swb1.py:92`) | [#22](https://github.com/fplaunchpad/core-stack-backend/issues/22), PR 30 | the published layers include it: 91 bodies in Chintamani and 364 in Jamner have water only in 2025-26 |
| The kharif share is always 100% (`mws_indicators.py:119-153`) | [#23](https://github.com/fplaunchpad/core-stack-backend/issues/23) | 100% in all 114 watersheds of Chintamani |
| 100 m² for each pixel (`swb1.py:235`) | [#286](https://github.com/fplaunchpad/core-stack-backend/issues/286), PR 287 | the published layer has ground areas, 96.6 to 96.8 m² for a pixel |
| A body that is cut by the tehsil boundary counts whole in the sheets | [#99](https://github.com/fplaunchpad/core-stack-backend/issues/99) | 24 bodies in Chintamani have a smaller shape than their extent, 22 of them with a watershed outside the tehsil in the list. The sheet also has rows for 18 watersheds outside the tehsil, with 135.84 ha |
| -9999 for a mean or ratio that is missing | [#435](https://github.com/fplaunchpad/core-stack-backend/issues/435) | `mws_indicators.py:553-618` |
| New years do not update a layer from Earth Engine | [#288](https://github.com/fplaunchpad/core-stack-backend/issues/288) | not run again |

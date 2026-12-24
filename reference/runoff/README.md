# One runoff definition, two implementations

24 December 2026. CoRE Stack computes daily runoff on the GPU and in Earth Engine. We compared both, at revision d5cdc25d, with one executable definition in Lean.

[Runoff.lean](Runoff.lean) states the standard SCS-CN rule documented in the GPU code and proves four facts over exact rationals: the model of the GPU logic equals the definition for nonnegative inputs, runoff lies between zero and the rain, the Earth Engine formula ignores the very wet retention once rain passes the average threshold, and it is strictly low when there is no antecedent rain. The models were typed by hand. [source.py](source.py) instead extracts the formulas from CoRE Stack's source, so the numerical comparison does not rely on them.

```sh
python compare.py BACKEND_GIT WORKDIR [--gee KEY.json]
python reachable.py BACKEND_GIT KEY.json WORKDIR
```

Needs Lean 4.32.2, NumPy and earthengine-api. The Earth Engine calls evaluate constant images at a point and list image dates. They create no assets. Never commit the key. See [results.txt](results.txt).

## Limits

* The definition follows the GPU documentation. A hydrologist has not reviewed it. The Earth Engine code may intend the Mishra-Singh method, which includes the M term.
* The GPU code ran on NumPy, not CuPy.
* We evaluated Earth Engine formulas on constants, not the whole pipeline or a published layer.
* A comment in the GPU source already says that the Earth Engine code has P + Ia in the denominator.
* In isolation the formula gives impossible values for water, because retention becomes -254 mm. The pipeline cannot reach them: its antecedent window includes the current day. Water then always gives zero runoff, while the GPU code lets all rain on water run off.

## One season

`python season.py BACKEND_GIT KEY.json WORKDIR LAYER.json` uses GSMaP rain for July to October 2020 at the bounding-box centres of 12 watersheds, evenly spaced in UID order. Rain is real. Land is assumed: cropland at slope 0.03, with each soil group in turn. The Earth Engine window is four days including the current day. The GPU code uses the five days before it. The results are appended to results.txt. We did not vary the season, the region or the land cover, and did not compare with measured runoff or a published layer.

## Days and the running total

The definition also covers dates: `daily` takes rain by day and says which five days are antecedent. `gpu_daily` proves that the GPU loop, which keeps the last five days and updates their total, computes the definition on every day in exact arithmetic. `storm_classes` gives a single storm that the definition calls dry and the Earth Engine window calls very wet.

The GPU loop updates its total in 32-bit floats. The total can end slightly below zero after a dry spell, and the formula then returns no runoff (`gpu_negative`). [rolling.py](rolling.py) runs CoRE Stack's own `process_tile` on lists of rain, and `python drift.py BACKEND_GIT RAIN.json` measures the effect. RAIN.json has the rows that season.py caches.

With 0.3 mm, 0.1 mm, five dry days and then 100 mm, runoff on soil C is 0 instead of 23.8 mm. On one year of rain at 114 Chintamani points (18 distinct series), the total was below zero on 672 of 6,570 point-days, but only two point-days changed, by 0.05 mm in all on soil D and none on the other soils. The rain on those days was at most 25 mm. A heavy storm after a dry spell would lose all its runoff. We did not look for one in other years or regions.

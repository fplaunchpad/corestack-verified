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
* The GPU code ran on NumPy, not CuPy. Its rainfall window, the five days before the current day, was read from the source.
* We evaluated Earth Engine formulas on constants, not the whole pipeline or a published layer.
* A comment in the GPU source already says that the Earth Engine code has P + Ia in the denominator.
* In isolation the formula gives impossible values for water, because retention becomes -254 mm. The pipeline cannot reach them: its antecedent window includes the current day. Water then always gives zero runoff, while the GPU code lets all rain on water run off.

## One season

`python season.py BACKEND_GIT KEY.json WORKDIR LAYER.json` uses GSMaP rain for July to October 2020 at the bounding-box centres of 12 watersheds, evenly spaced in UID order. Rain is real. Land is assumed: cropland at slope 0.03, with each soil group in turn. The Earth Engine window is four days including the current day. The GPU code uses the five days before it. The results are appended to results.txt. We did not vary the season, the region or the land cover, and did not compare with measured runoff or a published layer.

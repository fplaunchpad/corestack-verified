# How much the choice of runoff equation matters in Chintamani

CoRE Stack uses model 2 of [Mishra et al. 2005](https://doi.org/10.1002/hyp.5736). The paper recommends model 6. `model6.py` runs both on the same rain, land, slope and evapotranspiration, for 114 watersheds from July 2017 to June 2026.

```sh
python model6.py /path/to/mishra2005.pdf    # numpy, pdftotext, and the outputs in native/build
```

It needs the inputs of [reference/inputs](../inputs/README.md), `native/build/chain.json`, and the output of `retention list` as `native/build/retention.txt`. It is a floating point script, not a proved program. Its model 2 is within 0.0016 mm a day of the proved one.

**Curve numbers.** A curve number belongs to the model it was fitted for. In table II of the paper the median is 87.6 for model 2 and 59.7 for model 6, on the same watersheds. So we fitted the retention of model 6 to that of model 2 over the 234 watersheds. The fit is weak (r² 0.27), so the table has runs at the quartiles of its error too.

| Run | Runoff in nine years, mm | Share of rain | Change of storage, mm |
|---|---|---|---|
| Model 2 | 876 | 10.8% | 178 |
| Model 6, converted curve numbers | 988 | 12.2% | 66 |
| the same, retention at the lower quartile | 1465 | 18.1% | -411 |
| the same, retention at the upper quartile | 839 | 10.4% | 215 |
| Model 6, handbook curve numbers unchanged | 3125 | 38.7% | -2071 |
| Model 6, scaled to the total of model 2 | 876 | 10.8% | 178 |

Runoff by year from July, mm:

| Run | 2017 | 2018 | 2019 | 2020 | 2021 | 2022 | 2023 | 2024 | 2025 |
|---|---|---|---|---|---|---|---|---|---|
| Rain | 1065 | 527 | 626 | 1107 | 1457 | 691 | 651 | 859 | 1094 |
| Model 2 | 127 | 24 | 12 | 85 | 181 | 41 | 48 | 95 | 262 |
| Model 6, converted | 136 | 45 | 49 | 130 | 211 | 74 | 63 | 99 | 182 |
| Model 6, same total | 121 | 39 | 42 | 115 | 188 | 66 | 55 | 87 | 162 |

There is no measured runoff here, so this shows how sensitive the figures are, not which model is right. The conversion comes from watersheds in the USA. The last year ends on 19 June 2026.

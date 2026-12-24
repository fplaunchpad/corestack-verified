| Id | Fault | Lines of run_off.py |
|---|---|---|
| F1 | The rain of the 5 days before (P5) covers 4 days and includes the day whose runoff is computed | 355-362 |
| F2 | The AMC II condition has no upper bound of 52.5 mm, so heavy antecedent rain does not reach AMC III | 411-413 |
| F3 | The denominator of the SCS-CN formula has the wrong sign for 0.2*S | 411-413 |
| F4 | A curve number of 0 (water) gives 25400/0 = 0 and a retention of -254 mm, so water has no runoff | 334-346 |
| F5 | The slope is in degrees where the correction needs a gradient | 305-307 |
| F6 | The daily sequence includes both ends: 15 days for a fortnight or 365 for the annual layer, against 14 and 364 days of rain | 430 |

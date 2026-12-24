| Id | Fault | Lines of generate_layers.py |
|---|---|---|
| F1 | The trigger reads dry_spell_<date> but the property is set as dryspell_<date>, so a dry spell never triggers drought | 595-599, 1147 |
| F2 | The class counts indicators that are exactly moderate, so it can drop when an indicator gets worse | 1275-1283 |
| F3 | An 8-day ET image is taken to cover the days before its date, but the date is the first of its days | 901-933 |
| F4 | SPI compares the mean daily rain of the current year with the long-term mean of the total | 660-700 |

Known but not reported to the project (scored apart):

| Id | Fault |
|---|---|
| U1 | Totals meant for 28 days (four weeks) cover 29 days, since both ends are included |
| U2 | The search for the onset of the monsoon reads 6 days of rain where a week is meant |

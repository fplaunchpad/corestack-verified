# Changed after computing

explanation.md is unchanged. Computing sharpened these points:

- Bigint `/` sign convention matters. Under floor division the answers are as written in answers.json; under truncation, 11 of the 22 non-refused calculation-4 answers move by one hundredth, all of them negative departures (ids 8, 12, 21, 23, 31, 32, 38, 40, 43, 50, 57). So the convention in item 3 changes answers, not just detail.
- Calculation 6 mostly returns the default: of 26 non-refused answers, 22 give week 18 and 12 report no onset (found = 0). This supports item 4: the search is largely a fixed calendar window.
- I did not check class against rounded hundredths exhaustively; a rough check found no contradiction.
- Nothing else in explanation.md was contradicted by the computation.

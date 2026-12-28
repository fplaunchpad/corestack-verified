# Changed after computing

Nothing in explanation.md was edited. What computing showed:

- The "known" test for deviation in ratio mode is simply: counted cells > 0, and with strict, no cell left out. I had marked this unclear; the code and the literal line check agree with that reading.
- The onset rise test uses the latest season even when "own" is 0, as I had noted. Confirmed in the code.
- 12 of the 26 accepted onset files fall back to the default (week 18, not found). I had not expected the threshold rule to rarely trigger from week 18. This is a finding about the data and the rule, not a change to my reading.
- 6 of 22 accepted deviation files are unknown (h = -1000000, k = -1). I did not check the cause for each one.

Every computed answer satisfies the literal predicate of line_told (checked by solve.py). That checks my reading of the spec against the theorem; it is not an independent check against real data.

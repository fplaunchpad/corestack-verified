# Decisions to confirm

1. **Must a check dam or loose boulder structure be over 10 m from drainage?** At present, 10 m or less is rejected for every structure. These two are built across the channel, so correct sites fail. Exempt them only. This changes the worked example at 8 m.

2. **What does a missing map value mean?** At present it becomes 0, so a check dam with no slope data passes the slope rule. It should be "not evaluated", because absent data is not evidence of flat land.

3. **Can a site be recommended when a measure was not evaluated?** At present, yes. It should be "Cannot be decided", unless another measure already fails. Otherwise "Recommended" claims a check that was not made.

4. **Which catchment area applies to farm ponds, 30-40 models and trenches?** At present, the largest within 30 m. A nearby stream cell can then reject a suitable field. Use the cell at the point; keep the largest for structures built on channels, where it corrects small position errors.

5. **Should the decision show partial acceptance?** At present, a site with partially accepted measures is plainly "Recommended". It should be "Recommended with caution", still counted as true, because the user acts on the headline.

6. **Should farm ponds, 30-40 models and trenches be rejected beyond 150 m from drainage?** At present, yes. The specification keeps this, but I doubt it: they hold rain or runoff on fields and slopes, and need no channel nearby. Consider removing the upper limit.

7. **Should first-order locations be rejected for farm ponds and 30-40 models?** At present, only orders 2 to 6 are accepted. The specification keeps this, but catchments of 1 to 10 ha are usually first order, so few sites can pass. I would accept order 1.

8. **What is the stream order away from a channel?** At present, it is read at the point. The specification keeps this, assuming that the map gives every cell an order. If it marks only channels, use the nearest line's order, or most sites off channels cannot be decided.

9. **Which loose boulder slopes are partially accepted?** At present, 1 to 10% is accepted and 6 to 20% partially accepted, so 6 to 10% is in both and counts as accepted. I use 10 to 20%, which keeps all results. The intended split may be at 6%.

10. **Is a loose boulder slope below 1% rejected?** At present, step 6 rejects it, but the table's "not accepted" column lists only above 20%. I keep the rejection, as for trenches. Confirm that the missing entry is an oversight.

11. **Is "Croplands" suitable for the 30-40 model?** At present, it is in none of that structure's lists, so it is not evaluated. It should be accepted, because single, double and triple cropping all are.

12. **Are limits applied before or after rounding?** At present, after rounding to two decimals, so a 15.004% slope passes a maximum of 15. Compare the unrounded value and round only for display, so that the stated limit is the real one.

13. **What if no drainage line lies within 10,000 m?** At present, the missing distance becomes 0 and the site is rejected as too near drainage. It should be rejected as too far, separately from missing drainage data. The explanation is otherwise the opposite of the truth.

14. **Which land cover class does the report show?** At present, only the class supplied with the request. It should also show the class used, because a class worked out from maps can decide the result and the user must be able to dispute it.

15. **How many failed measures does the comment list?** At present, at most three of five, without saying that more exist. It should list all, because someone who corrects the three would otherwise think that the site then passes.

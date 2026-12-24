# Review checklist: calculations on time series and maps

1. **Can a missing value turn into zero unnoticed?**
   Each fill or default must be deliberate and stated: afterwards gaps and true zeros look the same.
2. **What does a sum give when a day is missing?**
   Delete one day's row: the sum should be missing, or be labelled a lower bound (valid only for quantities that are never negative).
3. **Does a mean divide by the number of values present?**
   Try some gaps, then all gaps: the count should be reported, and the all-gap mean should be missing.
4. **Does each window cover exactly the intended days?**
   Write out its first and last day; check the length, whether today is included, and whether the end date is excluded.
5. **Do consecutive periods, or two joined records, meet without gap or overlap?**
   Check that each day belongs to exactly one, and that lengths add up to the whole.
6. **Do dates survive leap years?**
   Compare 1 March in a leap and an ordinary year: its day number differs by one. Check century years too.
7. **Which class gets a value exactly on a threshold?**
   Test each bound, and compare `<` or `<=` with the specification.
8. **Do classes keep their order, and is missing handled separately?**
   Test values in rising order: the class must never reverse direction. A missing value needs an explicitly chosen class.
9. **Does a "consecutive" test measure the longest unbroken run?**
   Try marked days split by a break, and a run that ends on the last day.
10. **Does area add up each pixel's own area?**
    On a latitude and longitude grid, look for a pixel count multiplied by one fixed size.
11. **Is a share safe and sensible?**
    A zero whole should give missing. The part must lie within the same whole, so the result is between 0 and 1.
12. **Are areas added only for conditions that exclude each other?**
    Look for a pixel that meets two conditions, or one condition in several years: it would be counted twice.

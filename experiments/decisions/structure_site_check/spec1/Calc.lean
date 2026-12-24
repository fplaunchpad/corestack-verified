import Calc.Measure
import Calc.Rules
import Calc.Check
import Calc.Properties
import Calc.Examples

/-!
# Checking a site for a water or soil structure

* `Calc.Measure`: how the map layers near a point become the measured values.
* `Calc.Rules`: the rule table, and the two policies `asWritten` (the description, read
  literally) and `proposed` (what this specification says the check should do).
* `Calc.Check`: classification, decision and report, for any policy.
* `Calc.Properties`: what a user of the result can rely on.
* `Calc.Examples`: the worked example, and sites on which the two policies differ.

The specified calculation is `check proposed`.
-/

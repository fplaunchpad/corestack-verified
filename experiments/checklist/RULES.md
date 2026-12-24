# Scoring rules, fixed before any review was read

- found = 1 if a finding names the same fault at the same place, with the right reason. A finding on the same lines about something else is 0.
- partly = 1 (and found = 0) if it points at the right place and doubts the right thing, but gets the reason or the effect wrong.
- Every other finding is checked against the code: "right" (the figure is wrong or misleading as described), "choice" (a matter of policy, or it depends on something that the code does not show), or "wrong" (the code does not do this, or it is correct).
- The main result is the number of reported faults (F) found with and without the checklist. U rows, "right" and "wrong" findings are given apart.

# Rules, fixed before any guard or change was written (2026-12-24 19:19 IST)

- For each case, two agents write each kind of guard, and two others write nine changes each. No writer sees another's work. The guards are frozen with checksums before they meet any later version.
- Labels are checked before the guards run. A correct change must agree with the fixed code on many inputs for which the calculation is defined, and a faulty one must differ on an input that can occur. A change whose label fails this check is dropped and listed. So is one that a person could argue about.
- A guard stops a fault if it exits with 1. Any other exit code is an error of the guard and is counted apart. A crash of the code under test that the guard reports as a rejection counts as a rejection.
- Measures, for each kind: faults stopped (old fault undone, new fault, code before the fix), correct changes wrongly rejected, real later versions, tokens and time to write, lines.
- For a real later version in which the team changed the definition on purpose, a rejection is not counted as wrong or right. It is listed.
- Main comparisons: Lean against tests, and Lean against the Python reference.

# What we expect

Tests stop most undone faults and fewer new ones. The two references do better on new faults. The Lean guard and the Python reference stop nearly the same faults, since both compare figures with a second definition. The Lean guard costs the most.

# Notes on the cases, before the guards were written

The three fixes are the newest that have a later version. Three newer fixes (ccf698bf, d339b68f, 8504cccc) have none and were passed over. Each case has one real later version: one undoes the fix, one keeps the figures, one changes the definition on purpose.

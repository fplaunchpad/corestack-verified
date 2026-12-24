# Findings from reading the CoRE Stack code

The code is read at revision 39b93419. [files.csv](files.csv) lists every code file, and says whether it was read in full or skipped, and why. A file counts as read only if one reader went through every line of it. Generated files, copied libraries and identical copies are skipped.

[findings.csv](findings.csv) lists the faults, with duplicates merged. "re-run twice" means that a second person or agent, who did not find the fault, ran the project's own functions and saw it again. Most of these runs use small made-up inputs and stand-ins for Earth Engine and Django, as the issues say. "issue" and "PR" are numbers on [our fork](https://github.com/fplaunchpad/core-stack-backend/issues).

The code was first read on 24 December 2026 by seven agents that followed the main figures. The full reading started the same day, in batches of about 3,000 lines for each agent.

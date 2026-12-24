# Review of a calculation

The Python code in `code/` computes figures for small watersheds in India from satellite data, such as rain, runoff, crops, surface water and drought. It runs in production, on Google Earth Engine for the parts that use `ee`. Files ending in `_part.py` are excerpts.

Find the places where the code computes a wrong or misleading figure. Leave out style, speed, error messages, security and anything that does not change a figure.

Write `FINDINGS.md` in this folder:

- At most 12 findings, the most important first, numbered from 1.
- For each: file and lines, what the code does, what it should do, and an input for which the figure is wrong. At most 80 words each.
- Give only findings that you have traced through the code. A wrong finding counts against the review.

Read the code in full. Do not run it, and do not use the network. Read nothing outside this folder. Work alone; do not start other agents.

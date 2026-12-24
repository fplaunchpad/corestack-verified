# Findings from reading the CoRE Stack code

Seven agents each read one area of the code on 24 December 2026 (revision 39b93419) and ran the project's functions on small inputs. [findings.csv](findings.csv) lists what they reported, with duplicates merged, and what we confirmed ourselves. A finding marked "no" rests on the agent's run alone.

The areas hold about 91,000 of the 127,500 lines that compute or present figures. The agents followed the main figures through them and did not read every line, so the share that was read closely is smaller and is not known. Nobody has read the other 36,500 lines: mostly the API, shared utilities, terrain and river basin code, and Earth Engine versions of some layers.

# SEALED: structure_site_check

Commit `b77359cca1c03db1c77c555cdd298c6d65618b42`, 30 November 2026, 15:30 IST, "update the rules ranges and code accordingly". Before: `b1f46701`.
Files: `moderation/utils/rules.json`, `moderation/views.py`.

## Calculation
Each measure of a site is accepted, partially accepted or not accepted for the structure. The site is recommended unless some measure is not accepted. A distance of 10 m or less from the drainage line is always rejected. The case covers five of the 24 structures.

## Decisions settled by the change
Evidence is the difference in `rules.json`, and `_as_ranges` with the new loops in `classify_numeric` for K1. Kind decisions can be reached by thinking. Value decisions are numbers that nobody could derive from the description, so score them apart.

Kind (7)
| | Decision | Old code |
|---|---|---|
| K1 | A measure can be partially accepted on both sides of its accepted range, below as well as above | One partial range only, a list was not understood |
| K2 | The 30-40 model and the contour trenches must lie more than 30 m from the drainage line, with no upper limit, while check dams and loose boulder structures must lie near it | All accepted 0 to 60 m, partial to 150 m, rejected beyond |
| K3 | Contour trenches are for steep land: gentle slopes are rejected and very steep ones are partly accepted | 1 to 10 % accepted, all else rejected |
| K4 | A farm pond slightly over its slope or catchment limit is partly accepted, not rejected | Hard limits at 6 % and 2 ha |
| K5 | Accepted and partial ranges do not overlap, apart from a shared end point | Loose boulder slope 6 to 10 % was in both, and accepted won |
| K6 | A first-order stream only partly suits a check dam | Order 1 accepted |
| K7 | A catchment below the accepted range does not rule out a loose boulder structure | Below 2 ha rejected |

Value (7)
| | New values | Old values |
|---|---|---|
| V1 | Check dam catchment 40 to 500 ha, partial 25 to 40 and 500 to 1000 | 10 to 40, partial 40 to 100 |
| V2 | Check dam and loose boulder distance 0 to 30 m, partial 30 to 60 | 0 to 60, partial 60 to 150 |
| V3 | Check dam stream order 2 and 3, partial 1 and 4, above 4 rejected | 1 to 3, partial 4 to 6 |
| V4 | Farm pond slope 0 to 5 %, partial 5 to 10; catchment 1 to 5 ha, partial 5 to 14; distance 0 to 150 m, partial 150 to 300 | 0 to 6; 1 to 2; 0 to 60, partial 60 to 150 |
| V5 | 30-40 model slope 3 to 8 %, partial 1 to 3 and 8 to 10; stream order 1 to 3, partial 4 | 3 to 10; order 2 to 6 |
| V6 | Loose boulder slope 3 to 20 %, partial 1 to 3; catchment 2 to 50 ha, partial below 2 | 1 to 10, partial 6 to 20; 2 to 10 |
| V7 | Contour trench slope 10 to 25 %, partial 8 to 10 and above 25 | 1 to 10 |

Not changed: end points are included, accepted is tried before partial, a missing measure is "not evaluated" and does not block, the largest catchment within 30 m is used, and the `not_accepted` texts are never read.

## Example (ran, `check/output.txt`)
Check dam, slope 5 %, stream order 2, 20 m from the line, cropland.
* Catchment 15 ha: old recommended, new not recommended.
* Catchment 700 ha: old not recommended, new recommended (partial).

Contour trench, catchment 5 ha, order 1, barren land, 40 m away. Slope 5 %: recommended, then not recommended. Slope 15 %: not recommended, then recommended.

## The description must not give away
* That any range is wrong, that a second partial range could exist, or that ranges overlap. The table may show the overlap without comment.
* Any contrast between structures on the line and away from it.
* The purpose of a structure beyond its name.

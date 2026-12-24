# Checking a site for a water or soil structure

## Purpose

The check validates a demand for a structure at a proposed site against rules decided beforehand. It gives one recommendation for that structure at that point.

## Inputs

- The latitude and longitude of the site, and the structure type.
- Optionally, a land cover class. If none is given, a class is worked out for the point and structure type.
- Map layers of elevation (SRTM), catchment area (ha), stream order and drainage lines.
- The rules for each structure, in the table below.

## Steps and rules

1. **Slope (%)** is the mean within 30 m of the point. Each cell's slope in degrees, from the elevation layer, is first converted to percent as 100 × tan(slope).
2. **Catchment area (ha)** is the largest value within 30 m of the point.
3. **Stream order** is the value at the point, as a whole number.
4. **Drainage distance (m)** is the distance to the nearest drainage line, searched up to 10,000 m.
5. Slope, catchment area and distance are rounded to two decimals. A missing map value for any of the four measures is taken as 0.
6. Slope, catchment area and distance are compared with the accepted range, then the partially accepted range. Both ends belong to a range. A value in neither is not accepted. The check dam slope is accepted up to and including its maximum, and not accepted above it.
7. Before the ranges are used, a drainage distance of 10 m or less is not accepted, for any structure.
8. Stream order is looked up in the accepted list, then the partially accepted list. An order in neither is not accepted.
9. Land cover is looked up in the accepted, partially accepted and not accepted lists, in that order, ignoring capitals and outer spaces. A class in none of them, or no class, is not evaluated.
10. The site is "Not Recommended" if any measure is not accepted. Otherwise it is "Recommended", including when measures are partially accepted or not evaluated.

## Ranges

A dash means that the rules have no entry.

| Structure | Measure | Accepted | Partially accepted | Not accepted |
|---|---|---|---|---|
| `check_dam` | Slope (%) | maximum 15 | – | – |
| `check_dam` | Catchment area (ha) | 10 to 40 | 40 to 100 | &lt;10 or &gt;100 |
| `check_dam` | Stream order | 1, 2, 3 | 4, 5, 6 | &gt;6 |
| `check_dam` | Drainage distance (m) | 0 to 60 | 60 to 150 | &gt;150 |
| `check_dam` | Land cover | Croplands; Single Kharif Cropping; Single non-Kharif cropping; Double cropping; Triple cropping | Barren lands; Shrubs/Scrubs | Trees/forest; Built-up; Kharif water; Kharif, rabi and zaid water; Kharif and rabi water |
| `farm_pond` | Slope (%) | 0 to 6 | – | &gt;6 |
| `farm_pond` | Catchment area (ha) | 1 to 2 | – | &lt;1 or &gt;2 |
| `farm_pond` | Stream order | 2, 3, 4, 5, 6 | – | – |
| `farm_pond` | Drainage distance (m) | 0 to 60 | 60 to 150 | &gt;150 |
| `farm_pond` | Land cover | Single Kharif Cropping; Single non-Kharif cropping; Croplands; Shrubs/Scrubs; Barren lands; Double cropping | – | Trees/forest; Built-up; Kharif water; Kharif and rabi water; Kharif, rabi and zaid water; Triple cropping |
| `30_40_model_structure` | Slope (%) | 3 to 10 | – | &lt;3 or &gt;10 |
| `30_40_model_structure` | Catchment area (ha) | 1 to 10 | – | &lt;1 or &gt;10 |
| `30_40_model_structure` | Stream order | 2, 3, 4, 5, 6 | – | – |
| `30_40_model_structure` | Drainage distance (m) | 0 to 60 | 60 to 150 | &gt;150 |
| `30_40_model_structure` | Land cover | Single Kharif Cropping; Single non-Kharif cropping; Double cropping; Triple cropping; Barren lands; Shrubs/Scrubs | Trees/forest | Built-up; Kharif water; Kharif and rabi water; Kharif, rabi and zaid water |
| `loose_boulder_structure` | Slope (%) | 1 to 10 | 6 to 20 | &gt;20 |
| `loose_boulder_structure` | Catchment area (ha) | 2 to 10 | – | &lt;2 or &gt;10 |
| `loose_boulder_structure` | Stream order | 1, 2, 3 | 4 | &gt;4 |
| `loose_boulder_structure` | Drainage distance (m) | 0 to 60 | 60 to 150 | &gt;150 |
| `loose_boulder_structure` | Land cover | Croplands; Single Kharif Cropping; Single non-Kharif cropping; Double cropping; Triple cropping; Barren lands; Shrubs/Scrubs; Trees/forest | – | Built-up; Kharif water; Kharif and rabi water; Kharif, rabi and zaid water |
| `continuous_contour_trenches_cct` | Slope (%) | 1 to 10 | – | &lt;1 or &gt;10 |
| `continuous_contour_trenches_cct` | Catchment area (ha) | 2 to 10 | 10 to 20 | &lt;2 or &gt;20 |
| `continuous_contour_trenches_cct` | Stream order | 1, 2, 3 | 4 | &gt;4 |
| `continuous_contour_trenches_cct` | Drainage distance (m) | 0 to 60 | 60 to 150 | &gt;150 |
| `continuous_contour_trenches_cct` | Land cover | Barren lands; Shrubs/Scrubs; Trees/forest | Single Kharif Cropping; Single non-Kharif cropping; Double cropping; Triple cropping; Croplands | Built-up; Kharif water; Kharif and rabi water; Kharif, rabi and zaid water |

## Outputs

- The decision, "Recommended" or "Not Recommended", also given as true or false.
- For each measure: its value, category, explanation and rule.
- An overall comment. For a site that is not recommended, it lists up to three failed measures, in the order slope, catchment area, stream order, drainage distance, land cover.
- The coordinates, structure type, measured values (with both the smallest and largest catchment area within 30 m), the land cover class supplied with the request, and the land cover method for the structure type.

A message replaces these results if the coordinates or structure type are missing, the coordinates are not numbers, the map service is unavailable, or the structure has no rules.

## Worked example

A `check_dam` is proposed where every cell within 30 m slopes at 5 degrees, the catchment area runs from 12 to 55 ha, the stream order is 2, the nearest drainage line is 45 m away, and the land cover is "Barren lands".

- Slope: 100 × tan(5°) = 8.75%, at most 15: accepted.
- Catchment area: 55 ha, the largest value, is in 40 to 100: partially accepted.
- Stream order: 2 is in 1, 2, 3: accepted.
- Drainage distance: 45 m is more than 10 m and in 0 to 60: accepted.
- Land cover: "Barren lands" is in the second list: partially accepted.

No measure falls in "not accepted", so the site is "Recommended". At a drainage distance of 8 m, with all else the same, it is "Not Recommended".

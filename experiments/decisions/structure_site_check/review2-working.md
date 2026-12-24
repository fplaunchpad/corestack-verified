# Review of the site check

Worked by hand from DESCRIPTION.md only. Statements about field practice are my own knowledge and need confirming against the governing guideline. "D" numbers refer to DECISIONS.md.

## Inputs

- **Coordinates.** Only missing or non-numeric values give a message. A latitude of 95, swapped coordinates, or a point outside the maps would reach the measures and be read as zeros. I would reject impossible coordinates and say "outside coverage" for the rest.
- **Land cover.** A supplied class replaces the worked-out one (D13). A misspelling such as "Builtup" matches nothing and escapes the refusal for "Built-up" (D4). I would reject an unknown supplied class with a message.
- **Elevation.** SRTM cells are about 30 m wide, so a 30 m circle covers only a few cells. Drainage lines derived from such data are not reliable to 10 m, so even where a 10 m setback makes sense it is finer than the map supports.
- **Not considered.** Soil, rock, rainfall, existing structures, available runoff and land ownership. "Recommended" should be explained as "passes the map screening", not as approval to build.

## Steps

**Slope.** 100 x tan(slope) is right: 45 degrees is 100%, 5 degrees is 8.75%. Converting cells before averaging is also right. For a check dam, bed cells at 3% and banks at 35% can average above 15% and fail, though the channel is gentle (D14).

**Catchment area.** The largest value suits a dam that should sit on the channel. It does not suit a farm pond: a field cell of 1.5 ha next to a stream cell of 80 ha is measured as 80 and refused. The reverse error also occurs: a field cell of 0.2 ha beside one of 1.8 ha passes (D5).

**Stream order.** It is read at the point while catchment is taken from the surroundings, so they can describe different places. The description does not say whether the order layer covers all land or just streams. If just streams, a point must be on a stream cell for its order and yet over 10 m from the line for its distance, leaving a narrow strip of valid sites (D6).

**Drainage distance.** The table says 0 to 60 is accepted, but step 7 refuses 0 to 10. For a check dam, 0 m is the natural site (D2). If no line lies within 10,000 m, the value is presumably missing and becomes 0, so the explanation would be "too close" for a very remote site. I would report "none within 10,000 m" and treat it as farther than every limit.

**Missing values as zero (D1).** Effect by measure:

| Missing measure | Effect |
|---|---|
| Slope | Accepted for check dam and farm pond; refused for the other three |
| Catchment area | Refused for all |
| Stream order | Refused for all |
| Drainage distance | Refused for all, by the 10 m rule |

So missing slope can produce a false recommendation, and the others produce refusals with untrue explanations.

**Rounding.** 15.004% becomes 15.00 and passes; 10.004 m becomes 10.00 and fails. Effects are tiny. I would compare the unrounded value and round only for display.

**Combining.** One refusal deciding the result is reasonable for screening. Partial and unevaluated measures being equal to accepted ones is not (D3, D4).

## Ranges

- Shared ends (40 ha, 60 m) go to the better category. That is clear and I would keep it.
- Check dam: orders 4 to 6 are partial, but catchments over 100 ha are refused. Such orders seldom have so small a catchment, so the partial entry will rarely matter. Someone should confirm that larger streams are meant to be excluded.
- Farm pond: catchment 1 to 2 ha together with order 2 or more is a rare combination. Few sites can pass (D7). Orders above 6 are also refused though the not-accepted entry is blank.
- 30x40 structure: the same order problem, and "Croplands" is in no list (D7, D11).
- Loose boulder: accepted 1 to 10 overlaps partial 6 to 20 (D9); below 1% has no entry (D10).
- Contour trenches: the 10% limit seems low (D12), and the requirement to be near drainage conflicts with use on upper slopes (D8).
- Check dam: "Kharif water" describes many channels in the monsoon (D15).

## Examples by hand

1. **The worked example.** 8.75% accepted, 55 ha partial, order 2 accepted, 45 m accepted, Barren lands partial: Recommended, as stated. Two of five measures are partial, and the headline does not show it.
2. **Check dam on the channel.** Slope 3%, 25 ha, order 2, 0 m, Croplands. Everything is ideal, but it is Not Recommended by the 10 m rule.
3. **Check dam, no slope data.** 25 ha, order 2, 30 m, Croplands. Slope becomes 0, accepted: Recommended without a slope.
4. **Farm pond in a field.** Slope 2%, 1.5 ha, order 1, 100 m, Single Kharif Cropping. Not Recommended because of order 1. A farmer would expect a yes.
5. **Farm pond 200 m from a stream.** Otherwise suitable, with order 2. Not Recommended for distance alone, though it fills from field runoff.
6. **Loose boulder at 8%.** In both ranges; accepted because that range is checked first. At 0.5%: in neither, so refused, though the table does not say so.
7. **30x40 on Croplands.** Slope 5%, 4 ha, order 2, 50 m. Land cover is not evaluated, and the site is Recommended. The answer is right but the reason is absent.
8. **Check dam, everything partial.** 90 ha, order 5, 140 m, Shrubs/Scrubs, slope 15%. Recommended, the same decision as an ideal site.
9. **Trenches on a 20% degraded hillside.** Refused for slope; I would expect at least partial acceptance.

## Outputs

- The comment lists up to three failures of a possible five. Someone who fixes three may be surprised by a fourth. I would list all.
- The overall comment for a recommended site should name partial and unevaluated measures.
- Only the supplied land cover class is echoed. When the class is worked out, I would report the class used and its source.
- Reporting the smallest and largest catchment is useful; the value used should be labelled.
- A true/false result cannot carry "caution" or "incomplete". If kept, it should be true only for a complete, passing check.

#!/usr/bin/env python3
"""Which blocks of the library each catalogue entry would take.

The judgements in NEEDS are by a model that read the catalogue entry and, for the
entries in READ, the source at revision d5cdc25d. Nothing here is verified.
Usage: survey.py [CATALOGUE.json]    writes survey.csv and prints the tables.
"""
import collections, csv, json, pathlib, sys

HERE = pathlib.Path(__file__).resolve().parent
CATALOGUE = HERE / "../../reference/catalogue/catalogue.json"

# U unchanged, G after being made more general, A absent, X outside the library.
BLOCKS = {
    "ZA": ("U", "area of each code in a zone, nothing lost"),
    "SH": ("U", "share of two areas, rounded down, -1 without a divisor"),
    "BL": ("U", "p - q - e with running total and known flag"),
    "RO": ("U", "daily curve number runoff"),
    "DR": ("U", "weekly drought classes and dry spells"),
    "SM": ("G", "sum over a window, missing when a part is"),
    "MY": ("G", "mean over the values that are present, with their count"),
    "WM": ("G", "mean weighted by area"),
    "MX": ("G", "largest or smallest of the values that are present"),
    "EV": ("G", "true in any of the years"),
    "RUN": ("G", "longest run"),
    "CI": ("G", "crops for each unit of land"),
    "CAL": ("G", "days, months, seasons, years from 1 July"),
    "CUT": ("G", "classes from ordered limits"),
    "LUT": ("G", "table from code to code or number, with a value for the rest"),
    "UN": ("G", "change of unit and rounding"),
    "PA": ("G", "ground area of a pixel"),
    "MO": ("A", "most frequent value with a rule for ties"),
    "BE": ("A", "best of several by a score, with a rule for ties"),
    "QU": ("A", "median and other percentiles"),
    "KJ": ("A", "join and group by key"),
    "GM": ("A", "geometry of polygons"),
    "NB": ("A", "neighbourhood and distance on a grid"),
    "GR": ("A", "moving a raster to another grid"),
    "CC": ("A", "connected patches"),
    "TR": ("A", "trend (Mann-Kendall, Sen)"),
    "IP": ("A", "linear interpolation between known points"),
    "NL": ("A", "logarithm, root, sine, tanh and the like"),
    "YP": ("A", "correcting a class from the years around it"),
    "ML": ("X", "trained classifier or regression"),
    "IM": ("X", "reducing a collection of satellite images in Earth Engine"),
    "XF": ("X", "fit by an outside statistics library"),
}
LEAN_ONLY = {"MY", "EV"}      # stated in spec/Envspec, no Vox code of their own

# Entry number: blocks. "!" unchanged here although general use needs a change,
# "~" needs a change here. R: a rule of its own, always new and not counted.
NEEDS = """
0 SM! CAL! WM|1 SM|2 CAL!|3 WM UN CAL IM|4 SM CAL UN WM|5 WM GM R|6 NB XF|7 LUT|8 MO IM|9 LUT! CAL!
10 RO|11 R|12 NB NL UN|13 RO|14 RO|15 MX R|16 SM! WM CAL!|17 WM|18 GM|19 GR
20 BL|21 BL|22 LUT|23 WM GM|24 WM GM CUT|25 GM SH BE R|26 GM SH BE|27 SH~ UN|28 SM|29 GM
30 MX|31 ZA SH|32 GM KJ LUT SH~|33 IM NL R|34 ML IM|35 IM MY CAL|36 IM MY CAL UN|37 IP IM|38 SM CAL MY UN|39 MY
40 CAL|41 NL UN R|42 LUT|43 IM UN R|44 SH~|45 R|46 SH~ UN|47 CUT MY SH~ EV|48 CAL|49 CAL SH~ R
50 QU CAL SM GM|51 NB CAL RUN QU LUT|52 GM LUT NB|53 SM MY SH~ CAL|54 CUT|55 DR|56 DR|57 XF NL MY SM|58 ZA MY SH|59 GR ZA SH
60 MY CUT BE R|61 IM SH~ R|62 MX IM SH~ CAL WM|63 SM WM SH~ CAL|64 DR|65 DR|66 DR|67 DR|68 ZA~ MY|69 SM SH~
70 CUT MO|71 DR KJ BE R|72 GM|73 WM QU KJ|74 GR NL|75 GM GR|76 GR|77 UN|78 IM|79 IM LUT R
80 IM SH~|81 IM QU CAL|82 IM XF LUT|83 CUT|84 IP IM|85 IM MY CAL|86 ML IM|87 CUT MX IM R|88 IM MO MX R|89 IM MO
90 IM MO R|91 IM MO CAL R|92 IM MX CUT|93 BE IM LUT|94 LUT R|95 MO LUT R|96 YP|97 YP|98 YP|99 LUT
100 YP|101 YP|102 YP LUT|103 YP SH|104 UN R|105 PA|106 ZA LUT UN PA|107 MO|108 LUT R|109 LUT R
110 LUT R|111 LUT R|112 LUT R|113 LUT R|114 ZA UN PA|115 GR|116 ZA UN PA|117 EV ZA PA|118 CI|119 GM CUT
120 ZA SH CUT|121 NB WM NL|122 CUT NL R|123 ZA SH LUT|124 BE|125 MO|126 ZA SH LUT|127 ZA SH LUT|128 BE LUT|129 CUT GM BE
130 GM KJ|131 MX WM|132 CC EV|133 ZA EV SH UN|134 CUT UN|135 SH~ R|136 GM KJ|137 MX|138 GM|139 GM BE R
140 GM KJ|141 SH~ UN R|142 GM BE KJ|143 GM KJ R|144 NL UN|145 UN R|146 GM UN|147 CAL|148 WM CAL IM KJ|149 NB IM WM CUT
150 BE R|151 GM BE|152 XF R|153 NB BE NL|154 GM|155 IM WM LUT CAL|156 CAL|157 GM KJ LUT SH~|158 GR|159 KJ BE CUT
160 MX SH~ CUT LUT R|161 NB MX CUT NL R|162 SM CAL IM|163 SM CAL UN GR IM|164 BL~ CAL|165 XF CAL|166 QU IM CAL|167 IM SM MX CUT CAL|168 IM SM MX CUT CAL UN|169 MY NL SH~
170 IM NL MX MY CUT CAL|171 MO LUT CUT IM GR R|172 EV|173 RUN|174 IM LUT R|175 IM QU NL CAL|176 MY CUT GR|177 CUT GR R|178 SH~ R|179 CUT SH~ R
180 MY UN|181 ZA PA UN|182 LUT|183 GR|184 NB|185 LUT R|186 QU UN|187 QU UN|188 NL CUT|189 NL CUT MX
190 LUT|191 KJ SH|192 WM KJ|193 KJ LUT UN|194 SM SH~ R|195 ZA UN SH~|196 GM CUT|197 WM|198 TR QU XF|199 R
200 ZA WM SH~|201 ZA SH|202 NB NL|203 NB|204 MY MX|205 WM MX|206 MO LUT|207 CC NB GM CUT|208 ZA UN R|209 NB SH CUT R
210 MO|211 ZA LUT UN R|212 LUT GR|213 LUT GR MO R|214 ZA UN PA|215 MO|216 GR MO|217 CC CUT|218 LUT|219 CUT
220 WM|221 CUT LUT R|222 NB MO|223 NB NL|224 MO MY|225 WM LUT UN|226 IM LUT R|227 IM QU CAL|228 IM XF|229 IP IM
230 WM IM CAL|231 ZA MO UN IM|232 WM MX LUT UN|233 CUT UN|234 CUT|235 CUT R|236 LUT|237 UN R|238 GM UN|239 MO LUT GR
240 WM QU|241 ZA UN PA|242 WM MO LUT UN|243 GM|244 BE|245 GM SH BE|246 WM GM|247 GR R|248 NL SM UN CAL|249 SH~ MY CAL
250 CI WM GM EV|251 CAL BE|252 BE KJ|253 CUT MY SH~ EV|254 CUT MO MY SH~|255 ZA UN PA|256 GM KJ|257 SH MY|258 SH MY|259 UN
260 MY|261 TR|262 TR|263 MY CUT|264 SH MY|265 MY SH|266 MY SH|267 MX CAL|268 CUT SM R|269 MX
270 MY MX CUT|271 MY|272 KJ SH|273 SM|274 UN R|275 KJ MX|276 LUT|277 KJ R|278 MX MY|279 SH MY
280 KJ|281 IP CUT|282 LUT|283 SH KJ|284 MY SH|285 TR MY|286 SM|287 GM SH|288 SH~ KJ R|289 GM KJ CAL LUT
290 UN R|291 ZA~|292 CAL SM|293 KJ R|294 GM KJ|295 GM R|296 GM CUT BE|297 CUT|298 WM NL CUT BE|299 WM
300 CUT|301 WM|302 SM CUT|303 MY CUT R|304 SH CUT|305 TR SH CUT|306 SH WM|307 TR MY R|308 MY SH SM|309 NL GM UN
310 SM R|311 TR LUT R|312 WM CUT|313 MO SM LUT|314 SH CUT|315 TR MY CUT KJ R|316 SH MY TR CUT R|317 WM SH|318 CUT SH R|319 KJ
320 SH MY TR R|321 LUT|322 MX CUT LUT|323 MY|324 CUT LUT|325 GM KJ|326 KJ SM|327 SH UN|328 KJ UN|329 CUT R
330 UN|331 KJ|332 KJ GM|333 GM|334 MX GM|335 GM|336 PA|337 ZA SH PA|338 EV ZA PA|339 ZA SH BE
340 CI|341 CUT UN GM|342 GM BE|343 MO|344 BE GM NL|345 GM KJ|346 SM|347 CUT R|348 KJ SH|349 KJ MY
350 GM
"""

# Of the entries that need GM, those for which a table of overlaps (or of which shapes meet)
# is not enough: distances, buffers, centroids, pixels of a shape, repair of a shape.
BEYOND_OVERLAP = {5, 18, 29, 72, 75, 139, 146, 151, 154, 196, 207, 238, 243, 294, 295, 296, 309,
                  333, 334, 335, 341, 344}

# Entries whose calculation was read in the source.
READ = [0, 5, 17, 20, 21, 22, 24, 25, 26, 27, 28, 31, 32, 47, 53, 57, 58, 60, 63, 68, 69, 70, 71,
        73, 78, 84, 94, 96, 99, 104, 105, 106, 107, 108, 118, 119, 121, 123, 124, 125, 126, 128, 131,
        135, 137, 139, 142, 144, 150, 157, 159, 160, 161, 164, 168, 173, 175, 180, 181, 186, 191, 194,
        200, 204, 205, 207, 208, 209, 211, 213, 214, 215, 217, 218, 221, 225, 240, 242, 246, 249, 251,
        253, 254, 257, 260, 262, 268, 270, 273, 281, 284, 287, 288, 292, 299, 303, 306, 311]
# Among those: the source has a rule for missing values and the catalogue's label is absent.
NO_LABEL = [20, 71, 106, 108, 123, 124, 126, 128, 139, 142, 159, 186, 209, 217, 221, 268, 270,
            273, 303, 306]

AREAS = {
    "water: runoff, balance, wells": {"mws", "hydrology_gpu", "catchment_area"},
    "drought": {"drought"},
    "evapotranspiration": {"et_downscale"},
    "land cover map": {"lulc", "gee_computing"},
    "change of land cover": {"change_detection"},
    "cropping intensity, crop grid": {"cropping_intensity", "crop_grid"},
    "terrain, land cover on terrain": {"terrain_descriptor", "lulc_X_terrain"},
    "surface water bodies": {"surface_water_bodies"},
    "water rejuvenation, zones": {"water_rejuvenation", "waterrejuvenation", "zoi_layers"},
    "clart": {"clart"},
    "hazards, forest fire": {"hazards", "forest_fire"},
    "forest additionality": {"forest_additionality"},
    "tree health, fringe, grassland": {"tree_health", "forest_fringe", "tree_in_grassland"},
    "plantation": {"plantation"},
    "soil health, soil type": {"soil_health", "soil_type"},
    "farm boundaries": {"farm_boundaries"},
    "misc layers": {"misc"},
    "shared helpers": {"utils.py", "local_compute_helper.py"},
    "reports: indicators": {"stats_generator"},
    "reports: text": {"dpr"},
}
CANDIDATES = {
    "terrain with land cover": [115, 123, 124, 125, 126, 127, 128, 129],
    "terrain classes from elevation": [121, 122, 130],
    "surface water bodies": list(range(132, 144)),
    "water areas by season, with reports": [132, 133, 134, 135, 257, 258, 266, 288, 306, 316],
    "drought causality": [55, 65, 66, 71],
    "plantation suitability": list(range(219, 239)),
    "clart": list(range(157, 162)),
    "hazards": list(range(162, 182)),
    "tree health": list(range(212, 219)),
    "soil health": [239, 240, 241, 281],
    "forest fringe": [206, 207, 208],
}


def area_of(entry):
    parts = entry["sites"][0]["file"].split("/")
    key = parts[1] if parts[0] == "computing" else parts[0]
    if entry["id"] == "ndmi-slope-zoi":
        key = "water_rejuvenation"
    return next(name for name, keys in AREAS.items() if key in keys)


def needs():
    table = {}
    for item in NEEDS.replace("\n", "|").split("|"):
        if item.strip():
            number, *words = item.split()
            found = {}
            for word in words:
                name = word.rstrip("!~")
                if name != "R":
                    found[name] = {"!": "U", "~": "G"}.get(word[-1], BLOCKS[name][0])
            assert int(number) not in table, number
            table[int(number)] = (found, "R" in words)
    return table


def rating(found):
    kinds = set(found.values())
    if "X" in kinds:
        return "outside"
    if not kinds:
        return "own rule only"
    if kinds == {"U"}:
        return "unchanged"
    if "A" not in kinds:
        return "more general"
    return "partly" if kinds & {"U", "G"} else "absent"


def shares(rows):
    kinds = collections.Counter(k for found in rows for k in found.values())
    total = sum(kinds.values()) or 1
    return [100 * kinds[k] / total for k in "UGAX"]


def main():
    entries = json.load(open(sys.argv[1] if len(sys.argv) > 1 else CATALOGUE))
    table = needs()
    assert sorted(table) == list(range(len(entries)))
    assert set(NO_LABEL) <= set(READ)
    assert not any("missing-values" in entries[i]["patterns"] for i in NO_LABEL)
    with open(HERE / "survey.csv", "w", newline="") as out:
        w = csv.writer(out, lineterminator="\n")
        w.writerow(["number", "id", "area", "unchanged", "more_general", "absent", "outside",
                    "own_rule", "rating", "read_in_source", "missing_rule_not_labelled", "only_earth_engine"])
        for i, e in enumerate(entries):
            found, own = table[i]
            by = lambda k: " ".join(b for b, s in found.items() if s == k)
            w.writerow([i, e["id"], area_of(e), by("U"), by("G"), by("A"), by("X"), int(own), rating(found),
                        int(i in READ), int(i in NO_LABEL), int({s["kind"] for s in e["sites"]} == {"gee"})])

    names = ["unchanged", "more general", "partly", "absent", "own rule only", "outside"]
    def line(name, numbers):
        found = [table[i][0] for i in numbers]
        c = collections.Counter(map(rating, found))
        u, g, a, x = shares(found)
        read = sum(i in READ for i in numbers)
        print(f"| {name} | {len(numbers)} | {read} | " + " | ".join(str(c[n]) for n in names)
              + f" | {u:.0f} | {g:.0f} | {a:.0f} | {x:.0f} |")
    head = "| Area | Entries | Read | " + " | ".join(names) + " | U% | G% | A% | X% |"
    print(head)
    for name in AREAS:
        line(name, [i for i, e in enumerate(entries) if area_of(e) == name])
    line("all", list(table))
    first = {i for i, e in enumerate(entries)
             if i in {0, 2, 7, 9, 10, 13, 14, 16, 20, 21, 55, 56, 58, 64, 65, 66, 67, 105, 106, 116, 118}}
    line("all but the first pipeline", [i for i in table if i not in first])
    line("those read in the source", READ)
    print("\nCandidates\n" + head)
    for name, numbers in CANDIDATES.items():
        line(name, numbers)

    print("\nBlocks: status, entries, entries that lack nothing else")
    lacking = {i: {b for b, s in f.items() if s in "AX"} for i, (f, _) in table.items()}
    for b, (s, text) in BLOCKS.items():
        uses = [i for i, (f, _) in table.items() if b in f]
        areas = {area_of(entries[i]) for i in uses}
        only = sum(lacking[i] == {b} for i in uses)
        print(f"{b:4}{s} {len(uses):4} {only:4} in {len(areas):2} areas  {text}")
    have, order = set(), []
    absent = [b for b, (s, _) in BLOCKS.items() if s == "A"]
    done = lambda h: sum(l <= h for l in lacking.values())
    from itertools import combinations
    print("\nbest five together:", max(combinations(absent, 5), key=lambda h: done(set(h))))
    while len(order) < len(absent):
        best = max((b for b in absent if b not in have), key=lambda b: done(have | {b}))
        have.add(best); order.append((best, done(have)))
    five = {"GM", "KJ", "BE", "MO", "GR"}
    print("five, with overlaps in place of all geometry:",
          sum(l <= five and i not in BEYOND_OVERLAP for i, l in lacking.items()))
    narrow = {i: l | ({"shape"} if i in BEYOND_OVERLAP else set()) for i, l in lacking.items()}
    print("best five then:", max((sum(l <= set(h) for l in narrow.values()), h) for h in combinations(absent, 5)))
    print("without any:", done(set()), "greedy:", order)
    gee = [i for i, e in enumerate(entries) if {s["kind"] for s in e["sites"]} == {"gee"}]
    outside = [i for i in table if rating(table[i][0]) == "outside"]
    print("only Earth Engine code:", len(gee), "outside:", len(outside), "both:", len(set(gee) & set(outside)))
    for b in ("ML", "IM", "XF"):
        print(b, sum(b in f for f, _ in table.values()))
    label = sum("missing-values" in e["patterns"] for e in entries)
    print("missing-value label:", label, "| read:", len(READ), "without label but with a rule:", len(NO_LABEL),
          "of", sum("missing-values" not in entries[i]["patterns"] for i in READ), "without label")
    print("own rule:", sum(own for _, own in table.values()))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""The 13 examples of section 4 of the rule, the points of section 5 and the ends of all ranges, through the
program. The numbers stand here as they stand in the rule. edges.ml proves some of them."""
import os, tempfile
from test import M, run, write_run, write_archive

F = 34722222
tmp = tempfile.TemporaryDirectory()
A, B = os.path.join(tmp.name, "input"), os.path.join(tmp.name, "runoff")
done = 0

def grids(size=1, at=(), values=(), centre=((0,),), touched=((0,),), share=None):
    return dict(size=size, at=list(at), values=[list(v) for v in values], centre=[list(v) for v in centre], touched=[list(v) for v in touched], share=share or [[1] * len(v) for v in touched])

def given(**change):
    """One watershed, cell and pixel from 1 July 2019, with rain and runoff of 0 and no ET."""
    years = change.pop("years", 1); year = change.get("year", 2019)
    import datetime
    days = (datetime.date(year + years, 7, 1) - datetime.date(year, 7, 1)).days if 1 <= years <= 60 else 365 * years
    i = dict(year=2019, month=7, day=1, days=days, cells=1, sheds=1, need=24, start=0, strict=0, gaps=0, low=1, gap=0, weight=0, each=0, part=5000, n=5, hours=[], rates=[], id=[1], cell=[1],
        daily=grids(), monthly=grids(), covered=[1], known=[10000], first=[], last=[], runoff=[[0]] * days, **{"yield": [20000000]})
    i.update(change)
    return i

def out(i): write_run(A, B, i); return run(A, B)
def same(what, got, want):
    global done
    if got != want: raise SystemExit(f"{what}: {got} and not {want}")
    done += 1
def et(what, want, last=14, **change): same(what, out(given(first=[change.pop("since", 0)], last=[last], **change))["period_et", "1"], want)
def hourly(rate, hours): hours = list(hours); return dict(hours=hours, rates=[[rate(h)] for h in hours])

# 1 to 3: rain
def rain(what, d, want, **change): same(what, out(given(**change))["cell_rain", "1"][:len(want)], want)
rain("1", 0, [24000], **hourly(lambda h: 1000, range(24))); rain("1 dry", 0, [0], **hourly(lambda h: 0, range(24)))
lost = hourly(lambda h: 1000, [h for h in range(24) if h != 5])
rain("2", 0, [M], **lost); rain("2 need 20", 0, [24000], need=20, **lost); rain("2 need 23", 0, [24000], need=23, **lost)
two = hourly(lambda h: 1000 if h < 24 else 5000, range(48))
rain("3", 0, [24000, 120000], **two); rain("3 begin 3", 0, [36000, M], start=3, **two)

# 4: archives
def archive(what, answer, **change):
    a = dict(strict=0, marked=0, west=0, north=20, dx=10, dy=10, nx=3, ny=2, area_west=0, area_south=0, area_east=30, area_north=20, have=[1, 2], want=[1, 2], rain=[[1] * 6, [0] * 6])
    a.update(change); write_archive(A, a); same(what, list(run(A)), [(answer, "0")])
wet = [[1] * 6, [5, M, 0, 0, 0, 0]]
archive("4 dry", "archive_dry"); archive("4 marked", "archive_usable", marked=1); archive("4 one day", "archive_days", marked=1, have=[1], rain=[[1] * 6])
archive("4 wet", "archive_usable", rain=wet); archive("4 strict", "archive_gap", rain=wet, strict=1); archive("4 area", "archive_area", rain=wet, area_west=-1)
for side, at in dict(area_south=-1, area_east=31, area_north=21).items(): archive(side, "archive_area", rain=wet, **{side: at})
archive("nothing wanted", "archive_days", have=[], want=[], rain=[])
archive("5.6 twice", "archive_usable", have=[1, 1], want=[1, 1], rain=wet); archive("5.6 order", "archive_days", have=[2, 1], rain=wet)
archive("5.7", "refused_archive", have=[], rain=[[-1] * 6]); archive("5.7 value", "refused_archive", have=[3, 4], rain=[[-1] * 6, [0] * 6])
for v in (-1, 10**7 + 1): archive("5.5 value", "refused_archive", marked=1, rain=[[v] * 6] * 2)
archive("5.5 value", "archive_usable", rain=[[10**7] * 6] * 2)
for k, low, high in [("strict", 0, 1), ("marked", 0, 1), ("dx", 1, 10**9), ("dy", 1, 10**9)] + [(k, -2 * 10**9, 2 * 10**9) for k in ("west", "north")]:
    for v in (low, high): write_archive(A, dict(strict=0, marked=1, west=0, north=0, dx=1, dy=1, nx=1, ny=1, area_west=0, area_south=0, area_east=0, area_north=0, have=[1], want=[1], rain=[[1]], **{}) | {k: v}); same(k, "refused_archive" not in dict(run(A)), True)
    for v in (low - 1, high + 1): archive(k, "refused_archive", **{k: v})
for k in ("nx", "ny"):
    archive(k, "refused_archive", **{k: 0}); archive(k, "refused_archive", **{k: 10**6 + 1})
one = dict(marked=1, nx=1, ny=1, area_south=10, area_east=10)
archive("20,000 days", "archive_usable", have=list(range(20000)), want=list(range(20000)), rain=[[0]] * 20000, **one)
archive("20,001 days", "refused_archive", have=list(range(20001)), want=list(range(20001)), rain=[[0]] * 20001, **one)
archive("5.5 west above east", "refused_archive", area_west=30, area_east=29); archive("5.5 south above north", "refused_archive", area_south=20, area_north=19)
archive("5.5 a point", "archive_usable", rain=wet, area_west=30, area_east=30, area_south=20, area_north=20)

# 5: mean of a day, with rain of 10,000 in cell 1, none in 2, 20,001 in 3, 0 in 4 and 99 in 5
def cells(v): return dict(cells=5, hours=list(range(24)), rates=[[(a // 24 + (h < a % 24)) if a != M else M for a in v] for h in range(24)])
five = given(sheds=4, id=[1, 1, 1, 2, 0, 3], cell=[1, 2, 3, 4, 5, 2], covered=[1] * 4, known=[10000] * 4, **cells([10000, M, 20001, 0, 99]))
five["yield"] = [1] * 4; five["runoff"] = [[10000, M, 20001, 0, 99, M]] + [[0] * 6] * 365
empty = [[]] * 4; five["daily"] = five["monthly"] = grids(centre=empty, touched=empty)
got = out(five); same("5 rain", got["day_rain", "0"], [15001, 0, M, M]); same("5 runoff", got["day_runoff", "0"], [15001, 0, M, M])
got = out(five | dict(gaps=1)); same("5 gaps", got["day_rain", "0"], [10000, 0, 0, M]); same("5 gaps, runoff", got["day_runoff", "0"], [15001, 0, M, M])

# 6 to 10: ET
july = lambda v: dict(monthly=grids(at=[0], values=[[v]]))
et("6", [42000], **july(F)); both = dict(monthly=grids(at=[0, 1], values=[[F], [2 * F]]))
et("6 from 29 July", [75000], since=28, last=42, **both)
et("7", [0], **july(-5)); et("7 low", [M], low=0, **july(-5)); daily = lambda v, n=14: dict(daily=grids(at=range(n), values=[[x] for x in v]))
et("7 daily", [M], **daily([-5] * 14)); et("8", [30000], **daily([M] * 4 + [F] * 10)); et("8 gap", [M], gap=1, **daily([M] * 4 + [F] * 10))
et("9", [54000], **daily([F] * 10, 10), **july(2 * F)); et("9 no July", [M], **daily([F] * 10, 10))
def zone(centre, touched, share=None): return dict(monthly=grids(size=3, at=[0], values=[[F, 2 * F, M]], centre=[centre], touched=[touched], share=share))
et("10", [42000], **zone([0], [0, 1])); et("10 no centre", [63000], **zone([], [0, 1])); et("10 weight", [46200], weight=1, **zone([], [0, 1], [[900000, 100000]]))
et("10 weight not used", [63000], **zone([], [0, 1], [[900000, 100000]])); et("10 centre M", [42000], **zone([2], [0, 2])); et("10 all M", [M], **zone([2], [2]))

# 11 to 13: one year
def year(p, q, e=None, **change):
    """Rain of [p] in the first hours, runoff of [q] on day 0, and ET by daily grids of the values [e], or none."""
    r = [[q]] + [[0]] * 365
    rates = []
    while len(rates) < 24 * 366: rates.append(min(400000, p)); p -= rates[-1]
    h = dict(hours=list(range(24 * 366)), rates=[[a] for a in rates])
    d = dict(daily=grids(at=range(len(e)), values=[[a] for a in e])) if e is not None else dict(monthly=grids(at=range(12), values=[[0]] * 12))
    i = given(**(h | d | change)); i["runoff"] = r
    if "runoff" in change: i["runoff"] = change["runoff"]
    return out(i)
def last(got): return [got["year_change", "2019"][0], got["well_depth", "2019"][0]]
# 732,776 = R(86,400 S / 10^9) for S = 8,481,203,704
s = 8481203704; days = [s // 366 + (d < s % 366) for d in range(366)]
got = year(937060, 112350, days)
same("11", [got[k, "2019"] for k in ("year_rain", "year_runoff", "year_et", "year_change", "well_depth")], [[937060], [112350], [732776], [91934], [4596700]])
same("11 no Q", last(year(937060, 0, days, runoff=[[M]] + [[0]] * 365)), [M, M])
same("11 below", last(year(0, 91934)), [-91934, -4596700]); same("11 known", last(year(91934, 0, known=[4999])), [91934, M]); same("11 known", last(year(91934, 0, known=[5000])), [91934, 4596700])
same("11 yield 0", last(year(91934, 0, **{"yield": [0]})), [91934, M]); same("11 change 0", last(year(0, 0)), [0, 0])
for change, y, want in [(1, 666666667, 1), (1, 400000000, 3), (-1, 400000000, -2), (-1000, 1, M), (10000, 1000, 10**10), (10001, 1000, M), (-10000, 1000, -10**10), (-10001, 1000, M)]:
    same("13 and 5.1", last(year(max(change, 0), max(-change, 0), **{"yield": [y]})), [change, want])

# 12: the depths are those of runoff or rain with yield 1: 1,000,000,000 x change / yield
depths = [4596700, -2326450, -5352750, 7507500, 10318200, -10526750, M]
def seven(n, depths):
    import datetime
    Y = len(depths); start = [(datetime.date(2017 + y, 7, 1) - datetime.date(2017, 7, 1)).days for y in range(Y + 1)]
    rates, runoff = [0] * (24 * start[-1]), [[0] for _ in range(start[-1])]
    for y, v in enumerate(depths):
        if v == M: runoff[start[y]][0] = M
        for k in range(24 * 60):
            if v != M and v > 0: rates[24 * start[y] + k] = min(400000, v); v -= min(400000, v)
        for k in range(300):
            if v != M and v < 0: a = min(10**7, -v); runoff[start[y] + k][0] = a; v += a
    i = given(year=2017, years=Y, n=n, hours=list(range(len(rates))), rates=[[v] for v in rates], monthly=grids(at=range(12 * Y), values=[[0]] * (12 * Y)), **{"yield": [10**9]})
    i["runoff"] = runoff
    return out(i)
got = seven(5, depths)
same("12 depths", [got["well_depth", str(2017 + y)][0] for y in range(7)], depths)
same("12", {k[1]: v[0] for k, v in got.items() if k[0] == "net_change"}, {"2017": 14743200, "2018": -380250, "2019": M})
same("12 n 7", [k[1] for k in seven(7, depths) if k[0] == "net_change"], ["2017"]); same("12 n 8", [k for k in seven(8, depths) if k[0] == "net_change"], [])

# 5.2: the limit of P and Q, with ET missing
def limit(p, q): return list(year(p, q, []))[0]
same("5.2 P", limit(10**8, 0)[0], "cell_rain"); same("5.2 P", limit(10**8 + 1, 0), ("refused_rain_of_year", "2019"))
i = given(); i["runoff"] = [[10**7]] * 10 + [[0]] * 356; same("5.2 Q", out(i)["year_runoff", "2019"], [10**8]); i["runoff"][20] = [1]
same("5.2 Q", list(out(i)), [("refused_runoff_of_year", "2019"), ("of_watershed", "1")])

# 5.3: grids outside the years, and a kind without a grid
et("5.3", [42000], monthly=grids(at=[-1, 0, 12, 10**9], values=[[7], [F], [8], [9]]), daily=grids(size=10**6, at=[-1, 366], values=[[0] * 10**6] * 2))

# All ranges, at both ends and just beyond.
def ends(what, low, high, make, name="refused_input"):
    for v in (low, high): same(f"{what} {v}", name in {k[0] for k in out(make(v))}, False)
    for v in (low - 1, high + 1): same(f"{what} {v}", name in {k[0] for k in out(make(v))}, True)
one = lambda k: lambda v: given(**{k: v})
for k, low, high in [("need", 1, 24), ("start", -23, 23), ("part", 0, 10000), ("n", 1, 20), ("year", 1900, 2100)] + [(k, 0, 1) for k in ("strict", "gaps", "low", "gap", "weight", "each")]: ends(k, low, high, one(k))
for k in ("month", "day"):
    v = given()[k]
    for x in (v - 1, v + 1): same(k, list(out(given(**{k: x})))[0][0], "refused_input")
for k in (-1, 1): same("days", list(out(given(days=366 + k)))[0][0], "refused_input")
ends("years", 1, 40, lambda y: given(years=y) if y else given(days=0, runoff=[]))
ends("rate", 0, 400000, lambda v: given(hours=[0], rates=[[v]])); ends("yield", 0, 10**9, lambda v: given(**{"yield": [v]})); ends("known", 0, 10000, lambda v: given(known=[v])); ends("covered", 0, 1, lambda v: given(covered=[v]))
ends("id", 0, 1, lambda v: given(id=[v])); ends("cell", 0, 1, lambda v: given(cell=[v])); ends("runoff", 0, 10**7, lambda v: given(runoff=[[v]] + [[0]] * 365), "refused_runoff_of_day")
for kind in ("daily", "monthly"):
    ends(kind, -2 * 10**8, 2 * 10**8, lambda v: given(**{kind: grids(at=[0], values=[[v]])})); ends(kind + " size", 1, 10**6, lambda v: given(**{kind: grids(size=v, centre=[[]], touched=[[]])}))
    ends("share", 1, 10**6, lambda v: given(**{kind: grids(share=[[v]])})); ends("cell of a zone", 0, 4, lambda v: given(**{kind: grids(size=5, centre=[[]], touched=[[v]])}))
    for a, b, bad in [(500000, 500000, False), (500000, 500001, True)]: same("sum of shares", ("refused_input", "0") in out(given(**{kind: grids(size=2, touched=[[0, 1]], share=[[a, b]])})), bad)
    for g in (grids(size=2, centre=[[1]], touched=[[0]]), grids(touched=[[0, 0]]), grids(at=[3, 3], values=[[0], [0]]), grids(at=[3], values=[]), grids(centre=[[0, 0]]), grids(at=[1], values=[[0, 0]])): same("grids", list(out(given(**{kind: g}))), [("refused_input", "0")])
ends("cells", 1, 10**6, lambda v: given(cells=v, cell=[0]))
ends("period", 1, 366, lambda v: given(first=[0], last=[v])); ends("period", 0, 365, lambda v: given(first=[v], last=[366]))
same("hour twice", list(out(given(hours=[3, 3], rates=[[0], [0]]))), [("refused_input", "0")]); same("hours far away", ("cell_rain", "1") in out(given(hours=[-10**18, 10**18], rates=[[0], [0]])), True)
# The runoff file.
i = given(); i["runoff"] = i["runoff"][:-1]; same("short", list(out(i)), [("runoff_file_ends_at_day", "365")]); i["runoff"] = [[0]] * 367; same("long", list(out(i)), [("runoff_file_goes_on_after_day", "366")])
two = dict(id=[1, 0], cell=[1, 1], runoff=[[0, 0]] * 366)
for ids, want in [([1, 0], None), ([0, 1], 1), ([1, 1], 2), ([1, -2**31], 2), ([], 1), ([1], 2)]:
    i = given(ids=ids, **two)
    if len(ids) < 2: i["runoff"] = []
    same(f"ids {ids}", list(out(i))[0], ("runoff_file_of_other_pixels", str(want)) if want else ("cell_rain", "1"))
same("only ids", list(out(given(runoff=[]))), [("runoff_file_ends_at_day", "0")])
same("half a day", list(out(given(id=[1, 0], cell=[1, 1], runoff=[[0, 0]] * 365 + [[0]]))), [("runoff_file_ends_at_day", "365")])
same("range before end", list(out(given(runoff=[[0]] * 5 + [[-7]]))), [("refused_runoff_of_day", "5")])
same("input before ids", list(out(given(need=0, ids=[0]))), [("refused_input", "0")])
none = given(id=[], cell=[], runoff=[]); same("no pixels", out(none)["day_runoff", "365"], [M]); same("no pixels, long", list(out(none | dict(runoff=[[0]]))), [("runoff_file_goes_on_after_day", "366")])
print(done, "examples are right")

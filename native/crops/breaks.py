"""Deliberate mistakes in the crops stage."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent.parent))
from breaks_of import run

run('crops', {
 'leaves out crops of another season': ('kernel', 'y.kharif + y.other + y.double + y.triple', 'y.kharif + y.double + y.triple'),
 'counts another season as kharif': ('kernel', '  y.kharif + y.double + y.triple\n', '  y.other + y.double + y.triple\n'),
 'counts two crops once': ('kernel', '2 * y.double', 'y.double'),
 'counts three crops as two': ('kernel', '3 * y.triple', '2 * y.triple'),
 'counts only kharif crops in the intensity': ('kernel', 'per_sown = share c s', 'per_sown = share (kharif_of y) s'),
 'divides the share by the area of the year': ('kernel', 'share = share s m', 'share = share s s'),
 'swaps two figures': ('kernel', 'sown_area = s; kharif_area = kharif_of y', 'sown_area = kharif_of y; kharif_area = s'),
 'rounds up': ('kernel', 'let q = Int.Refined.div (part * 10_000) of_ in', 'let q = Int.Refined.div (part * 10_000) of_ + 1 in'),
 'gives a share in percent': ('kernel', 'Int.Refined.div (part * 10_000) of_ in', 'Int.Refined.div (part * 100) of_ in'),
 'gives 0 for the share of nothing': ('kernel', '    -1\n  end\n\nlet rec (largest', '    0\n  end\n\nlet rec (largest'),
 'gives 0 for a year without data': ('kernel', 'let f = { sown_area = -1;', 'let f = { sown_area = 0;'),
 'counts a year without data in the largest': ('kernel', 'if is_known allowed y && m < s', 'if m < s'),
 'takes the smallest area': ('kernel', 'm < s then s else m', 's < m then s else m'),
 'ignores the limit on missing data': ('kernel', 'y.gap <= allowed && y.gap < y.zone', 'y.gap < y.zone'),
 'takes a year without any map as known': ('kernel', 'y.gap <= allowed && y.gap < y.zone', 'y.gap <= allowed'),
 'leaves out the first year': ('kernel', 'let all = f :: fs in', 'let all = fs in'),
 'allows an area too large for the product': ('kernel', 'a <= 300_000_000_000_000}', 'a <= 3_000_000_000_000_000}'),
 'claims at most two crops a year': ('laws', 'q <= 30_000}', 'q <= 20_000}'),
 'claims that a share stays under 90%': ('laws', '-1 <= q && q <= 10_000}', '-1 <= q && q <= 9_000}'),
})

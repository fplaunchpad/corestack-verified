"""Laws that say less, by another way than emptied_laws.py: a weaker result, a stronger condition, or a word of the condition that can never hold. weak.py COPY [NUMBER ...]"""
import changes as c
from changes import *
law = 'law'
L = {
 101: (law, 'without_gap (whole): the usual side as <=', [(PL, '''{u : unit | part_area maps ground j (Sown k) = land_of maps ground k 8 + land_of maps ground k 10 + land_of maps ground k 11 && land_of maps ground k 14 = 0
      && part_area maps ground j Common = inside maps ground k}''', '''{u : unit | part_area maps ground j (Sown k) = land_of maps ground k 8 + land_of maps ground k 10 + land_of maps ground k 11 && land_of maps ground k 14 = 0
      && part_area maps ground j Common <= inside maps ground k}''', 1)], [W]),
 102: (law, 'as_in_join: only for seasons of the eight years', [(PL, 'let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < Iarray.length maps})', 'let (as_in_join @ total) (areas : int iarray) (maps : maps) (ground : Zone.areas) (j : {j : int | 0 <= j && j < 8 && j < Iarray.length maps})', 1)], [W]),
 103: (law, 'missing_together: the usual area may be missing alone', [(SM, '&& (usual_area s cm2 j = -1) = (a.common = 0)', '&& (not (a.common = 0) || usual_area s cm2 j = -1)', 1)], [SW]),
 104: (law, 'compared_figure: the usual area as <=', [(SF, '&& z.usual = (if a.common = 0 then -1 else sown 0', '&& z.usual <= (if a.common = 0 then -1 else sown 0', 1)], [SW]),
 105: (law, 'in_order (completions): without the common land in all land', [(CP, '{u : unit | 0 <= sown i j && sown i j <= part_area i Common && part_area i Common <= part_area i All}', '{u : unit | 0 <= sown i j && sown i j <= part_area i Common}', 1)], [CO]),
 106: (law, 'season_figure (source_facts), without a pin, is empty', [(SF, '&& z.sown = sown_area s cm2 j && z.usual = usual_area s cm2 j && 8 <= years_of i.covers}', '&& z.sown = sown_area s cm2 j}', 1)], [SW]),
 107: (law, 'drought_levels (source_meaning), without a pin, says nothing of the sown land', [(SG, '''&& (Drought_spec.sown_level sown usual = 2) = (4 * sown <= 3 * usual)
      && (1 <= Drought_spec.sown_level sown usual) = (4 * sown <= 3 * usual || 20 * sown < 17 * usual)}''', '}', 1)], [SW]),
 108: (law, 'land_limits (season_meaning), without a pin: the level 1 is not said', [(EM, '&& (1 <= m) = (0 <= sown && 0 < usual && Bigint.( < ) a (Bigint.mul 85Z (Bigint.of_int usual))) && 0 <= m', '&& 0 <= m', 1)], [SE]),
 109: (law, 'alike, the condition of without_gap, as_in_join and kharif_agrees, never holds', [(PL, '(code_at maps j r c = 15 && code_at maps k r c = 15) || (has_data', 'false && (code_at maps j r c = 15 && code_at maps k r c = 15) || false && (has_data', 1)], [W]),
 110: (law, 'same_crops, the condition of only_common_counts, never holds', [(CP, 'is_common i r k = is_common h r k && (not (is_common i r k)', 'false && is_common i r k = is_common h r k && (not (is_common i r k)', 1)], [CO]),
 111: (law, 'has_no_gap, the condition of no_gap_says, never holds', [(CP, 'let[@def] has_no_gap (i : input) (r : int) (k : int) = value_at i i.season r k < 0 || is_common i r k', 'let[@def] has_no_gap (i : input) (r : int) (k : int) = false && (value_at i i.season r k < 0 || is_common i r k)', 1)], [CO]),
 112: (law, 'is_place, the condition of no_common_says, never holds', [(CP, 'is_place (i : input) (r : int) (k : int) = 0 <= r', 'is_place (i : input) (r : int) (k : int) = false && 0 <= r', 1)], [CO]),
}
c.C.update(L)
if __name__ == '__main__':
    copy = pathlib.Path(sys.argv[1]).resolve(); todo = [int(a) for a in sys.argv[2:]] or list(L)
    with ThreadPoolExecutor(2) as pool:
        for n, r, how in pool.map(lambda n: one(copy, n, pathlib.Path(os.environ.get('WORK', copy.parent/'mut'))), todo):
            print(n, L[n][1], '|', r, '|', ' '.join(how.split())[:400], flush=True); shutil.rmtree(pathlib.Path(os.environ.get('WORK', copy.parent/'mut'))/str(n)/'native', ignore_errors=True)

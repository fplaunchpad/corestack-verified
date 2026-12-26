"""Deliberate mistakes in the drought stage."""
import pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).parent.parent))
from breaks_of import run

run('drought', {
 'dry at half the normal': ('kernel', '2 * r < n', '2 * r <= n'),
 'a missing week is dry': ('kernel', '  0 <= r && 0 <= n && 2 * r < n', '  0 <= n && 2 * r < n'),
 'dry spell of three weeks': ('kernel', '\n   && is_dry rain normal (w + 3))', ')'),
 'scanty at 50% less': ('kernel', '5 * r <= 2 * n', '2 * r <= n'),
 'scanty without the limit itself': ('kernel', '5 * r <= 2 * n', '5 * r < 2 * n'),
 'scanty with a normal of 0': ('kernel', '0 <= r && 0 < n &&', '0 <= r && 0 <= n &&'),
 'sums three weeks': ('kernel', 'else a + b + c + d', 'else a + b + c'),
 'sums over a missing week': ('kernel', 'if a < 0 || b < 0 || c < 0 || d < 0 then', 'if a < 0 || b < 0 || c < 0 then'),
 'a missing SPI triggers': ('kernel', '(-1_000_000 < x && x < -1_500)', '(x < -1_500)'),
 'SPI of -1.5 triggers': ('kernel', 'x < -1_500)', 'x <= -1_500)'),
 'VCI of 40 is severe': ('kernel', 'x < 4_000 then 2', 'x <= 4_000 then 2'),
 'MAI of 50 is moderate': ('kernel', 'x <= 5_000 then 2', 'x < 5_000 then 2'),
 'a missing VCI is severe': ('kernel', 'if x < 0 then 0 else if x < 4_000', 'if x < 4_000'),
 'sown land of 75% is moderate': ('kernel', '4 * sown <= 3 * usual', '4 * sown < 3 * usual'),
 'sown land of 85% is moderate': ('kernel', '20 * sown < 17 * usual', '20 * sown <= 17 * usual'),
 'severe needs all three': ('kernel', 'if 2 <= how_many 2 a b c &&', 'if 3 <= how_many 2 a b c &&'),
 'moderate with one': ('kernel', 'else if 2 <= affected', 'else if 1 <= affected'),
 'ignores the onset': ('kernel', 'let t = x.onset <= w && triggered', 'let t = triggered'),
 'ignores a season without onset': ('kernel', '  if x.onset < 0 then 0\n  else\n    let t', '  if false then 0\n  else\n    let t'),
 'label from three windows': ('kernel', 'worse (worse (worse (inside x n (w - 3)) (inside x n (w - 2)))', 'worse (worse (inside x n (w - 2))'),
 'label from a later window': ('kernel', '(inside x n (w - 1))) (inside x n w)', '(inside x n (w - 1))) (inside x n (w + 1))'),
 'takes the mildest window': ('kernel', '  if a < b then b else a', '  if a < b then a else b'),
 'window over the end of the season': ('kernel', '0 <= w && w <= n - 4 then', '0 <= w && w <= n - 3 then'),
 'leaves out the last window': ('kernel', '  if w + 3 < n then', '  if w + 4 < n then'),
 'calls three dry weeks a spell': ('kernel', 'if 4 <= l then l', 'if 3 <= l then l'),
 'a run goes on over a wet week': ('kernel', 'run_length x n 0 (w + 1))', 'run_length x n c (w + 1))'),
 'does not check the sown area': ('entry', '    && -1 <= sown && sown <= 100_000_000_000_000_000\n', ''),
 'does not check the usual area': ('entry', '    && -1 <= usual && usual <= 100_000_000_000_000_000\n', ''),
 'definition counts only moderate ones': ('spec', 'let[@def] one_if (b : bool) = if b then 1 else 0\n', 'let[@def] one_if (b : bool) = if b then 0 else 1\n'),
 'definition with the Earth Engine rule': ('spec', 'if 2 <= at_least 2 a b c && at_least 1 a b c = 3 then 3\n  else if 2 <= at_least 1 a b c then 2', 'if at_least 2 a b c = 3 then 3\n  else if 2 <= at_least 1 a b c - at_least 2 a b c then 2'),
}, ('spec', 'laws', 'kernel', 'entry'))

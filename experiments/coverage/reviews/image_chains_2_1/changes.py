"""changes.py COPY: 12 changes of the definition (which is the code) and 12 of the second statement, with the tools of breaks.py of the copy. Run build.sh there first."""
import sys, pathlib
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, str(pathlib.Path(sys.argv[1]).resolve() / 'native/image_chains_2'))
import breaks as B
s, m, c, q, ps, pm, ru = map(B.of, ('scene_spec', 'means_spec', 'chain_spec', 'question_spec', 'plain_scene', 'plain_month', 'rule_plain'))
D = {
 'D1 the day of has_day begins 1 ms later': s('has_day s.at (', 'has_day (s.at + 1Z) ('),
 'D2 each layer is the first one': s('(layer_of j l) (nothings', '(layer_of 0Z l) (nothings'),
 'D3 the lower right corner is the lower left': s('with_cell y.l2 1Z h.h2', 'with_cell y.l2 1Z h.h1'),
 'D4 B6 and B7 change places': s('b6 = s.n6; b7 = s.n7', 'b6 = s.n7; b7 = s.n6'),
 'D5 the 51st value of a window adds 1 more': m('adds = f.adds + v }', 'adds = f.adds + v + (if f.with_value = 50Z then 1Z else 0Z) }'),
 'D6 the number of scenes is that of those with a value': m('Some f.number :: Some f.with_value', 'Some f.with_value :: Some f.with_value'),
 'D7 the upper end of the time of weather is not looked at': m('last < w.given_at && moment_in w.given_at &&', 'last < w.given_at && 0Z <= w.given_at &&'),
 'D8 the numbers of the first scene are not looked at': m('(Range_spec.scenes_in (pixels_of c c.scenes))', '(match c.scenes with [] -> true | _ :: r -> Range_spec.scenes_in (pixels_of c r))'),
 'D9 the windows in the time of India': q('Word (Some c.how); Word (Some 0Z)', 'Word (Some c.how); Word (Some 330Z)'),
 'D10 no tree is allowed': m('if not (Range_spec.forests_in (forest_of trees)) then 18Z', 'if not ((match trees with [] -> true | _ -> false) || Range_spec.forests_in (forest_of trees)) then 18Z'),
 'D11 side -1 makes no question': c('(match take_weathers (c.side * c.side) n r with', '(match take_weathers (if c.side < 0Z then 0Z else c.side * c.side) n r with'),
 'D12 the corners are those of 1 ms later': s('(corners c s.at)', '(corners c (s.at + 1Z))'),
}
P = {
 'S1 each number of a corner has the weight 2': ps('{ heavy = 1Z; adds = total_days', '{ heavy = 2Z; adds = total_days'),
 'S2 a number that is never there counts': ps('(if m.known = 0Z then 0Z else 1Z)', '1Z'),
 'S3 right and upward change places in the weight': ps('(if is_upper then c.upward else 1_000_000_000Z - c.upward) * (if is_right then c.to_right else 1_000_000_000Z - c.to_right)', '(if is_right then c.upward else 1_000_000_000Z - c.upward) * (if is_upper then c.to_right else 1_000_000_000Z - c.to_right)'),
 'S4 feature 9 is one of the bands': ps('if 9Z <= n then', 'if 10Z <= n then'),
 'S5 divided by all scenes': pm('(Plain_range.amount_of trees * m)) r', '(Plain_range.amount_of trees * n)) r'),
 'S6 two weather images may have one time': pm('n.given_at <= w.given_at', 'n.given_at < w.given_at'),
 'S7 Tree before Place': pm("{ code = 17Z; holds_ = outside 0Z c.to_right 1_000_000_000Z || outside 0Z c.upward 1_000_000_000Z }; { code = 18Z; holds_ = odd_trees trees }", "{ code = 18Z; holds_ = odd_trees trees }; { code = 17Z; holds_ = outside 0Z c.to_right 1_000_000_000Z || outside 0Z c.upward 1_000_000_000Z }"),
 'S8 a window ends a day early': pm('-> window_right c trees from behind figure', '-> window_right c trees from (behind - 1Z) figure'),
 'S9 the leaves of a scene without a value count': pm('&& has_value c s then trees_add c s trees', 'then trees_add c s trees'),
 'S10 no question: any answer': ru('None -> alone a 2Z', 'None -> true'),
 'S11 no tree is allowed': pm('outside 1Z (Plain_range.amount_of l) 1_000Z', 'outside 0Z (Plain_range.amount_of l) 1_000Z'),
 'S12 the numbers of the day of 1 ms later are counted': ps('known_days time j k is_right is_upper r + (if in_day time w.given_at', 'known_days time j k is_right is_upper r + (if in_day (time + 1Z) w.given_at'),
}
work = [('D', n, x) for n, x in D.items()] + [('S', n, x) for n, x in P.items()]
for _, n, x in work: B.altered(n, x)
with ThreadPoolExecutor(2) as pool:
    for (_, n, _), (good, why) in zip(work, pool.map(lambda w: B.proof(*w), work)): print('refused ' if good else 'LOOK    ', n, '|', why, flush=True)

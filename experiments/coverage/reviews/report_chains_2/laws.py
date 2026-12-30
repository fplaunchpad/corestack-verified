"""laws.py COPY: puts each shared mistake in the second statement and compiles it with figure_laws.ml alone: do the laws for a reader see it?"""
import sys,pathlib,run_changes_lib as L
P={
'A1':[('spells_plain','marked = is_drought l (year_place p j) (number_at l 8Z)','marked = is_drought l (year_place p j) (if number_at l 11Z = 1Z then number_at l 8Z else number_at l 7Z)')],
'A2 A7 A16 (any mean of water)':[('fish_plain','let[@def] water_top (l : word list) (p : t) (season : t) : t = let','let[@def] water_top (l : word list) (p : t) (season : t) : t = 7Z + (let'),('fish_plain','in quotient_total l r (shared l r 1Z) 1Z','in quotient_total l r (shared l r 1Z) 1Z)')],
'A3':[('fish_plain','{ open_ = trend_reason l p; met = water_trend l p <> -1Z }','{ open_ = (if number_at l 5Z = 1Z then 0Z else trend_reason l p); met = trend_reason l p <> 0Z || water_trend l p <> -1Z }')],
'A4 A8 A12 (any mean spell)':[('spells_plain','met = number_at l 10Z * spells_years l p <= spells_sum l p','met = 20Z * number_at l 10Z * spells_years l p <= 20Z * spells_sum l p + spells_years l p')],
'A5':[('fish_plain','Figure (r, marked_area m, 1Z)','Figure (r, (if 100_000_000_000_000Z < marked_area m then 100_000_000_000_000Z else marked_area m), 1Z)')],
'A6':[('slopes_plain','let[@def] use_item (l : word list) (side : t) (k : t) : item = let n = number_at l 2Z in','let[@def] use_item (l : word list) (side : t) (k : t) : item = let n = (if 10Z < number_at l 2Z then 10Z else number_at l 2Z) in')],
'A9':[('fish_plain','Figure (fish_reason l p, flag (is_good l p), 1Z)','Figure ((if is_false (is_much l p 1Z) || is_false (is_much l p 2Z) || is_false (is_steady l p) then 0Z else fish_reason l p), flag (is_good l p), 1Z)')],
'A10':[('spells_plain','(or_else (weeks_gap l (year_place p j)) (why l p))','(or_else 0Z (why l p))')],
'A11':[('fish_plain','trend l (whole_water l p) 1Z (number_at l 6Z)','0Z - trend l (whole_water l p) 1Z (number_at l 6Z)')],
'A13':[('spells_plain','number_at l (q + 2Z) + number_at l q - number_at l 6Z','(if 100Z < number_at l (q + 2Z) + number_at l q then 100Z else number_at l (q + 2Z) + number_at l q) - number_at l 6Z')],
'A14':[('slopes_plain','(if is_second_in l side then share_gap l (q + 2Z) else 0Z)','(share_gap l (q + 2Z))')],
'A15':[('spells_plain','(no_answer_if (used_area m <= 0Z)), 1_000_000Z * marked_area m, used_area m)','0Z, 1_000_000Z * marked_area m, (if used_area m = 0Z then 1Z else used_area m))')],
'A17':[('spells_plain','met = number_at l 9Z <= marked_area','met = (if number_at l 3Z < number_at l 9Z then number_at l 3Z else number_at l 9Z) <= marked_area')],
'A19':[('fish_plain','Figure (r, marked_area m, 1Z)','Figure (or_else r (no_answer_if (used_area m <= 0Z)), marked_area m, 1Z)')],
'A20':[('spells_plain',':: Number (used_parts (droughts l p))\n','\n    :: Number (1Z + used_parts (droughts l p))\n')],
}
for n,ch in P.items():
    d,again,_=L.prep('law '+n,ch); r=L.comp(d,[x for x in again if x.endswith('_plain') or x=='figure_laws']); print(n,'\n   ',r or 'the laws accept it',flush=True); L.shutil.rmtree(d)

"""Changes of `pet of a month`, version 2, made everywhere alike: definition, second statement and their words in build.sh."""
CHANGES = []
D, P, W = 'pet_spec.ml', 'pet_plain.ml', 'words.ml'
def q(s):
    for a in ('of_mean', 'by_days', 'shots', 'least', 'lo', 'hi'): s = s.replace('c.' + a, 'c.Pet_asked.' + a)
    return s.replace('many_shots', 'Pet_asked.many_shots').replace('odd_limits', 'Pet_plain.odd_limits').replace('limits_in', 'Pet_spec.limits_in').replace('Month_plain.odd', 'odd')
def alike(n, what, d, p):
    CHANGES.append(dict(n=n, what=what, go=True, edits=[(D, *x) for x in d] + [(P, *x) for x in p] + [(W, q(a), q(b)) for a, b in d + p]))
OV, OP = "else if c.by_days then days else 8Z * n", "else if c.by_days then all else 8Z * n"
alike('p1', 'mean by days: the divisor is at most 366 days', [(OV, "else if c.by_days then (if 366Z < days then 366Z else days) else 8Z * n")], [(OP, "else if c.by_days then (if 366Z < all then 366Z else all) else 8Z * n")])
alike('p2', 'mean by start: the divisor is that of at most 400 images', [(OV, "else if c.by_days then days else 8Z * (if 400Z < n then 400Z else n)")], [(OP, "else if c.by_days then all else 8Z * (if 400Z < n then 400Z else n)")])
E = "(match c.shots with [] -> false | _ :: _ -> true)"
alike('p3', 'lo above hi is fine without an image', [("&& c.lo <= c.hi", f"&& (c.lo <= c.hi || not {E})")], [("|| c.hi < c.lo", f"|| (c.hi < c.lo && {E})")])
alike('p4', 'Image is not asked for more than 500 images', [("if not (Month_spec.sums_fine (all_days c.shots)) then 16Z", "if not (Month_spec.sums_fine (all_days c.shots) || 500Z < many_shots c.shots) then 16Z")], [("holds_ = odd_days c.shots", "holds_ = odd_days c.shots && many_shots c.shots <= 500Z")])
CHANGES[-1]['edits'][2:] = [(W, "if not (Month_spec.sums_fine (Pet_spec.all_days c.Pet_asked.shots)) then 16Z", "if not (Month_spec.sums_fine (Pet_spec.all_days c.Pet_asked.shots) || 500Z < Pet_asked.many_shots c.Pet_asked.shots) then 16Z"), (W, "holds_ = Pet_plain.odd_days c.Pet_asked.shots", "holds_ = Pet_plain.odd_days c.Pet_asked.shots && Pet_asked.many_shots c.Pet_asked.shots <= 500Z")]
alike('p5', 'Block is not asked without an image', [("if not (block_in_grid c.block) then", f"if not (block_in_grid c.block) && {E} then")], [("holds_ = bad_block c.block", f"holds_ = bad_block c.block && {E}")])
CHANGES[-1]['edits'][2:] = [(W, a.replace('block_in_grid c.block', 'Pet_spec.block_in_grid c.Pet_asked.block').replace('bad_block c.block', 'Pet_plain.bad_block c.Pet_asked.block'), q(b.replace('block_in_grid c.block', 'Pet_spec.block_in_grid c.Pet_asked.block').replace('bad_block c.block', 'Pet_plain.bad_block c.Pet_asked.block'))) for _, a, b in CHANGES[-1]['edits'][:2]]
alike('p6', 'the least days are not looked at for a total', [("month_reason (by_number c) c.least f", "month_reason (if c.of_mean then by_number c else 0Z) c.least f")], [("c.by_days && all < c.least then 3Z", "c.by_days && c.of_mean && all < c.least then 3Z")])
CHANGES[-1]['edits'][2] = (W, "Month_spec.month_reason (Pet_spec.by_number c) c.Pet_asked.least f", "Month_spec.month_reason (if c.Pet_asked.of_mean then Pet_spec.by_number c else 0Z) c.Pet_asked.least f")

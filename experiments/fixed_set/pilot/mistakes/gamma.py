"""The mistakes of gamma; kinds 4, 8 and 10 have no place. Each entry: the depth from which it is planted, the file, the text, what stands there then, and how often the text is there (1).
The check of a certificate, gamma_spec.ml, is definition and code at once: ONCE. Its second statement is lean/Answer.lean. handover.ml has a definition, its laws and its code one after the other."""
ONCE = {1, 2, 5, 7, 9, 12}
G, H, A, S = 'gamma_spec.ml', 'handover.ml', 'lean/Answer.lean', 'lean/Same.lean'
M = {
 # one halving more, from 0 on
 1: [(1, G, 'if 0 < k then Bigint.mul 2Z (doubled m (k - 1)) else m', 'if 0 < k then Bigint.mul 2Z (doubled m (k - 1)) else if k = 0 then Bigint.mul 2Z m else m'),
     (3, A, 'let m := doubled m c.halvings.toNat;', 'let m := doubled m (c.halvings + 1).toNat;'),
     (3, S, 'Vox.doubled m k = Answer.doubled m k := by', 'Vox.doubled m k = Answer.doubled m (k + 1) := by'),
     (3, S, "  | succ n h => rw [Vox.doubled]; simp [Answer.doubled, h, show (0:ℤ) < n + 1 by omega]\n/-- Fewer", "  | succ n h =>\n    rw [Vox.doubled]; simp [h, show (0:ℤ) < n + 1 by omega]; simp [Answer.doubled]\n/-- Fewer"),
     (3, S, "Vox.doubled m k = Answer.doubled m k.toNat := by", "Vox.doubled m k = Answer.doubled m (k + 1).toNat := by"),
     (3, S, "obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h; simpa using doubled m n", "obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h; rw [doubled m n]; congr 1"),
     (3, S, "rw [Vox.doubled, Int.toNat_of_nonpos h.le]; simp [Answer.doubled, not_lt.2 h.le]", "rw [Vox.doubled, Int.toNat_of_nonpos (by omega)]; simp [Answer.doubled, not_lt.2 h.le, h.ne]")],
 # 13 for 12 in the shape from above
 2: [(1, G, '<= 12Z * l.low * a.high * a.high', '<= 13Z * l.low * a.high * a.high'), (3, A, '≤ 12 * l.1 * a.2 * a.2\n', '≤ 13 * l.1 * a.2 * a.2\n')],
 # rain of the window that is missing is 0
 3: [(1, H, 'let b = Gamma.bounds (totals_of x first cells s season) (fallen_of x first cells 4 s season) in', 'let now = fallen_of x first cells 4 s season in\n    let b = Gamma.bounds (totals_of x first cells s season) (if now < 0 then 0 else now) in'),
     (2, H, '  Gamma.bounds (totals x first cells s season) (fallen x first cells 4 s season)\n', '  let now : int = fallen x first cells 4 s season in Gamma.bounds (totals x first cells s season) (if now < 0 then 0 else now)\n'),
     (2, H, '    let b = Gamma.bounds (totals x first cells s season) (fallen x first cells 4 s season) in\n', '    let now = fallen x first cells 4 s season in let now = if now < 0 then 0 else now in let b = Gamma.bounds (totals x first cells s season) now in\n'),
     (2, H, 'bounded_def (totals x first cells s season) (fallen x first cells 4 s season) b;', 'bounded_def (totals x first cells s season) now b;'),
     (3, H, '  bounded p now b\n', '  bounded p (if now < 0 then 0 else now) b\n'),
     (3, H, '  let b = Gamma.bounds p now in\n', '  let b = Gamma.bounds p (if now < 0 then 0 else now) in\n'), (3, H, 'bounded_def p now b;', 'bounded_def p (if now < 0 then 0 else now) b;')],
 # the last year before is not in the product below the bar
 5: [(1, G, 'let[@def] rec bottoms (p : int list) (w : Bigint.t) =\n  match p with [] -> 1Z | v :: rest -> Bigint.mul (bottoms rest w) (if 0 < v then Bigint.mul w (Bigint.of_int v) else 1Z)',
            'let[@def] rec products (p : int list) (w : Bigint.t) =\n  match p with [] -> 1Z | v :: rest -> Bigint.mul (products rest w) (if 0 < v then Bigint.mul w (Bigint.of_int v) else 1Z)\nlet[@def] bottoms (p : int list) (w : Bigint.t) = match p with [] -> 1Z | _ :: rest -> products rest w'),
     (3, A, 'def bottoms (p : ℕ → ℤ) (w : ℤ) : ℕ → ℤ | 0 => 1 | n + 1 => bottoms p w n * if 0 < p n then w * p n else 1', 'def products (p : ℕ → ℤ) (w : ℤ) : ℕ → ℤ | 0 => 1 | n + 1 => products p w n * if 0 < p n then w * p n else 1\ndef bottoms (p : ℕ → ℤ) (w : ℤ) : ℕ → ℤ | 0 => 1 | n + 1 => products p w n'),
     (3, S, 'theorem bottoms (p : ℕ → ℤ) (w : ℤ) (n : ℕ) : Vox.bottoms (past p n) w = Answer.bottoms p w n := by\n  induction n with\n  | zero => simp [past, Vox.bottoms, Answer.bottoms]\n  | succ n h => simp [past, Vox.bottoms, Answer.bottoms, h]',
            'theorem products (p : ℕ → ℤ) (w : ℤ) (n : ℕ) : Vox.products (past p n) w = Answer.products p w n := by\n  induction n with\n  | zero => simp [past, Vox.products, Answer.products]\n  | succ n h => simp [past, Vox.products, Answer.products, h]\ntheorem bottoms (p : ℕ → ℤ) (w : ℤ) (n : ℕ) : Vox.bottoms (past p n) w = Answer.bottoms p w n := by\n  cases n with\n  | zero => simp [past, Vox.bottoms, Answer.bottoms]\n  | succ n => simp [past, Vox.bottoms, Answer.bottoms, products]')],
 # the past windows lie one week later; from week 49 on there is no later one
 6: [(1, H, 'if n = 0 then [] else fallen_of x first cells 4 s (n - 1) :: totals_of', 'if n = 0 then [] else fallen_of x first cells 4 (if s < 49 then s + 1 else s) (n - 1) :: totals_of'),
     (2, H, 'if 0 < n then fallen x first cells 4 s (n - 1) :: totals', 'if 0 < n then fallen x first cells 4 (if s < 49 then s + 1 else s) (n - 1) :: totals'),
     (3, H, 'rain_of_days x cells (n - 1 - k) (first + n - 1 -\n      k) s)', 'rain_of_days x cells (n - 1 - k) (first + n - 1 -\n      k) (if s < 49 then s + 1 else s))'),
     (3, H, '    fallen_def x first cells 4 s (n - 1); rain_of_days_def x cells (n - 1) (first + n - 1) s;', '    let late = if s < 49 then s + 1 else s in fallen_def x first cells 4 late (n - 1); rain_of_days_def x cells (n - 1) (first + n - 1) late;')],
 # low and high of the shape are exchanged in a step of S
 7: [(1, G, 'l * (a.high + i * one ()) <= one () * one () + y.low', 'l * (a.low + i * one ()) <= one () * one () + y.low'), (1, G, '<= h * (a.low +\n', '<= h * (a.high +\n'),
     (3, A, '.step l h next => l * (a.2 + i * D) ≤ D * D + y.1 * next.low && D * D + y.2 * next.high ≤ h * (a.1 + i * D)', '.step l h next => l * (a.1 + i * D) ≤ D * D + y.1 * next.low && D * D + y.2 * next.high ≤ h * (a.2 + i * D)')],
 # the logarithm of 2 is taken in 10^9, not in 10^10, from below
 9: [(1, G, '&& 10_000_000_000Z * one () * c.log.low <=', '&& 1_000_000_000Z * one () * c.log.low <='), (3, A, '&& 10 ^ 10 * D * c.log.1 ≤', '&& 10 ^ 9 * D * c.log.1 ≤')],
 # the past years go up to the season itself; there are at most 200 of them
 11: [(1, H, 'let b = Gamma.bounds (totals_of x first cells s season) (fallen_of', 'let b = Gamma.bounds (totals_of x first cells s (if season < 200 then season + 1 else season)) (fallen_of'),
      (2, H, '  Gamma.bounds (totals x first cells s season) (fallen x first cells 4 s season)\n', '  Gamma.bounds (totals x first cells s (if season < 200 then season + 1 else season)) (fallen x first cells 4 s season)\n'),
      (2, H, '    let b = Gamma.bounds (totals x first cells s season) (fallen x first cells 4 s season) in\n', '    let past = totals x first cells s (if season < 200 then season + 1 else season) in let b = Gamma.bounds past (fallen x first cells 4 s season) in\n'),
      (2, H, 'bounded_def (totals x first cells s season) (fallen x first cells 4 s season) b;', 'bounded_def past (fallen x first cells 4 s season) b;'),
      (3, H, '  bounded p now b\n', '  bounded (totals x first cells s (if season < 200 then season + 1 else season)) now b\n'),
      (3, H, '  let b = Gamma.bounds p now in\n', '  let past = totals x first cells s (if season < 200 then season + 1 else season) in let b = Gamma.bounds past now in\n'), (3, H, 'bounded_def p now b;', 'bounded_def past now b;')],
 # the rain of a year counts twice in the sum
 12: [(1, G, 'Bigint.add (total rest) (if 0 < v then Bigint.of_int v\n', 'Bigint.add (total rest) (if 0 < v then Bigint.mul 2Z (Bigint.of_int v)\n'),
      (3, A, '| n + 1 => total p n + if 0 < p n then p n else 0', '| n + 1 => total p n + if 0 < p n then 2 * p n else 0')],
}

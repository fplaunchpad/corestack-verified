import Real
/-! What check.py asks for, word for word. A theorem of the same name that says less does not fit here. `Vox` is
real_spec.ml, written in Lean by translate.py. The rule is written out: areas `a` are whole square centimetres, `A` is
`a / 10 ^ 8` hectares, and `y` is a latitude in billionths of a degree. -/
open Real
namespace Results
noncomputable section
def s (A : ℝ) : ℝ := 1 / (1 + exp (-50 * (A - 0.2)))
def small (A : ℝ) : ℝ := 126.84 * log (A + 0.05) + 383.57
def large (A : ℝ) : ℝ := 140 * log (A + 0.05) + 500
def f (A : ℝ) : ℝ := (1 - s A) * small A + s A * large A
/-- The nearest whole number, a half up. -/
def nearest (v : ℝ) : ℤ := ⌊v + 1 / 2⌋
def a : ℝ := 6378137000
def e2 : ℝ := 1 / 298.257223563 * (2 - 1 / 298.257223563)
def w (φ : ℝ) : ℝ := 1 - e2 * sin φ ^ 2
end

/-- The bounds lie [slack] / [unit_of] = 10^-12 mm on either side of what is worked out, for every area, and the three
numbers that are rounded lie between them. -/
example : (Vox.slack : ℝ) / Vox.unit_of = 1e-12 := Zone.slack_eq
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 →
    |((Vox.first n + Vox.second n : ℤ) : ℝ) / Vox.unit_of - 1000 * f (n / 10 ^ 8)| ≤ Vox.slack / Vox.unit_of := Zone.none_bounds
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 →
    |(Vox.second n : ℝ) / ((1000 * Vox.unit_of : ℤ) : ℝ) - s (n / 10 ^ 8) * large (n / 10 ^ 8)| ≤ Vox.slack / ((1000 * Vox.unit_of : ℤ) : ℝ) := Zone.metres_bounds
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 → ∀ m : ℤ,
    |((Vox.first n + 1000 * m * Vox.unit_of : ℤ) : ℝ) / Vox.unit_of - 1000 * ((1 - s (n / 10 ^ 8)) * small (n / 10 ^ 8) + m)| ≤ Vox.slack / Vox.unit_of := Zone.second_bounds

/-- With `sure` the radius is that of the rule. -/
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 → Vox.sure_none n → Vox.radius_none n = nearest (1000 * f (n / 10 ^ 8)) := Zone.none_right
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 → Vox.sure_second n →
    Vox.radius_second n = nearest (1000 * ((1 - s (n / 10 ^ 8)) * small (n / 10 ^ 8) + nearest (s (n / 10 ^ 8) * large (n / 10 ^ 8)))) := Zone.second_right
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 → Vox.sure_whole n → Vox.radius_whole n = 1000 * nearest (f (n / 10 ^ 8)) := Zone.whole_right

/-- Without it, it is one of the two whole numbers on either side. -/
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 → |(Vox.radius_none n : ℝ) - 1000 * f (n / 10 ^ 8)| ≤ 1 / 2 + 1e-12 := Zone.none_within
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 → |(Vox.radius_whole n : ℝ) / 1000 - f (n / 10 ^ 8)| ≤ 1 / 2 + 1e-15 := Zone.whole_within
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 → |(Vox.whole_metres n : ℝ) - s (n / 10 ^ 8) * large (n / 10 ^ 8)| ≤ 1 / 2 + 1e-15 ∧
    |(Vox.radius_second n : ℝ) - 1000 * ((1 - s (n / 10 ^ 8)) * small (n / 10 ^ 8) + Vox.whole_metres n)| ≤ 1 / 2 + 1e-12 := Zone.second_within

/-- A larger area never has a smaller radius, with or without `sure`. -/
example : ∀ {m n : ℤ}, 1 ≤ m → m ≤ n → n ≤ 10 ^ 15 → Vox.radius_none m ≤ Vox.radius_none n := Zone.none_grows
example : ∀ {m n : ℤ}, 1 ≤ m → m ≤ n → n ≤ 10 ^ 15 → Vox.radius_whole m ≤ Vox.radius_whole n := Zone.whole_grows
example : ∀ {n : ℤ}, 1 ≤ n → n ≤ 10 ^ 15 → (1 ≤ Vox.radius_none n ∧ Vox.radius_none n ≤ 3000000)
    ∧ (1 ≤ Vox.radius_second n ∧ Vox.radius_second n ≤ 3000000) ∧ 1 ≤ Vox.radius_whole n ∧ Vox.radius_whole n ≤ 3000000 := Zone.radius_range

/-- The area of the zone in hundredths of a hectare, and whether the zone is smaller than the body. -/
example : ∀ {r : ℤ}, Vox.sure_area r → Vox.zone_area r = nearest (π * r ^ 2 / 10 ^ 8) := Zone.area_right
example : ∀ {r n : ℤ}, 1 ≤ r → Vox.sure_beyond r n → (Vox.is_beyond r n ↔ π * r ^ 2 / 100 < n) := Zone.beyond_right

/-- The scales at every latitude up to 60 degrees. The bounds lie 10^-9 mm on either side. -/
example : ∀ {y r : ℤ}, |y| ≤ 60000000000 → Vox.is_root y r → Vox.sure_east y r →
    Vox.scale_east y r = nearest (π / 180 * a * cos (y / 10 ^ 9 * (π / 180)) / √(w (y / 10 ^ 9 * (π / 180)))) := Zone.east_right
example : ∀ {y r : ℤ}, |y| ≤ 60000000000 → Vox.is_root y r → Vox.sure_north y r →
    Vox.scale_north y r = nearest (π / 180 * a * (1 - e2) / (w (y / 10 ^ 9 * (π / 180)) * √(w (y / 10 ^ 9 * (π / 180))))) := Zone.north_right
example : ∀ {y r : ℤ}, |y| ≤ 60000000000 → Vox.is_root y r →
    |((1000000000 * Vox.east_above y : ℤ) : ℝ) / ((1000000000 * Vox.east_below r : ℤ) : ℝ)
      - π / 180 * a * cos (y / 10 ^ 9 * (π / 180)) / √(w (y / 10 ^ 9 * (π / 180)))| ≤ 1e-9 ∧
    |((1000000000 * Vox.north_above : ℤ) : ℝ) / ((1000000000 * Vox.north_below y r : ℤ) : ℝ)
      - π / 180 * a * (1 - e2) / (w (y / 10 ^ 9 * (π / 180)) * √(w (y / 10 ^ 9 * (π / 180))))| ≤ 1e-9 := Zone.scales_within
example : ∀ {y r t : ℤ}, Vox.is_root y r → Vox.is_root y t → r = t := Zone.one_root
end Results
#print axioms Zone.slack_eq
#print axioms Zone.none_bounds
#print axioms Zone.metres_bounds
#print axioms Zone.second_bounds
#print axioms Zone.none_right
#print axioms Zone.second_right
#print axioms Zone.whole_right
#print axioms Zone.none_within
#print axioms Zone.whole_within
#print axioms Zone.second_within
#print axioms Zone.none_grows
#print axioms Zone.whole_grows
#print axioms Zone.radius_range
#print axioms Zone.area_right
#print axioms Zone.beyond_right
#print axioms Zone.east_right
#print axioms Zone.north_right
#print axioms Zone.one_root
#print axioms Zone.scales_within

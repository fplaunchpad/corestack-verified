import Ground

/-! What the bounds of bounds_spec.ml say of the real numbers: of the lengths on the map EPSG:6933, of the tangents of half steps of a
slope, and of the limits of the classes. `Vox` has the definitions as translate.py writes them. -/
open Real
noncomputable section
namespace Forest
open Ground (flattening radius)
namespace Vox
export Ground.Vox (scale ten20 ten10 degree sine zone angle place wide_unit north_unit across_parts across_low across_high down_parts down_error down_low
  down_high wave_error rise run rise_low rise_high run_low run_high reaches misses
  middle rows_lie columns_lie row_is column_is row_sure column_sure rows_are columns_are rows_sure columns_sure slope_fits slope_is slope_sure)
end Vox
local notation "K" => (1208925819614629174706176 : ℝ)

/-! ## The projection, in the words of section 3 of the rule -/

/-- The equatorial radius in mm and the squared eccentricity of WGS 84. -/
def axis : ℝ := 1000 * radius
def e2 : ℝ := flattening * (2 - flattening)
/-- The scale at 30 degrees. -/
def shrink : ℝ := cos (π / 6) / √(1 - e2 * sin (π / 6) ^ 2)
/-- How far north of the equator the latitude `φ` is on the map, in mm. -/
def north (φ : ℝ) : ℝ := axis * (1 - e2) / (2 * shrink) * (sin φ / (1 - e2 * sin φ ^ 2) + artanh (√e2 * sin φ) / √e2)
/-- A position in units of which a degree has 10^15, as an angle. -/
def angle (v : ℤ) : ℝ := v / 10 ^ 15 * (π / 180)
/-- From the north side to the north side of row `n`, and from the west side to the west side of column `n`, in mm. -/
def down (y0 dy n : ℤ) : ℝ := north (angle y0) - north (angle (y0 - n * dy))
def across (dx n : ℤ) : ℝ := axis * shrink * angle (n * dx)

theorem e2_eq : e2 = Ground.ecc flattening := rfl
theorem shrink_eq : shrink = √(3 / (4 - e2)) := by
  have h4 : 0 < 4 - e2 := by norm_num [e2, flattening]
  have h3 : (√3 / 2 : ℝ) = √(3 / 4) := by
    rw [sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  unfold shrink
  rw [cos_pi_div_six, sin_pi_div_six, h3, ← sqrt_div (by norm_num)]
  have : 1 - e2 * (1 / 2) ^ 2 ≠ 0 := by linarith
  congr 1; rw [div_eq_div_iff this h4.ne']; ring
theorem shrink_pos : 0 < shrink := by
  rw [shrink_eq]; apply sqrt_pos.2; apply div_pos (by norm_num); norm_num [e2, flattening]
theorem shrink_sq : shrink ^ 2 = 3 / (4 - e2) := by
  rw [shrink_eq, sq_sqrt]; apply div_nonneg (by norm_num); norm_num [e2, flattening]

/-- The length of the unit of `Vox.place`, times 2^80. -/
def tall : ℝ := axis * (1 - e2) / shrink
theorem tall_pos : 0 < tall := by
  unfold tall; apply div_pos _ shrink_pos; norm_num [axis, radius, e2, flattening]
theorem north_unit_near : (Vox.north_unit : ℝ) ≤ tall * 10 ^ 20 ∧ tall * 10 ^ 20 ≤ Vox.north_unit + 1 := by
  have hs : (tall * 10 ^ 20) ^ 2 = (axis * (1 - e2)) ^ 2 * (4 - e2) / 3 * 10 ^ 40 := by
    unfold tall; rw [mul_pow, div_pow, shrink_sq]
    have : 4 - e2 ≠ 0 := by norm_num [e2, flattening]
    field_simp
  have hp := tall_pos
  constructor
  · apply le_of_sq_le_sq _ (by positivity); rw [hs]; norm_num [Vox.north_unit, axis, radius, e2, flattening]
  · apply le_of_sq_le_sq _ (by norm_num [Vox.north_unit]); rw [hs]; norm_num [Vox.north_unit, axis, radius, e2, flattening]

theorem wide_unit_near : (Vox.wide_unit : ℝ) ≤ axis * shrink * (π / 180) * 10 ^ 10 ∧ axis * shrink * (π / 180) * 10 ^ 10 ≤ Vox.wide_unit + 1 := by
  have h1 := pi_gt_d20; have h2 := pi_lt_d20; have hp := shrink_pos
  have hs : (axis * shrink * 10 ^ 10) ^ 2 = axis ^ 2 * (3 / (4 - e2)) * 10 ^ 20 := by rw [mul_pow, mul_pow, shrink_sq]; ring
  have ha : 0 < axis := by norm_num [axis, radius]
  have low : (55282566392928357233.776466 : ℝ) ≤ axis * shrink * 10 ^ 10 := by
    apply le_of_sq_le_sq _ (by positivity); rw [hs]; norm_num [axis, radius, e2, flattening]
  have high : axis * shrink * 10 ^ 10 ≤ (55282566392928357233.776466 + 0.00001 : ℝ) := by
    apply le_of_sq_le_sq _ (by norm_num); rw [hs]; norm_num [axis, radius, e2, flattening]
  rw [show axis * shrink * (π / 180) * 10 ^ 10 = axis * shrink * 10 ^ 10 * π / 180 by ring]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    calc (Vox.wide_unit : ℝ) * 180 ≤ 55282566392928357233.776466 * 3.14159265358979323846 := by norm_num [Vox.wide_unit]
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ (by norm_num)]
    calc axis * shrink * 10 ^ 10 * π ≤ (55282566392928357233.776466 + 0.00001) * 3.14159265358979323847 := by gcongr
      _ ≤ _ := by norm_num [Vox.wide_unit]

/-- The bounds of a width, and that they are close. -/
theorem across_between {dx n : ℤ} (hx : 0 ≤ dx) (hn : 0 ≤ n) (h : n * dx ≤ 360 * 10 ^ 15) :
    (Vox.across_low dx n : ℝ) / Vox.across_parts ≤ across dx n ∧ across dx n ≤ (Vox.across_high dx n : ℝ) / Vox.across_parts ∧
      (Vox.across_high dx n : ℝ) / Vox.across_parts - (Vox.across_low dx n : ℝ) / Vox.across_parts ≤ 1 / 10 ^ 7 := by
  obtain ⟨w1, w2⟩ := wide_unit_near
  have hp : (0 : ℝ) < Vox.across_parts := by norm_num [Vox.across_parts, Vox.degree, Vox.ten10]
  have hv : ((Vox.across_parts : ℤ) : ℝ) = 10 ^ 15 * 10 ^ 10 := by norm_num [Vox.across_parts, Vox.degree, Vox.ten10]
  have h0 : (0 : ℝ) ≤ n * dx := by exact_mod_cast mul_nonneg hn hx
  have h1 : (n * dx : ℝ) ≤ 360 * 10 ^ 15 := by exact_mod_cast h
  have he : across dx n * Vox.across_parts = n * dx * (axis * shrink * (π / 180) * 10 ^ 10) := by
    rw [hv]; unfold across angle; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hp, he]; unfold Vox.across_low; push_cast; gcongr
  · rw [le_div_iff₀ hp, he]; unfold Vox.across_high; push_cast; gcongr
  · rw [← sub_div, div_le_iff₀ hp, hv]; unfold Vox.across_high Vox.across_low; push_cast
    calc _ = (n * dx : ℝ) := by ring
      _ ≤ _ := by linarith

theorem north_eq (φ : ℝ) : north φ = tall * Ground.zone e2 (sin φ) := by
  unfold north tall Ground.zone; have := shrink_pos; field_simp

/-- Latitudes between the poles. -/
def globe (v : ℤ) : Prop := -(90 * 10 ^ 15) ≤ v ∧ v ≤ 90 * 10 ^ 15
theorem place_near {v : ℤ} (h : globe v) : |(Vox.place v : ℝ) - Ground.zone e2 (sin (angle v)) * K| ≤ 6500 := by
  have := Ground.edge_near (d := Vox.degree) (v := v) (by norm_num [Vox.degree]) (by have := h.1; norm_num [Vox.degree] at *; linarith)
    (by have := h.2; norm_num [Vox.degree] at *; linarith)
  have e : Ground.angle Vox.degree v = angle v := by unfold Ground.angle angle; norm_num [Vox.degree]
  rw [e] at this; exact this

/-- The bounds of a height, and that they are close. -/
theorem down_between {y0 dy n : ℤ} (h0 : globe y0) (h1 : globe (y0 - n * dy)) :
    (Vox.down_low y0 dy n : ℝ) / Vox.down_parts ≤ down y0 dy n ∧ down y0 dy n ≤ (Vox.down_high y0 dy n : ℝ) / Vox.down_parts ∧
      (Vox.down_high y0 dy n : ℝ) / Vox.down_parts - (Vox.down_low y0 dy n : ℝ) / Vox.down_parts ≤ 1 / 10 ^ 9 := by
  have hv : ((Vox.down_parts : ℤ) : ℝ) = 10 ^ 20 * K := by norm_num [Vox.down_parts, Vox.ten20, Vox.scale]
  have hp : (0 : ℝ) < Vox.down_parts := by rw [hv]; norm_num
  have a := place_near h0; have b := place_near h1
  have z := Ground.zone_lipschitz (x := sin (angle y0)) (y := sin (angle (y0 - n * dy))) ((abs_sin_le_one _).trans (by norm_num)) ((abs_sin_le_one _).trans (by norm_num))
  rw [← e2_eq] at z
  have s : |sin (angle y0) - sin (angle (y0 - n * dy))| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith [neg_one_le_sin (angle y0), sin_le_one (angle y0), neg_one_le_sin (angle (y0 - n * dy)), sin_le_one (angle (y0 - n * dy))]
  obtain ⟨u1, u2⟩ := north_unit_near
  have near : |down y0 dy n * Vox.down_parts - Vox.north_unit * (Vox.place y0 - Vox.place (y0 - n * dy))| ≤ Vox.down_error := by
    unfold down; rw [north_eq, north_eq, hv]
    set P := (Vox.place y0 : ℝ); set Q := (Vox.place (y0 - n * dy) : ℝ)
    set A := Ground.zone e2 (sin (angle y0)); set B := Ground.zone e2 (sin (angle (y0 - n * dy)))
    have hN : (0 : ℝ) ≤ Vox.north_unit := by norm_num [Vox.north_unit]
    have e : (tall * A - tall * B) * (10 ^ 20 * K) - Vox.north_unit * (P - Q) =
        (tall * 10 ^ 20 - Vox.north_unit) * ((A - B) * K) + Vox.north_unit * ((Q - B * K) - (P - A * K)) := by ring
    have h1 : |(tall * 10 ^ 20 - Vox.north_unit) * ((A - B) * K)| ≤ 1 * (3 * K) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ tall * 10 ^ 20 - (Vox.north_unit : ℝ)), abs_of_pos (by norm_num : (0 : ℝ) < K)]
      gcongr <;> linarith
    have h2 : |(Vox.north_unit : ℝ) * ((Q - B * K) - (P - A * K))| ≤ Vox.north_unit * 13000 := by
      rw [abs_mul, abs_of_nonneg hN]; gcongr; exact (abs_sub _ _).trans (by linarith)
    rw [e]; refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    unfold Vox.down_error; push_cast [Vox.scale]; linarith
  obtain ⟨n1, n2⟩ := abs_le.1 near
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ hp]; unfold Vox.down_low; push_cast; linarith
  · rw [le_div_iff₀ hp]; unfold Vox.down_high; push_cast; linarith
  · rw [← sub_div, div_le_iff₀ hp, hv]; unfold Vox.down_high Vox.down_low; push_cast
    norm_num [Vox.down_error, Vox.north_unit, Vox.scale]

/-- A place further north is further north on the map. -/
theorem north_grows {v w : ℤ} (hv : globe v) (hw : globe w) (h : v < w) : north (angle v) < north (angle w) := by
  have ang {x : ℤ} (hx : globe x) : angle x ∈ Set.Icc (-(π / 2)) (π / 2) := by
    have a1 : (-(90 * 10 ^ 15) : ℝ) ≤ x := by exact_mod_cast hx.1
    have a2 : (x : ℝ) ≤ 90 * 10 ^ 15 := by exact_mod_cast hx.2
    have hpi := pi_pos
    constructor <;> unfold angle
    · rw [show -(π / 2) = -90 * (π / 180) by ring]; gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [show π / 2 = 90 * (π / 180) by ring]; gcongr; rw [div_le_iff₀ (by norm_num)]; linarith
  have h1 : angle v < angle w := by
    have : (v : ℝ) < w := by exact_mod_cast h
    have hpi := pi_pos
    unfold angle; gcongr
  have h2 := strictMonoOn_sin (ang hv) (ang hw) h1
  have hz : StrictMonoOn (Ground.zone e2) (Set.Icc (-1) 1) := by
    have hu {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : e2 * x ^ 2 < 1 := by
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have := Ground.ecc_pos; have := Ground.ecc_lt; rw [e2_eq]; nlinarith
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun x hx => (Ground.zone_deriv Ground.ecc_pos (hu hx)).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have hx' : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    rw [e2_eq, (Ground.zone_deriv Ground.ecc_pos (hu hx')).deriv]
    have := hu hx'; rw [e2_eq] at this
    have : 0 < 1 - Ground.ecc flattening * x ^ 2 := by linarith
    positivity
  rw [north_eq, north_eq]
  exact mul_lt_mul_of_pos_left (hz ⟨neg_one_le_sin _, sin_le_one _⟩ ⟨neg_one_le_sin _, sin_le_one _⟩ h2) tall_pos

theorem down_grows {y0 dy m n : ℤ} (hd : 0 < dy) (h : m < n) (h0 : globe (y0 - m * dy)) (h1 : globe (y0 - n * dy)) : down y0 dy m < down y0 dy n := by
  unfold down; have := north_grows h1 h0 (by nlinarith); linarith
theorem across_grows {dx m n : ℤ} (hd : 0 < dx) (h : m < n) : across dx m < across dx n := by
  have : ((m * dx : ℤ) : ℝ) < ((n * dx : ℤ) : ℝ) := by exact_mod_cast mul_lt_mul_of_pos_right h hd
  have ha : 0 < axis * shrink := mul_pos (by norm_num [axis, radius]) shrink_pos
  have hpi := pi_pos
  unfold across angle; gcongr

/-- The bounds of a place grow from one unit of latitude to the next: the errors of the sums are far smaller than a unit. -/
theorem place_grows {v w : ℤ} (hv : -60000000000000000 ≤ v) (hw : w ≤ 60000000000000000) (h : v < w) : Vox.place v < Vox.place w := by
  have a := place_near (v := v) ⟨by linarith, by linarith⟩; have b := place_near (v := w) ⟨by linarith, by linarith⟩
  obtain ⟨a1, a2⟩ := abs_le.1 a; obtain ⟨b1, b2⟩ := abs_le.1 b
  have hp := pi_pos
  have hvr : (-60000000000000000 : ℝ) ≤ v := by exact_mod_cast hv
  have hwr : (w : ℝ) ≤ 60000000000000000 := by exact_mod_cast hw
  have hr : (v : ℝ) + 1 ≤ w := by exact_mod_cast h
  have v1 : -(π / 3) ≤ angle v := by
    unfold angle; rw [show -(π / 3) = -60 * (π / 180) by ring]; gcongr; rw [le_div_iff₀ (by norm_num)]; linarith
  have w1 : angle w ≤ π / 3 := by
    unfold angle; rw [show π / 3 = 60 * (π / 180) by ring]; gcongr; rw [div_le_iff₀ (by norm_num)]; linarith
  have far : 1 / 10 ^ 15 * (π / 180) ≤ angle w - angle v := by
    unfold angle; rw [← sub_mul, ← sub_div]; gcongr; linarith
  have pos : 0 < 1 / 10 ^ 15 * (π / 180) := by positivity
  have sines : 1 / 10 ^ 15 / 180 ≤ sin (angle w) - sin (angle v) := by
    rw [sin_sub_sin]
    have s := mul_le_sin (x := (angle w - angle v) / 2) (by linarith) (by linarith)
    have c : 1 / 2 ≤ cos ((angle w + angle v) / 2) := by
      rw [← cos_pi_div_three, ← cos_abs ((angle w + angle v) / 2)]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) (abs_le.2 ⟨by linarith, by linarith⟩)
    have s' : 1 / 10 ^ 15 / 180 ≤ sin ((angle w - angle v) / 2) := by
      refine le_trans ?_ s
      calc (1 : ℝ) / 10 ^ 15 / 180 = 2 / π * (1 / 10 ^ 15 * (π / 180) / 2) := by field_simp
        _ ≤ _ := by gcongr
    nlinarith
  have zones : sin (angle w) - sin (angle v) ≤ Ground.zone e2 (sin (angle w)) - Ground.zone e2 (sin (angle v)) := by
    have hu {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : e2 * x ^ 2 < 1 := by
      have : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have := Ground.ecc_pos; have := Ground.ecc_lt; rw [e2_eq]; nlinarith
    have hd {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : HasDerivAt (fun x => Ground.zone e2 x - x) (1 / (1 - e2 * x ^ 2) ^ 2 - 1) x :=
      (Ground.zone_deriv Ground.ecc_pos (hu hx)).sub (hasDerivAt_id x)
    have mono : MonotoneOn (fun x => Ground.zone e2 x - x) (Set.Icc (-1) 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (hd hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' := interior_subset hx; rw [(hd hx').deriv]
      have h1 := hu hx'
      have h0 : 0 ≤ e2 * x ^ 2 := mul_nonneg (by rw [e2_eq]; exact Ground.ecc_pos.le) (sq_nonneg x)
      rw [sub_nonneg, le_div_iff₀ (by have : 0 < 1 - e2 * x ^ 2 := by linarith
                                      positivity)]
      nlinarith
    have := mono ⟨neg_one_le_sin _, sin_le_one _⟩ ⟨neg_one_le_sin _, sin_le_one _⟩ (by linarith : sin (angle v) ≤ sin (angle w))
    simp only at this; linarith
  have : (Vox.place v : ℝ) < Vox.place w := by nlinarith
  exact_mod_cast this
theorem down_high_grows {y0 dy m n : ℤ} (hd : 0 < dy) (h0 : y0 ≤ 60000000000000000) (h1 : -60000000000000000 ≤ y0 - n * dy) (hm : 0 ≤ m) (h : m < n) :
    Vox.down_high y0 dy m < Vox.down_high y0 dy n := by
  have := place_grows (v := y0 - n * dy) (w := y0 - m * dy) h1 (by nlinarith) (by nlinarith)
  unfold Vox.down_high; have : 0 < Vox.north_unit := by norm_num [Vox.north_unit]
  nlinarith
theorem across_high_grows {dx m n : ℤ} (hd : 0 < dx) (h : m < n) : Vox.across_high dx m < Vox.across_high dx n := by
  unfold Vox.across_high; have : 0 < Vox.wide_unit + 1 := by norm_num [Vox.wide_unit]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right h hd) this

/-! ## The choice of a row and of a column

`Vox.row_is` and the others are the last statements of maps_laws.ml, for each new row and column. -/

/-- The middle of new row or column `k` is 25 m further for each `k`, and 12.5 m for the first, in mm. -/
def mid (k : ℤ) : ℝ := 25000 * k + 12500
/-- The source row or column that a middle lies in, by the exact sides: `side n` is where number `n` begins. It is -1 when there is none. -/
def source (side : ℤ → ℝ) (last : ℤ) (p : ℝ) (v : ℤ) : Prop := (v = -1 ∧ side last ≤ p) ∨ (0 ≤ v ∧ v < last ∧ side v ≤ p ∧ p < side (v + 1))

/-- One direction: exact sides that grow, and bounds of them in whole numbers of which a mm has `P`, which are at most `e` mm apart and grow. -/
structure Side (side : ℤ → ℝ) (lo hi : ℤ → ℤ) (P last : ℤ) (e : ℝ) : Prop where
  parts : 0 < P
  some : 1 ≤ last
  zero : side 0 = 0
  low : ∀ n, 0 ≤ n → n ≤ last → (lo n : ℝ) ≤ side n * P
  high : ∀ n, 0 ≤ n → n ≤ last → side n * P ≤ hi n
  close : ∀ n, 0 ≤ n → n ≤ last → (hi n : ℝ) - lo n ≤ e * P
  grows : ∀ m n, 0 ≤ m → m < n → n ≤ last → side m < side n
  above : ∀ m n, 0 ≤ m → m < n → n ≤ last → hi m < hi n
namespace Side
variable {side : ℤ → ℝ} {lo hi : ℤ → ℤ} {P last k v w : ℤ} {e : ℝ}
theorem steps (s : Side side lo hi P last e) {m n : ℤ} (hm : 0 ≤ m) (h : m ≤ n) (hn : n ≤ last) : side m ≤ side n := by
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · exact (s.grows m n hm h hn).le
theorem mid_cast : (((Vox.middle k * P : ℤ)) : ℝ) = mid k * P := by unfold Vox.middle mid; push_cast; ring
theorem below (hP : 0 < P) {a : ℤ} {x : ℝ} (h : (a : ℝ) ≤ x * P) (g : Vox.middle k * P < a) : mid k < x := by
  have g' : ((Vox.middle k * P : ℤ) : ℝ) < a := by exact_mod_cast g
  rw [mid_cast] at g'; have : (0 : ℝ) < P := by exact_mod_cast hP
  exact lt_of_mul_lt_mul_right (g'.trans_le h) this.le
theorem beyond (hP : 0 < P) {a : ℤ} {x d : ℝ} (h : x * P ≤ a + d * P) (g : a ≤ Vox.middle k * P) : x ≤ mid k + d := by
  have g' : (a : ℝ) ≤ ((Vox.middle k * P : ℤ) : ℝ) := by exact_mod_cast g
  rw [mid_cast] at g'; have : (0 : ℝ) < P := by exact_mod_cast hP
  exact le_of_mul_le_mul_right (by linarith) this
/-- What is known of the number that is chosen. -/
theorem near (s : Side side lo hi P last e)
    (h : (v = -1 ∧ lo last ≤ Vox.middle k * P) ∨ (0 ≤ v ∧ v < last ∧ Vox.middle k * P < lo last ∧ hi v ≤ Vox.middle k * P ∧ Vox.middle k * P < hi (v + 1))) :
    (v = -1 ∧ side last ≤ mid k + e) ∨ (0 ≤ v ∧ v < last ∧ mid k < side last ∧ side v ≤ mid k ∧ mid k < side (v + 1) + e) := by
  have hl : 0 ≤ last := by linarith [s.some]
  rcases h with ⟨h, a⟩ | ⟨h0, h1, a, b, c⟩
  · exact .inl ⟨h, beyond s.parts (by linarith [s.high last hl le_rfl, s.close last hl le_rfl]) a⟩
  · refine .inr ⟨h0, h1, below s.parts (s.low last hl le_rfl) a, ?_, below s.parts ?_ c⟩
    · have := beyond (x := side v) (d := 0) s.parts (by linarith [s.high v h0 h1.le]) b; linarith
    · linarith [s.low (v + 1) (by linarith) h1, s.close (v + 1) (by linarith) h1]
/-- When it is sure it is the source, and nothing else is. -/
theorem right (s : Side side lo hi P last e)
    (h : (v = -1 ∧ lo last ≤ Vox.middle k * P) ∨ (0 ≤ v ∧ v < last ∧ Vox.middle k * P < lo last ∧ hi v ≤ Vox.middle k * P ∧ Vox.middle k * P < hi (v + 1)))
    (g : (v = -1 ∧ hi last ≤ Vox.middle k * P) ∨ (0 ≤ v ∧ Vox.middle k * P < lo (v + 1))) : source side last (mid k) w ↔ w = v := by
  have hl : 0 ≤ last := by linarith [s.some]
  have is : source side last (mid k) v := by
    rcases h with ⟨h, a⟩ | ⟨h0, h1, a, b, c⟩
    · rcases g with ⟨_, g⟩ | ⟨g, _⟩
      · refine .inl ⟨h, ?_⟩; have := beyond (x := side last) (d := 0) s.parts (by linarith [s.high last hl le_rfl]) g; linarith
      · omega
    · rcases g with ⟨g, _⟩ | ⟨_, g⟩
      · omega
      · refine .inr ⟨h0, h1, ?_, below s.parts (s.low (v + 1) (by linarith) h1) g⟩
        have := beyond (x := side v) (d := 0) s.parts (by linarith [s.high v h0 h1.le]) b; linarith
  constructor
  · intro o
    rcases is with ⟨a, b⟩ | ⟨a, b, c, d⟩ <;> rcases o with ⟨x, y⟩ | ⟨x, y, z, u⟩
    · omega
    · have := s.steps (by linarith : 0 ≤ w + 1) y le_rfl; linarith
    · have := s.steps (by linarith : 0 ≤ v + 1) b le_rfl; linarith
    · rcases lt_trichotomy w v with q | q | q
      · have := s.steps (by linarith : 0 ≤ w + 1) q b.le; linarith
      · exact q
      · have := s.steps (by linarith : 0 ≤ v + 1) q y.le; linarith
  · rintro rfl; exact is
/-- When it is not sure the middle is at most `e` from the side in question. -/
theorem doubt (s : Side side lo hi P last e)
    (h : (v = -1 ∧ lo last ≤ Vox.middle k * P) ∨ (0 ≤ v ∧ v < last ∧ Vox.middle k * P < lo last ∧ hi v ≤ Vox.middle k * P ∧ Vox.middle k * P < hi (v + 1)))
    (g : ¬ ((v = -1 ∧ hi last ≤ Vox.middle k * P) ∨ (0 ≤ v ∧ Vox.middle k * P < lo (v + 1)))) :
    |mid k - side (if v = -1 then last else v + 1)| ≤ e := by
  have hl : 0 ≤ last := by linarith [s.some]
  push Not at g; obtain ⟨g1, g2⟩ := g
  rcases s.near h with ⟨h0, a⟩ | ⟨h0, h1, a, b, c⟩
  · rw [if_pos h0, abs_le]
    have := below (x := side last + e) s.parts (by linarith [s.low last hl le_rfl, s.close last hl le_rfl]) (g1 h0)
    constructor <;> linarith
  · rw [if_neg (by omega), abs_le]
    have := beyond (x := side (v + 1)) (d := e) s.parts (by linarith [s.high (v + 1) (by linarith) h1, s.close (v + 1) (by linarith) h1]) (g2 h0)
    constructor <;> linarith
/-- Only one number fits, also when it is not sure. -/
theorem one (s : Side side lo hi P last e)
    (h : (v = -1 ∧ lo last ≤ Vox.middle k * P) ∨ (0 ≤ v ∧ v < last ∧ Vox.middle k * P < lo last ∧ hi v ≤ Vox.middle k * P ∧ Vox.middle k * P < hi (v + 1)))
    (g : (w = -1 ∧ lo last ≤ Vox.middle k * P) ∨ (0 ≤ w ∧ w < last ∧ Vox.middle k * P < lo last ∧ hi w ≤ Vox.middle k * P ∧ Vox.middle k * P < hi (w + 1))) :
    v = w := by
  have up {m n : ℤ} (hm : 0 ≤ m) (h : m ≤ n) (hn : n ≤ last) : hi m ≤ hi n := by
    rcases eq_or_lt_of_le h with h | h
    · rw [h]
    · exact (s.above m n hm h hn).le
  rcases h with ⟨h, a⟩ | ⟨h0, h1, a, b, c⟩ <;> rcases g with ⟨g, x⟩ | ⟨g0, g1, x, y, z⟩
  · omega
  · omega
  · omega
  · rcases lt_trichotomy v w with q | q | q
    · have := up (by linarith : 0 ≤ v + 1) q g1.le; omega
    · exact q
    · have := up (by linarith : 0 ≤ w + 1) q h1.le; omega
/-- The number of new rows or columns: one less is not enough, for certain, and it is enough but for `e`. When it is sure it is right, and
else it is enough or not by less than `e`. -/
theorem count (s : Side side lo hi P last e) {n : ℤ} (h : 1 ≤ n ∧ lo last ≤ n * (25000 * P) ∧ (n = 1 ∨ (n - 1) * (25000 * P) < lo last)) :
    n ≤ ⌈side last / 25000⌉ ∧ side last ≤ 25000 * n + e ∧ (hi last ≤ n * (25000 * P) → n = ⌈side last / 25000⌉) ∧
      (¬ hi last ≤ n * (25000 * P) → |side last - 25000 * n| ≤ e) := by
  have hl : 0 ≤ last := by linarith [s.some]
  have hP : (0 : ℝ) < P := by exact_mod_cast s.parts
  obtain ⟨h1, h2, h3⟩ := h
  have a := s.low last hl le_rfl; have b := s.high last hl le_rfl; have c := s.close last hl le_rfl
  have pos : 0 < side last := by have := s.grows 0 last le_rfl (by linarith [s.some]) le_rfl; rwa [s.zero] at this
  have h2' : (lo last : ℝ) ≤ n * (25000 * P) := by exact_mod_cast h2
  have less : ((n : ℝ) - 1) * 25000 < side last := by
    rcases h3 with h3 | h3
    · rw [h3]; push_cast; linarith
    · have h3' : ((n : ℝ) - 1) * (25000 * P) < lo last := by exact_mod_cast h3
      exact lt_of_mul_lt_mul_right (by linarith : ((n : ℝ) - 1) * 25000 * P < side last * P) hP.le
  have most : side last ≤ 25000 * n + e := le_of_mul_le_mul_right (by linarith) hP
  have least : n ≤ ⌈side last / 25000⌉ := by
    have : n - 1 < ⌈side last / 25000⌉ := by rw [Int.lt_ceil, lt_div_iff₀ (by norm_num)]; push_cast; exact less
    omega
  refine ⟨least, most, fun g => ?_, fun g => ?_⟩
  · have g' : (hi last : ℝ) ≤ n * (25000 * P) := by exact_mod_cast g
    have : side last ≤ n * 25000 := le_of_mul_le_mul_right (by linarith) hP
    exact le_antisymm least (Int.ceil_le.2 (by rw [div_le_iff₀ (by norm_num)]; exact this))
  · push Not at g
    have g' : (n : ℝ) * (25000 * P) < hi last := by exact_mod_cast g
    have : (n : ℝ) * 25000 < side last + e := lt_of_mul_lt_mul_right (by linarith : (n : ℝ) * 25000 * P < (side last + e) * P) hP.le
    rw [abs_le]; constructor <;> linarith
theorem count_one (s : Side side lo hi P last e) {n m : ℤ} (h : 1 ≤ n ∧ lo last ≤ n * (25000 * P) ∧ (n = 1 ∨ (n - 1) * (25000 * P) < lo last))
    (g : 1 ≤ m ∧ lo last ≤ m * (25000 * P) ∧ (m = 1 ∨ (m - 1) * (25000 * P) < lo last)) : n = m := by
  have hP : 0 < 25000 * P := by linarith [s.parts]
  obtain ⟨h1, h2, h3⟩ := h; obtain ⟨g1, g2, g3⟩ := g
  rcases lt_trichotomy n m with q | q | q
  · rcases g3 with g3 | g3
    · omega
    · have := lt_of_mul_lt_mul_right (g3.trans_le h2) hP.le; omega
  · exact q
  · rcases h3 with h3 | h3
    · omega
    · have := lt_of_mul_lt_mul_right (h3.trans_le g2) hP.le; omega
end Side

/-- The rows of a source on the map, and its columns. -/
theorem rows_side {y0 dy last : ℤ} (h : Vox.rows_lie y0 dy last) :
    Side (down y0 dy) (Vox.down_low y0 dy) (Vox.down_high y0 dy) Vox.down_parts last (1 / 10 ^ 9) := by
  obtain ⟨hd, hl, h0, h1⟩ := h
  have inside {n : ℤ} (h2 : 0 ≤ n) (h3 : n ≤ last) : -60000000000000000 ≤ y0 - n * dy ∧ y0 - n * dy ≤ 60000000000000000 :=
    ⟨by nlinarith, by nlinarith [mul_nonneg h2 hd.le]⟩
  have on {n : ℤ} (h2 : 0 ≤ n) (h3 : n ≤ last) : globe (y0 - n * dy) := ⟨by linarith [(inside h2 h3).1], by linarith [(inside h2 h3).2]⟩
  have top : globe y0 := by have := on le_rfl (by linarith); simpa using this
  have hp : (0 : ℝ) < Vox.down_parts := by norm_num [Vox.down_parts, Vox.ten20, Vox.scale]
  refine ⟨by exact_mod_cast hp, hl, by simp [down], fun n a b => ?_, fun n a b => ?_, fun n a b => ?_, fun m n a b c => ?_, fun m n a b c => ?_⟩
  · exact (div_le_iff₀ hp).1 (down_between top (on a b)).1
  · exact (le_div_iff₀ hp).1 (down_between top (on a b)).2.1
  · have := (down_between top (on a b)).2.2; rwa [← sub_div, div_le_iff₀ hp] at this
  · exact down_grows hd b (on a (by linarith)) (on (by linarith) c)
  · exact down_high_grows hd h0 (inside (by linarith) c).1 a b
theorem columns_side {dx last : ℤ} (h : Vox.columns_lie dx last) :
    Side (across dx) (Vox.across_low dx) (Vox.across_high dx) Vox.across_parts last (1 / 10 ^ 7) := by
  obtain ⟨hd, hl, h1⟩ := h
  have wide {n : ℤ} (h3 : n ≤ last) : n * dx ≤ 360 * 10 ^ 15 := by nlinarith
  have hp : (0 : ℝ) < Vox.across_parts := by norm_num [Vox.across_parts, Vox.degree, Vox.ten10]
  refine ⟨by exact_mod_cast hp, hl, by simp [across, angle], fun n a b => ?_, fun n a b => ?_, fun n a b => ?_, fun m n _ b _ => across_grows hd b, fun m n _ b _ => across_high_grows hd b⟩
  · exact (div_le_iff₀ hp).1 (across_between hd.le a (wide b)).1
  · exact (le_div_iff₀ hp).1 (across_between hd.le a (wide b)).2.1
  · have := (across_between hd.le a (wide b)).2.2; rwa [← sub_div, div_le_iff₀ hp] at this

/-- The row of a new row. An end that the bounds do not decide gives none: a row is given only when the middle is before the end. -/
theorem row_near {y0 dy last k v : ℤ} (h : Vox.rows_lie y0 dy last) (g : Vox.row_is y0 dy last k v) :
    (v = -1 ∧ down y0 dy last ≤ mid k + 1 / 10 ^ 9) ∨
      (0 ≤ v ∧ v < last ∧ mid k < down y0 dy last ∧ down y0 dy v ≤ mid k ∧ mid k < down y0 dy (v + 1) + 1 / 10 ^ 9) := (rows_side h).near g
theorem row_right {y0 dy last k v : ℤ} (h : Vox.rows_lie y0 dy last) (g : Vox.row_is y0 dy last k v) (f : Vox.row_sure y0 dy last k v) (w : ℤ) :
    source (down y0 dy) last (mid k) w ↔ w = v := (rows_side h).right g f
theorem row_doubt {y0 dy last k v : ℤ} (h : Vox.rows_lie y0 dy last) (g : Vox.row_is y0 dy last k v) (f : ¬ Vox.row_sure y0 dy last k v) :
    |mid k - down y0 dy (if v = -1 then last else v + 1)| ≤ 1 / 10 ^ 9 := (rows_side h).doubt g f
theorem row_one {y0 dy last k v w : ℤ} (h : Vox.rows_lie y0 dy last) (g : Vox.row_is y0 dy last k v) (f : Vox.row_is y0 dy last k w) : v = w := (rows_side h).one g f
theorem rows_count {y0 dy last n : ℤ} (h : Vox.rows_lie y0 dy last) (g : Vox.rows_are y0 dy last n) :
    n ≤ ⌈down y0 dy last / 25000⌉ ∧ down y0 dy last ≤ 25000 * n + 1 / 10 ^ 9 ∧ (Vox.rows_sure y0 dy last n → n = ⌈down y0 dy last / 25000⌉) ∧
      (¬ Vox.rows_sure y0 dy last n → |down y0 dy last - 25000 * n| ≤ 1 / 10 ^ 9) := (rows_side h).count g
theorem rows_one {y0 dy last n m : ℤ} (h : Vox.rows_lie y0 dy last) (g : Vox.rows_are y0 dy last n) (f : Vox.rows_are y0 dy last m) : n = m := (rows_side h).count_one g f
/-- And the column of a new column. -/
theorem column_near {dx last k v : ℤ} (h : Vox.columns_lie dx last) (g : Vox.column_is dx last k v) :
    (v = -1 ∧ across dx last ≤ mid k + 1 / 10 ^ 7) ∨
      (0 ≤ v ∧ v < last ∧ mid k < across dx last ∧ across dx v ≤ mid k ∧ mid k < across dx (v + 1) + 1 / 10 ^ 7) := (columns_side h).near g
theorem column_right {dx last k v : ℤ} (h : Vox.columns_lie dx last) (g : Vox.column_is dx last k v) (f : Vox.column_sure dx last k v) (w : ℤ) :
    source (across dx) last (mid k) w ↔ w = v := (columns_side h).right g f
theorem column_doubt {dx last k v : ℤ} (h : Vox.columns_lie dx last) (g : Vox.column_is dx last k v) (f : ¬ Vox.column_sure dx last k v) :
    |mid k - across dx (if v = -1 then last else v + 1)| ≤ 1 / 10 ^ 7 := (columns_side h).doubt g f
theorem column_one {dx last k v w : ℤ} (h : Vox.columns_lie dx last) (g : Vox.column_is dx last k v) (f : Vox.column_is dx last k w) : v = w := (columns_side h).one g f
theorem columns_count {dx last n : ℤ} (h : Vox.columns_lie dx last) (g : Vox.columns_are dx last n) :
    n ≤ ⌈across dx last / 25000⌉ ∧ across dx last ≤ 25000 * n + 1 / 10 ^ 7 ∧ (Vox.columns_sure dx last n → n = ⌈across dx last / 25000⌉) ∧
      (¬ Vox.columns_sure dx last n → |across dx last - 25000 * n| ≤ 1 / 10 ^ 7) := (columns_side h).count g
theorem columns_one {dx last n m : ℤ} (h : Vox.columns_lie dx last) (g : Vox.columns_are dx last n) (f : Vox.columns_are dx last m) : n = m := (columns_side h).count_one g f
/-- The source of the columns is the `floor (q / w)` of the rule. -/
theorem column_floor {dx last v : ℤ} {q : ℝ} (hd : 0 < dx) (hv : 0 ≤ v) (h : source (across dx) last q v) : v = ⌊q / across dx 1⌋ := by
  have z : across dx 0 = 0 := by simp [across, angle]
  have w : 0 < across dx 1 := by rw [← z]; exact across_grows hd (by norm_num)
  have e (n : ℤ) : across dx n = n * across dx 1 := by unfold across angle; push_cast; ring
  rcases h with ⟨h, -⟩ | ⟨-, -, a, b⟩
  · omega
  · symm; rw [Int.floor_eq_iff, le_div_iff₀ w, div_lt_iff₀ w, ← e]
    have := e (v + 1); push_cast at this; rw [← this]; exact ⟨a, b⟩

/-! ## The slope -/

/-- The angle of `s` thousandths of a degree and a half. -/
def half (s : ℤ) : ℝ := (s + 1 / 2) / 1000 * (π / 180)
/-- The angle, in thousandths of a degree, whose tangent has the square `n / d`. -/
def slope (n d : ℤ) : ℝ := arctan √(n / d) * (180 / π) * 1000

theorem wave_near {v : ℤ} (h1 : -(90 * 2000) ≤ v) (h2 : v ≤ 90 * 2000) : |(Vox.sine (Vox.angle 2000 v) : ℝ) - sin (Ground.angle 2000 v) * K| ≤ 6056 := by
  obtain ⟨ha, hp⟩ := Ground.angle_near (d := 2000) (v := v) (by norm_num) h1 h2
  have hk : (0 : ℝ) < K := by norm_num
  set x := Vox.angle 2000 v
  set φ := Ground.angle 2000 v
  have near {p q c : ℝ} (h : |p - q * K| ≤ c) : |p / K - q| ≤ c / K := by
    rw [show p / K - q = (p - q * K) / K by field_simp, abs_div, abs_of_pos hk]; gcongr
  have ha' := near ha
  have hx : |(x : ℝ) / K| ≤ 1.571 := by
    have : |(x : ℝ) / K| ≤ |x / K - φ| + |φ| := by simpa using abs_add_le (x / K - φ) φ
    have : (6047 : ℝ) / K ≤ 0.0001 := by norm_num
    linarith [pi_lt_d6]
  have hs := near (Ground.sine_near (hx.trans (by norm_num)))
  have ht := Ground.sin_series hx
  have hl : |sin (x / K) - sin φ| ≤ |x / K - φ| := by simpa [dist_eq] using lipschitzWith_sin.dist_le_mul (x / K) φ
  have h3 : |(Vox.sine x : ℝ) / K - sin φ| ≤ 6056 / K := by
    have : |(Vox.sine x : ℝ) / K - sin φ| ≤ |Vox.sine x / K - Ground.series (x / K)| + |sin (x / K) - Ground.series (x / K)| + |sin (x / K) - sin φ| := by
      rw [abs_sub_comm (sin (x / K)) (Ground.series _)]
      calc _ = |(Vox.sine x / K - Ground.series (x / K)) + (Ground.series (x / K) - sin (x / K)) + (sin (x / K) - sin φ)| := by congr 1; ring
        _ ≤ _ := abs_add_three _ _ _
    have : (6 : ℝ) / K + 1e-24 + 6047 / K ≤ 6056 / K := by norm_num
    linarith
  rw [show (Vox.sine x : ℝ) - sin φ * K = (Vox.sine x / K - sin φ) * K by field_simp, abs_mul, abs_of_pos hk]
  rwa [le_div_iff₀ hk] at h3

/-- What is known of a half step: it lies between 0 and a right angle, and its sine and cosine are far above the errors. -/
theorem half_range {s : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) : 0.000008 ≤ half s ∧ half s ≤ π / 2 - 0.000008 := by
  have a : (0 : ℝ) ≤ s := by exact_mod_cast h0
  have b : (s : ℝ) ≤ 89999 := by exact_mod_cast h1
  have := pi_gt_d6; unfold half; constructor
  · nlinarith
  · have : (s + 1 / 2) / 1000 * (π / 180) ≤ 89.9995 * (π / 180) := by gcongr; linarith
    linarith
theorem sin_far {x : ℝ} (h0 : 0.000008 ≤ x) (h1 : x ≤ π / 2) : 0.000005 ≤ sin x := by
  have := mul_le_sin (by linarith : 0 ≤ x) h1; have hp := pi_pos; have := pi_lt_d2
  have : 0.63 * x ≤ 2 / π * x := by
    apply mul_le_mul_of_nonneg_right _ (by linarith); rw [le_div_iff₀ hp]; linarith
  linarith
theorem half_waves {s : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) :
    |(Vox.rise s : ℝ) - sin (half s) * K| ≤ 6056 ∧ |(Vox.run s : ℝ) - cos (half s) * K| ≤ 6056 ∧ 0.000005 ≤ sin (half s) ∧ 0.000005 ≤ cos (half s) := by
  obtain ⟨a, b⟩ := half_range h0 h1
  refine ⟨?_, ?_, sin_far a (by linarith), ?_⟩
  · have := wave_near (v := 2 * s + 1) (by linarith) (by linarith)
    have e : Ground.angle 2000 (2 * s + 1) = half s := by unfold Ground.angle half; push_cast; ring
    rw [e] at this; exact this
  · have := wave_near (v := 179999 - 2 * s) (by linarith) (by linarith)
    have e : Ground.angle 2000 (179999 - 2 * s) = π / 2 - half s := by unfold Ground.angle half; push_cast; ring
    rw [e, sin_pi_div_two_sub] at this; exact this
  · rw [← sin_pi_div_two_sub]; exact sin_far (by linarith) (by linarith)

/-- The angle and its tangent. -/
theorem slope_angle {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) : let φ := arctan √((n : ℝ) / d)
    0 ≤ φ ∧ φ < π / 2 ∧ 0 < cos φ ∧ 0 ≤ sin φ ∧ d * sin φ ^ 2 = n * cos φ ^ 2 := by
  intro φ
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have p0 : 0 ≤ φ := arctan_nonneg.2 (sqrt_nonneg _)
  have p1 : φ < π / 2 := arctan_lt_pi_div_two _
  have c : 0 < cos φ := cos_arctan_pos _
  refine ⟨p0, p1, c, sin_nonneg_of_nonneg_of_le_pi p0 (by linarith [pi_pos]), ?_⟩
  have t : sin φ / cos φ = √((n : ℝ) / d) := by rw [← tan_eq_sin_div_cos]; exact tan_arctan _
  have t2 : sin φ ^ 2 / cos φ ^ 2 = n / d := by rw [← div_pow, t, sq_sqrt (div_nonneg hn' hd'.le)]
  rw [div_eq_div_iff (by positivity) hd'.ne'] at t2; linarith
theorem half_le {n d s : ℤ} : (half s ≤ arctan √((n : ℝ) / d) ↔ (s : ℝ) + 1 / 2 ≤ slope n d) := by
  have hp := pi_pos
  have e : slope n d = arctan √((n : ℝ) / d) / (π / 180) * 1000 := by unfold slope; field_simp
  rw [e, ← div_le_iff₀ (by norm_num), le_div_iff₀ (by positivity)]; rfl

/-- `reaches`: the slope is at least the half step after `s`. -/
theorem reaches_right {s n d : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) (hn : 0 ≤ n) (hd : 0 < d) (h : Vox.reaches s n d) : (s : ℝ) + 1 / 2 ≤ slope n d := by
  rw [← half_le]
  obtain ⟨p0, p1, c, sn, e⟩ := slope_angle hn hd
  obtain ⟨w1, w2, w3, w4⟩ := half_waves h0 h1; obtain ⟨r0, r1⟩ := half_range h0 h1
  obtain ⟨a1, a2⟩ := abs_le.1 w1; obtain ⟨b1, b2⟩ := abs_le.1 w2
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (d : ℝ) * ((Vox.rise s + 6100) * (Vox.rise s + 6100)) ≤ n * ((Vox.run s - 6100) * (Vox.run s - 6100)) := by
    unfold Vox.reaches Vox.rise_high Vox.run_low Vox.wave_error at h; exact_mod_cast h
  have k1 : (d : ℝ) * (sin (half s) * K) ^ 2 ≤ n * (cos (half s) * K) ^ 2 := by
    calc _ ≤ (d : ℝ) * ((Vox.rise s + 6100) * (Vox.rise s + 6100)) := by
          rw [← pow_two]; gcongr; linarith
      _ ≤ _ := h'
      _ ≤ _ := by rw [← pow_two]; gcongr <;> nlinarith
  have k2 : (d : ℝ) * sin (half s) ^ 2 ≤ n * cos (half s) ^ 2 := by
    have : (0 : ℝ) < K ^ 2 := by norm_num
    rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at k1; exact le_of_mul_le_mul_right k1 this
  by_contra hlt; push Not at hlt
  set φ := arctan √((n : ℝ) / d)
  have s1 : sin φ < sin (half s) := sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) hlt
  have c1 : cos (half s) < cos φ := cos_lt_cos_of_nonneg_of_le_pi_div_two p0 (by linarith) hlt
  have q1 : (d : ℝ) * sin φ ^ 2 < d * sin (half s) ^ 2 := by gcongr
  have q2 : (n : ℝ) * cos (half s) ^ 2 ≤ n * cos φ ^ 2 := by gcongr
  linarith

/-- `misses`: the slope is below the half step after `s`. -/
theorem misses_right {s n d : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) (hn : 0 ≤ n) (hd : 0 < d) (h : Vox.misses s n d) : slope n d < (s : ℝ) + 1 / 2 := by
  rw [← not_le, ← half_le]; intro hle
  obtain ⟨p0, p1, c, sn, e⟩ := slope_angle hn hd
  obtain ⟨w1, w2, w3, w4⟩ := half_waves h0 h1; obtain ⟨r0, r1⟩ := half_range h0 h1
  obtain ⟨a1, a2⟩ := abs_le.1 w1; obtain ⟨b1, b2⟩ := abs_le.1 w2
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (n : ℝ) * ((Vox.run s + 6100) * (Vox.run s + 6100)) < d * ((Vox.rise s - 6100) * (Vox.rise s - 6100)) := by
    unfold Vox.misses Vox.rise_low Vox.run_high Vox.wave_error at h; exact_mod_cast h
  have k1 : (n : ℝ) * (cos (half s) * K) ^ 2 < d * (sin (half s) * K) ^ 2 := by
    calc _ ≤ (n : ℝ) * ((Vox.run s + 6100) * (Vox.run s + 6100)) := by
          rw [← pow_two]; gcongr; linarith
      _ < _ := h'
      _ ≤ _ := by rw [← pow_two]; gcongr <;> nlinarith
  have k2 : (n : ℝ) * cos (half s) ^ 2 < d * sin (half s) ^ 2 := by
    have : (0 : ℝ) < K ^ 2 := by norm_num
    rw [mul_pow, mul_pow, ← mul_assoc, ← mul_assoc] at k1; exact lt_of_mul_lt_mul_right k1 this.le
  set φ := arctan √((n : ℝ) / d)
  have s1 : sin (half s) ≤ sin φ := sin_le_sin_of_le_of_le_pi_div_two (by linarith) p1.le hle
  have c1 : cos φ ≤ cos (half s) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hle
  have q1 : (d : ℝ) * sin (half s) ^ 2 ≤ d * sin φ ^ 2 := by gcongr
  have q2 : (n : ℝ) * cos φ ^ 2 ≤ n * cos (half s) ^ 2 := by gcongr
  linarith

/-- When `reaches` does not hold, the slope is at most 1 / 10^9 of a degree above the half step. -/
theorem not_reaches {s n d : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) (hn : 0 ≤ n) (hd : 0 < d) (h : ¬ Vox.reaches s n d) : slope n d < (s : ℝ) + 1 / 2 + 1 / 10 ^ 6 := by
  by_contra hle; push Not at hle; apply h
  obtain ⟨p0, p1, c, sn, e⟩ := slope_angle hn hd
  obtain ⟨w1, w2, w3, w4⟩ := half_waves h0 h1; obtain ⟨r0, r1⟩ := half_range h0 h1
  obtain ⟨a1, a2⟩ := abs_le.1 w1; obtain ⟨b1, b2⟩ := abs_le.1 w2
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp := pi_gt_d6; have hp2 := pi_lt_d2
  have gap : half s + 1 / 10 ^ 11 ≤ arctan √((n : ℝ) / d) := by
    have e : arctan √((n : ℝ) / d) = slope n d / 1000 * (π / 180) := by unfold slope; field_simp
    have : half s + 1 / 10 ^ 9 * (π / 180) = (s + 1 / 2 + 1 / 10 ^ 6) / 1000 * (π / 180) := by unfold half; ring
    have : (s + 1 / 2 + 1 / 10 ^ 6) / 1000 * (π / 180) ≤ slope n d / 1000 * (π / 180) := by gcongr
    rw [e]; linarith
  set φ := arctan √((n : ℝ) / d)
  -- sin (φ - half) is far more than the errors.
  have far : 1 / 10 ^ 12 ≤ sin (φ - half s) := by
    have := mul_le_sin (x := φ - half s) (by linarith) (by linarith)
    have : 0.63 * (φ - half s) ≤ 2 / π * (φ - half s) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); rw [le_div_iff₀ pi_pos]; linarith
    linarith
  rw [sin_sub] at far
  have line : cos φ * (Vox.rise s + 6100) ≤ sin φ * (Vox.run s - 6100) := by
    have i1 : cos φ * (Vox.rise s + 6100) ≤ cos φ * (sin (half s) * K + 12200) := mul_le_mul_of_nonneg_left (by linarith) c.le
    have i2 : sin φ * (cos (half s) * K - 12200) ≤ sin φ * (Vox.run s - 6100) := mul_le_mul_of_nonneg_left (by linarith) sn
    nlinarith [cos_le_one φ, sin_le_one φ]
  have up : 0 ≤ (Vox.rise s : ℝ) + 6100 := by nlinarith
  have sq : cos φ ^ 2 * (Vox.rise s + 6100) ^ 2 ≤ sin φ ^ 2 * (Vox.run s - 6100) ^ 2 := by
    rw [← mul_pow, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) line 2
  have fin : (d : ℝ) * (Vox.rise s + 6100) ^ 2 ≤ n * (Vox.run s - 6100) ^ 2 := by
    have hc : 0 < cos φ ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hc
    calc cos φ ^ 2 * (d * (Vox.rise s + 6100 : ℝ) ^ 2) = d * (cos φ ^ 2 * (Vox.rise s + 6100) ^ 2) := by ring
      _ ≤ d * (sin φ ^ 2 * (Vox.run s - 6100) ^ 2) := by gcongr
      _ = (d * sin φ ^ 2) * (Vox.run s - 6100) ^ 2 := by ring
      _ = _ := by rw [e]; ring
  unfold Vox.reaches Vox.rise_high Vox.run_low Vox.wave_error
  have : ((d * ((Vox.rise s + 6100) * (Vox.rise s + 6100)) : ℤ) : ℝ) ≤ ((n * ((Vox.run s - 6100) * (Vox.run s - 6100)) : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- When `misses` does not hold, the slope is less than 1 / 10^9 of a degree below the half step, or above it. So a slope that is clear of the half
steps is sure. -/
theorem not_misses {s n d : ℤ} (h0 : 0 ≤ s) (h1 : s ≤ 89999) (hn : 0 ≤ n) (hd : 0 < d) (h : ¬ Vox.misses s n d) : (s : ℝ) + 1 / 2 - 1 / 10 ^ 6 < slope n d := by
  by_contra hle; push Not at hle; apply h
  obtain ⟨p0, p1, c, sn, e⟩ := slope_angle hn hd
  obtain ⟨w1, w2, w3, w4⟩ := half_waves h0 h1; obtain ⟨r0, r1⟩ := half_range h0 h1
  obtain ⟨a1, a2⟩ := abs_le.1 w1; obtain ⟨b1, b2⟩ := abs_le.1 w2
  have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp := pi_gt_d6; have hp2 := pi_lt_d2
  have gap : arctan √((n : ℝ) / d) + 1 / 10 ^ 11 ≤ half s := by
    have e : arctan √((n : ℝ) / d) = slope n d / 1000 * (π / 180) := by unfold slope; field_simp
    have : half s - 1 / 10 ^ 9 * (π / 180) = (s + 1 / 2 - 1 / 10 ^ 6) / 1000 * (π / 180) := by unfold half; ring
    have : slope n d / 1000 * (π / 180) ≤ (s + 1 / 2 - 1 / 10 ^ 6) / 1000 * (π / 180) := by gcongr
    rw [e]; linarith
  set φ := arctan √((n : ℝ) / d)
  have far : 1 / 10 ^ 12 ≤ sin (half s - φ) := by
    have := mul_le_sin (x := half s - φ) (by linarith) (by linarith)
    have : 0.63 * (half s - φ) ≤ 2 / π * (half s - φ) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); rw [le_div_iff₀ pi_pos]; linarith
    linarith
  rw [sin_sub] at far
  have line : sin φ * (Vox.run s + 6100) < cos φ * (Vox.rise s - 6100) := by
    have i1 : sin φ * (Vox.run s + 6100) ≤ sin φ * (cos (half s) * K + 12200) := mul_le_mul_of_nonneg_left (by linarith) sn
    have i2 : cos φ * (sin (half s) * K - 12200) ≤ cos φ * (Vox.rise s - 6100) := mul_le_mul_of_nonneg_left (by linarith) c.le
    nlinarith [cos_le_one φ, sin_le_one φ]
  have cs : 0 ≤ cos (half s) := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have up : 0 ≤ (Vox.run s : ℝ) + 6100 := by nlinarith
  have sq : sin φ ^ 2 * (Vox.run s + 6100) ^ 2 < cos φ ^ 2 * (Vox.rise s - 6100) ^ 2 := by
    rw [← mul_pow, ← mul_pow]; exact pow_lt_pow_left₀ line (mul_nonneg sn up) (by norm_num)
  have fin : (n : ℝ) * (Vox.run s + 6100) ^ 2 < d * (Vox.rise s - 6100) ^ 2 := by
    have hc : 0 < cos φ ^ 2 := by positivity
    refine lt_of_mul_lt_mul_left ?_ hc.le
    calc cos φ ^ 2 * (n * (Vox.run s + 6100 : ℝ) ^ 2) = (n * cos φ ^ 2) * (Vox.run s + 6100) ^ 2 := by ring
      _ = (d * sin φ ^ 2) * (Vox.run s + 6100) ^ 2 := by rw [e]
      _ = d * (sin φ ^ 2 * (Vox.run s + 6100) ^ 2) := by ring
      _ < d * (cos φ ^ 2 * (Vox.rise s - 6100) ^ 2) := by gcongr
      _ = _ := by ring
  unfold Vox.misses Vox.rise_low Vox.run_high Vox.wave_error
  have : ((n * ((Vox.run s + 6100) * (Vox.run s + 6100)) : ℤ) : ℝ) < ((d * ((Vox.rise s - 6100) * (Vox.rise s - 6100)) : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- No slope of heights and sizes in their ranges comes to 89,999.5 thousandths. -/
theorem below_end {n d : ℤ} (hn : 0 ≤ n) (hd : 0 < d) (h : n ≤ 300000000 * d) : slope n d < 89999 + 1 / 2 := by
  have := half_le (n := n) (d := d) (s := 89999)
  push_cast at this; rw [← not_le, ← this]; intro hle
  obtain ⟨p0, p1, c, sn, e⟩ := slope_angle hn hd
  set φ := arctan √((n : ℝ) / d)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' : (n : ℝ) ≤ 300000000 * d := by exact_mod_cast h
  have r := (half_range (s := 89999) (by norm_num) le_rfl).1
  have c1 : cos φ ≤ cos (half 89999) := cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) hle
  have c2 : cos (half 89999) ≤ 0.00001 := by
    rw [← sin_pi_div_two_sub]
    have : π / 2 - half 89999 = 0.0005 * (π / 180) := by unfold half; push_cast; ring
    have hp := pi_lt_d2; have hp0 := pi_pos
    rw [this]; refine (sin_le (by positivity)).trans (by linarith)
  have one := sin_sq_add_cos_sq φ
  have k : cos φ ^ 2 ≤ 0.00001 ^ 2 := by gcongr; linarith
  have : (d : ℝ) * sin φ ^ 2 ≤ d * (300000000 * cos φ ^ 2) := by rw [e]; nlinarith [sq_nonneg (cos φ)]
  have := le_of_mul_le_mul_left this hd'
  linarith

/-- The result of a pixel, that `slope_told` in slope_laws.ml ends in: never more than 1 / 10^9 of a degree beyond half a step, when it is sure
the nearest number, and else so close to the half step. -/
theorem slope_right {s n d : ℤ} (f : Vox.slope_fits n d) (g : Vox.slope_is s n d) :
    (s : ℝ) - 1 / 2 ≤ slope n d ∧ slope n d < s + 1 / 2 + 1 / 10 ^ 6 ∧ (Vox.slope_sure s n d → slope n d < s + 1 / 2) ∧
      (¬ Vox.slope_sure s n d → |slope n d - (s + 1 / 2)| ≤ 1 / 10 ^ 6) := by
  obtain ⟨hn, hd, hg⟩ := f; obtain ⟨h0, h1, a, b⟩ := g
  have top : slope n d < s + 1 / 2 + 1 / 10 ^ 6 := by
    rcases b with b | b
    · have := below_end hn hd hg; rw [b]; push_cast; linarith
    · exact not_reaches h0 h1 hn hd b
  refine ⟨?_, top, misses_right h0 h1 hn hd, fun h => abs_le.2 ⟨by linarith [not_misses h0 h1 hn hd h], by linarith⟩⟩
  rcases a with a | a
  · have : 0 ≤ slope n d := by unfold slope; have := (slope_angle hn hd).1; have := pi_pos; positivity
    rw [a]; push_cast; linarith
  · by_cases hs : s = 0
    · have : 0 ≤ slope n d := by unfold slope; have := (slope_angle hn hd).1; have := pi_pos; positivity
      rw [hs]; push_cast; linarith
    · have := reaches_right (by omega) (by linarith) hn hd a; push_cast at this; linarith
/-- Only one number fits, also when it is not sure. -/
theorem slope_one {s t n d : ℤ} (f : Vox.slope_fits n d) (g : Vox.slope_is s n d) (h : Vox.slope_is t n d) : s = t := by
  have a := slope_right f g; have b := slope_right f h
  have x : (t : ℝ) < s + 2 := by linarith [a.2.1, b.1]
  have y : (s : ℝ) < t + 2 := by linarith [a.1, b.2.1]
  have x' : t < s + 2 := by exact_mod_cast x
  have y' : s < t + 2 := by exact_mod_cast y
  obtain ⟨g0, g1, g2, g3⟩ := g; obtain ⟨h0, h1, h2, h3⟩ := h
  rcases (by omega : t = s + 1 ∨ t = s ∨ t = s - 1) with q | q | q
  · subst q; rw [add_sub_cancel_right] at h2; rcases h2 with h2 | h2
    · omega
    · rcases g3 with g3 | g3
      · omega
      · exact absurd h2 g3
  · exact q.symm
  · subst q; rcases g2 with g2 | g2
    · omega
    · rcases h3 with h3 | h3
      · omega
      · exact absurd g2 h3
/-- When it is sure no other whole number is right. -/
theorem slope_only {s m n d : ℤ} (a : (s : ℝ) - 1 / 2 ≤ slope n d ∧ slope n d < s + 1 / 2) (b : (m : ℝ) - 1 / 2 ≤ slope n d ∧ slope n d < m + 1 / 2) : m = s := by
  have h1 : (m : ℝ) < s + 1 := by linarith [b.1, a.2]
  have h2 : (s : ℝ) < m + 1 := by linarith [a.1, b.2]
  have h1' : m < s + 1 := by exact_mod_cast h1
  have h2' : s < m + 1 := by exact_mod_cast h2
  omega
/-- `n / d` of slope_laws.ml is the sum of the squares of the two gradients: `a` of `e` to the east and `g` of `f` to the south. -/
theorem two_gradients {a e g f : ℤ} (he : 0 < e) (hf : 0 < f) :
    (((a * f) * (a * f) + (g * e) * (g * e) : ℤ) : ℝ) / (((e * f) * (e * f) : ℤ) : ℝ) = (a / e : ℝ) ^ 2 + (g / f : ℝ) ^ 2 := by
  have : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have : (f : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  push_cast; field_simp

/-! ## The classes of a given risk -/

/-- The limits of class `c`, with the roots as section 7 of the rule has them. The two comparisons of whole numbers are those of `Scale` in
classes_laws.ml. -/
theorem class_limits {v V n c : ℕ} (hV : 0 < V) (hv : v ≤ V) (hc : 1 ≤ c) (hn : c ≤ n) :
    ((2 * V - v : ℤ) ^ n ≤ 2 ^ (n + 1 - c) * (V : ℤ) ^ n ↔ (3 : ℝ) - 2 ^ (((n : ℝ) + 1 - c) / n) ≤ 1 + v / V) ∧
    (2 ^ (n - c) * (V : ℤ) ^ n < (2 * V - v : ℤ) ^ n ↔ 1 + (v : ℝ) / V < 3 - 2 ^ (((n : ℝ) - c) / n)) := by
  have hV' : (0 : ℝ) < V := by exact_mod_cast hV
  have hv' : (v : ℝ) ≤ V := by exact_mod_cast hv
  have hn0 : n ≠ 0 := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  set x : ℝ := (2 * V - v) / V with hx
  have x0 : 0 ≤ x := div_nonneg (by linarith) hV'.le
  have xe : 1 + (v : ℝ) / V = 3 - x := by rw [hx]; field_simp; ring
  have pw (m : ℕ) : ((2 : ℝ) ^ ((m : ℝ) / n)) ^ n = 2 ^ m := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), div_mul_cancel₀ _ hn'.ne', rpow_natCast]
  have key (m : ℕ) : ((2 * V - v : ℤ) ^ n ≤ 2 ^ m * (V : ℤ) ^ n) ↔ x ≤ 2 ^ ((m : ℝ) / n) := by
    have e : (((2 * V - v : ℤ) ^ n : ℤ) : ℝ) = x ^ n * V ^ n := by rw [hx, div_pow, div_mul_cancel₀ _ (by positivity)]; push_cast; ring
    rw [← Int.cast_le (R := ℝ), e]; push_cast
    rw [mul_le_mul_iff_left₀ (by positivity), ← pw m, pow_le_pow_iff_left₀ x0 (by positivity) hn0]
  constructor
  · rw [key, xe, show (((n + 1 - c : ℕ) : ℝ)) = (n : ℝ) + 1 - c by rw [Nat.cast_sub (by omega)]; push_cast; ring]
    constructor <;> intro h <;> linarith
  · rw [← not_le, key, xe, show (((n - c : ℕ) : ℝ)) = (n : ℝ) - c by rw [Nat.cast_sub hn], not_le]
    constructor <;> intro h <;> linarith
end Forest

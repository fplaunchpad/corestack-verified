import Mathlib.Analysis.Complex.Exponential
import Envspec.Curve

/-! # The runoff equations as their sources print them

Real numbers, with the real exponential. Depths are in millimetres unless a name says
inches. For each equation: where it is printed, and whether the print was seen.

CoRE Stack cites Mishra, Jain, Pandey and Singh 2005, Hydrological Processes 19,
2701-2718, model 2 of table I. This is `runoff` with `abstraction`, and the usual
handbook procedure for the rain of the days before. The paper gives no limits for that
rain and no formulas for dry and wet ground. -/

namespace Equations.Paper

/-- Mishra et al. 2005, eq. 3 with the factor 0.2 of model 2. Seen.
    National Engineering Handbook part 650 (2021), chapter 2, eq. 2-2. Seen.
    Also Baltas et al. 2007 (HESS 11, 1825-1829), eq. 2. Seen. -/
noncomputable def abstraction (S : ℝ) : ℝ := 0.2 * S

/-- Mishra et al. 2005, eq. 4, for P ≥ 0.2 S. Seen.
    The same chapter, eqs. 2-1a and 2-1b. Seen. Also Baltas et al. 2007, eq. 1. Seen. -/
noncomputable def runoff (P Ia S : ℝ) : ℝ := if P ≤ Ia then 0 else (P - Ia)^2 / ((P - Ia) + S)

/-- The same chapter, eq. 2-4, with the retention in inches. Seen. -/
noncomputable def curveNumber (inches : ℝ) : ℝ := 1000 / (10 + inches)

/-- The retention in millimetres with a given curve number: eq. 2-4 solved for S.
    Mishra et al. 2005, eq. 5, print it as 25400 / CN - 254 (`retention_eq`). Seen. -/
noncomputable def retention (CN : ℝ) : ℝ := 25.4 * (1000 / CN - 10)

theorem retention_eq (CN : ℝ) : retention CN = 25400 / CN - 254 := by unfold retention; ring

theorem curveNumber_retention (CN : ℝ) (h : 0 < CN) : curveNumber (retention CN / 25.4) = CN := by
  unfold curveNumber retention; field_simp; ring

/-- Curve numbers for dry and wet ground. Chow, Maidment and Mays 1988, section 5.5.
    Print not seen. -/
noncomputable def dry (CN : ℝ) : ℝ := 4.2 * CN / (10 - 0.058 * CN)
noncomputable def wet (CN : ℝ) : ℝ := 23 * CN / (10 + 0.13 * CN)

/-- The slope correction of Sharpley and Williams 1990 (EPIC). Slope is rise over run.
    The form of `sloped` was seen in the SWAT+ manual. Print of `wetForSlope` not seen. -/
noncomputable def wetForSlope (CN : ℝ) : ℝ := CN * Real.exp (0.00673 * (100 - CN))
noncomputable def sloped (CN slope : ℝ) : ℝ :=
  (wetForSlope CN - CN) / 3 * (1 - 2 * Real.exp (-13.86 * slope)) + CN

/-- The curve number for the rain of the five days before. The limits are those in the
    code of CoRE Stack. Print not seen. -/
noncomputable def antecedent (P5 CN : ℝ) : ℝ :=
  if P5 ≤ 35 then dry CN else if P5 ≤ 52.5 then CN else wet CN

/-- Runoff of a day, from its rain and that of the five days before. -/
noncomputable def day (k : Envspec.Curve.Cover) (g : Envspec.Curve.Soil) (slope P P5 : ℝ) : ℝ :=
  let S := retention (antecedent P5 (sloped (Envspec.Curve.number k g : ℚ) slope))
  runoff P (abstraction S) S

/-- The daily series. A day has runoff if it and the five days before have rain figures. -/
noncomputable def daily (rain : ℤ → Option ℝ) (k : Envspec.Curve.Cover) (g : Envspec.Curve.Soil)
    (slope : ℝ) (d : ℤ) : Option ℝ := do
  let P ← rain d
  let P5 := (← rain (d-5)) + (← rain (d-4)) + (← rain (d-3)) + (← rain (d-2)) + (← rain (d-1))
  return day k g slope P P5

end Equations.Paper

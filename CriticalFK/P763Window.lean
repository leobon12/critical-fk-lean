import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! P763: the window `1 ≤ l² s ≤ e` has mass `1/2` for `dl/l`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P763

theorem window_eq {s : ℝ} (hs : 0 < s) :
    Ioi (0 : ℝ) ∩ {l | l ^ 2 * s ∈ Icc 1 (Real.exp 1)} = Icc (Real.sqrt (1 / s)) (Real.sqrt (Real.exp 1 / s)) := by
  ext l
  simp only [mem_inter_iff, mem_Ioi, mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨hl, h1, h2⟩
    exact ⟨Real.sqrt_le_iff.2 ⟨hl.le, (div_le_iff₀ hs).2 h1⟩, Real.le_sqrt_of_sq_le ((le_div_iff₀ hs).2 h2)⟩
  · rintro ⟨h1, h2⟩
    have h0 : 0 < l := (Real.sqrt_pos.2 (by positivity)).trans_le h1
    exact ⟨h0, (div_le_iff₀ hs).1 (Real.sqrt_le_iff.1 h1).2,
      (le_div_iff₀ hs).1 ((Real.le_sqrt h0.le (by positivity)).1 h2)⟩

theorem window_mass {s : ℝ} (hs : 0 < s) :
    ∫⁻ l in Ioi (0 : ℝ) ∩ {l | l ^ 2 * s ∈ Icc 1 (Real.exp 1)}, ENNReal.ofReal l⁻¹ = ENNReal.ofReal (1 / 2) := by
  have ha : 0 < Real.sqrt (1 / s) := Real.sqrt_pos.2 (by positivity)
  have hb : 0 < Real.sqrt (Real.exp 1 / s) := Real.sqrt_pos.2 (by positivity)
  have hab : Real.sqrt (1 / s) ≤ Real.sqrt (Real.exp 1 / s) :=
    Real.sqrt_le_sqrt (by gcongr; exact Real.one_le_exp zero_le_one)
  have hi : IntegrableOn (fun l : ℝ => l⁻¹) (Icc (Real.sqrt (1 / s)) (Real.sqrt (Real.exp 1 / s))) :=
    ContinuousOn.integrableOn_Icc fun x hx => (continuousAt_inv₀ (ha.trans_le hx.1).ne').continuousWithinAt
  rw [window_eq hs, ← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => inv_nonneg.2 (ha.trans_le hx.1).le)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha hb,
    ← Real.sqrt_div' _ (by positivity), Real.log_sqrt (by positivity)]
  congr 2
  rw [show Real.exp 1 / s / (1 / s) = Real.exp 1 by field_simp, Real.log_exp]

end CriticalFK.P763

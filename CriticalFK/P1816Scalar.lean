import CriticalFK.P1816Defs
import CriticalFK.S48DefsFan

/-! P1816: the change of variables from the common length to the height. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1816

def lengthDens (s : ℝ) : ℝ≥0∞ := if 0 < s then ENNReal.ofReal (Real.exp (-s - 1 / s)) else 0

/-- The normalization of `mixedLength`. -/
def lengthMass : ℝ≥0∞ := ((volume.withDensity lengthDens) univ)⁻¹

theorem lengthDens_measurable : Measurable lengthDens := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem mixed_lintegral {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ u, φ u ∂S48.mixedLength =
    lengthMass * ∫⁻ u in Ioi 0, ENNReal.ofReal (Real.exp (-u - 1 / u)) * φ u := by
  change ∫⁻ u, φ u ∂(lengthMass • volume.withDensity lengthDens) = _
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ lengthDens_measurable hφ, ← lintegral_indicator measurableSet_Ioi]
  refine congrArg (lengthMass * ·) (lintegral_congr fun u => ?_)
  by_cases hu : 0 < u
  · simp [lengthDens, hu, indicator]
  · simp [lengthDens, hu, indicator]

theorem height_change {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ≥0∞) : ∫⁻ u in Ioi 0, g u =
    ∫⁻ h : ℝ, ENNReal.ofReal (Real.exp h * s) * g (Real.exp h * s) := by
  have hd : ∀ h ∈ (univ : Set ℝ), HasDerivWithinAt (fun h => Real.exp h * s) (Real.exp h * s) univ h :=
    fun h _ => ((Real.hasDerivAt_exp h).mul_const s).hasDerivWithinAt
  have hi : InjOn (fun h => Real.exp h * s) univ := fun a _ b _ e => Real.exp_injective (mul_right_cancel₀ hs.ne' e)
  have e : (fun h => Real.exp h * s) '' univ = Ioi 0 := by
    ext u
    constructor
    · rintro ⟨h, -, rfl⟩; exact mul_pos (Real.exp_pos _) hs
    · intro hu
      exact ⟨Real.log (u / s), mem_univ _, by
        change Real.exp (Real.log (u / s)) * s = u
        rw [Real.exp_log (div_pos hu hs), div_mul_cancel₀ _ hs.ne']⟩
  rw [← e, lintegral_image_eq_lintegral_abs_deriv_mul .univ hd hi, Measure.restrict_univ]
  exact lintegral_congr fun h => by rw [abs_of_pos (mul_pos (Real.exp_pos h) hs)]

/-- **From length to height**: s^4 exp(-u-1/u) du = exp(-4h) w(e^h s) dh for u = e^h s. -/
theorem height_law {s k : ℝ} (hs : 0 < s) (hk : 0 ≤ k) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ENNReal.ofReal (k * s ^ 4) * ∫⁻ u, φ (Real.log u - Real.log s) ∂S48.mixedLength =
      lengthMass * ENNReal.ofReal k * ∫⁻ h : ℝ, ENNReal.ofReal (Real.exp (-4 * h)) * ENNReal.ofReal (shape.weight (Real.exp h * s)) * φ h := by
  rw [mixed_lintegral (φ := fun u => φ (Real.log u - Real.log s)) (hφ.comp (Real.measurable_log.sub_const _)), height_change hs]
  have e : ∀ h : ℝ, ENNReal.ofReal (k * s ^ 4) * (ENNReal.ofReal (Real.exp h * s) *
      (ENNReal.ofReal (Real.exp (-(Real.exp h * s) - 1 / (Real.exp h * s))) * φ (Real.log (Real.exp h * s) - Real.log s))) =
      ENNReal.ofReal k * (ENNReal.ofReal (Real.exp (-4 * h)) * ENNReal.ofReal (shape.weight (Real.exp h * s)) * φ h) := fun h => by
    have hu : 0 < Real.exp h * s := mul_pos (Real.exp_pos h) hs
    have e1 : Real.log (Real.exp h * s) - Real.log s = h := by
      rw [Real.log_mul (Real.exp_pos h).ne' hs.ne', Real.log_exp]; ring
    have e2 : Real.exp (-4 * h) * (Real.exp h * s) ^ (5 : ℝ) = s ^ 4 * (Real.exp h * s) := by
      have : (Real.exp h * s) ^ (5 : ℝ) = (Real.exp h * s) ^ (5 : ℕ) := by exact_mod_cast Real.rpow_natCast (Real.exp h * s) 5
      rw [this]
      have h4 : Real.exp (-4 * h) * Real.exp h ^ 4 = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      calc _ = (Real.exp (-4 * h) * Real.exp h ^ 4) * (s ^ 4 * (Real.exp h * s)) := by ring
        _ = _ := by rw [h4, one_mul]
    rw [e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
    congr 1
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have e3 : shape.weight (Real.exp h * s) = (Real.exp h * s) ^ (5 : ℝ) * Real.exp (-(Real.exp h * s) - 1 / (Real.exp h * s)) := by
      simp [P1758.Shape.weight, shape]
    rw [e3]
    calc _ = k * (s ^ 4 * (Real.exp h * s)) * Real.exp (-(Real.exp h * s) - 1 / (Real.exp h * s)) := by ring
      _ = _ := by rw [← e2]; ring
  have m1 : Measurable fun h : ℝ => ENNReal.ofReal (Real.exp (-4 * h)) * ENNReal.ofReal (shape.weight (Real.exp h * s)) * φ h := by
    have := (P1758.weight_measurable shape).comp ((Real.measurable_exp).mul_const s)
    exact ((by fun_prop : Measurable fun h : ℝ => ENNReal.ofReal (Real.exp (-4 * h))).mul this.ennreal_ofReal).mul hφ
  have m2 : Measurable fun h : ℝ => ENNReal.ofReal (Real.exp h * s) *
      (ENNReal.ofReal (Real.exp (-(Real.exp h * s) - 1 / (Real.exp h * s))) * φ (Real.log (Real.exp h * s) - Real.log s)) := by
    have : Measurable fun h : ℝ => φ (Real.log (Real.exp h * s) - Real.log s) := hφ.comp (by fun_prop)
    fun_prop
  rw [mul_left_comm, mul_assoc lengthMass, ← lintegral_const_mul _ m2, ← lintegral_const_mul _ m1]
  exact congrArg (lengthMass * ·) (lintegral_congr e)

end CriticalFK.P1816
#print axioms CriticalFK.P1816.height_law

import CriticalFK.F04PathDefinitions
import CriticalFK.F04CompactTests

/-! # Zero-extended powers and smooth interior cutoffs. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Localization

def killedPower (k : ℕ) (z : ℝ × ℝ) : ℝ :=
  if z ∈ positiveQuadrant then ((z.1 + z.2) ^ k)⁻¹ else 0

lemma killedPower_two : killedPower 2 = cornerH := by
  funext z
  simp [killedPower, cornerH, one_div]

lemma isOpen_positiveQuadrant : IsOpen positiveQuadrant :=
  (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)

lemma killedPower_nonneg (k : ℕ) (z : ℝ × ℝ) : 0 ≤ killedPower k z := by
  unfold killedPower
  split_ifs with hz
  · exact inv_nonneg.mpr (pow_nonneg (add_nonneg hz.1.le hz.2.le) _)
  · exact le_rfl

lemma killedPower_contDiffAt (k : ℕ) {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) :
    ContDiffAt ℝ 2 (killedPower k) z := by
  have hS : z.1 + z.2 ≠ 0 := (add_pos hz.1 hz.2).ne'
  have h : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => ((q.1 + q.2) ^ k)⁻¹) z := by
    fun_prop (disch := exact pow_ne_zero _ hS)
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_positiveQuadrant.eventually_mem hz] with q hq
  simp only [killedPower, if_pos hq]

lemma cutoff_power_contDiff {φ : (ℝ × ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hS : tsupport φ ⊆ positiveQuadrant) (k : ℕ) :
    ContDiff ℝ 2 (fun z => φ z * killedPower k z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ positiveQuadrant
  · exact hφ.contDiffAt.mul (killedPower_contDiffAt k hz)
  · have he : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hz (hS h))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [he] with q hq
    simp only [Pi.zero_apply] at hq ⊢
    rw [hq, zero_mul]

lemma cutoff_power_compact {φ : (ℝ × ℝ) → ℝ} (hφ : HasCompactSupport φ) (k : ℕ) :
    HasCompactSupport (fun z => φ z * killedPower k z) := hφ.mul_right

lemma cutoff_power_le {φ : (ℝ × ℝ) → ℝ} (hφ : ∀ z, φ z ∈ Icc 0 1) (k : ℕ) (z : ℝ × ℝ) :
    0 ≤ φ z * killedPower k z ∧ φ z * killedPower k z ≤ killedPower k z :=
  ⟨mul_nonneg (hφ z).1 (killedPower_nonneg k z),
    mul_le_of_le_one_left (killedPower_nonneg k z) (hφ z).2⟩

lemma killedPower_bound (k : ℕ) {a : ℝ} (ha : 0 < a) {z : ℝ × ℝ}
    (hz : a ≤ z.1 ∨ a ≤ z.2) : killedPower k z ≤ (a ^ k)⁻¹ := by
  by_cases hp : z ∈ positiveQuadrant
  · have hsum : a ≤ z.1 + z.2 := by rcases hz with hx | hy <;> linarith [hp.1, hp.2]
    rw [killedPower, if_pos hp]
    simpa only [one_div] using
      one_div_le_one_div_of_le (pow_pos ha k) (pow_le_pow_left₀ ha.le hsum k)
  · simp only [killedPower, if_neg hp]
    positivity

#print axioms cutoff_power_contDiff
#print axioms killedPower_bound

end CriticalFK.F04.Localization

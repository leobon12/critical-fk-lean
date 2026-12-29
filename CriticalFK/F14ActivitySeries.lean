import CriticalFK.F14Activity
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

namespace CriticalFK.F14
open Filter Set
open scoped ENNReal Topology

noncomputable def codeCoeff (p : ℕ) (d : DiskCode) : ℝ≥0∞ :=
  if d.perimeter = p then normalizedCodeWeight d else 0

noncomputable def activitySeries (p : ℕ) (t : ℝ) : ℝ :=
  ∑' d, (codeCoeff p d).toReal * t ^ d.nodes

noncomputable def activityDerivative (p : ℕ) (t : ℝ) : ℝ :=
  ∑' d, (codeCoeff p d).toReal * (d.nodes : ℝ) * t ^ (d.nodes - 1)

theorem codeCoeff_pointed_sum (p : ℕ) :
    (∑' d, codeCoeff p d * (d.nodes + 1 : ℕ)) =
      ENNReal.ofReal criticalC⁻¹ ^ p * pointedPartition p := by
  rw [pointedPartition, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro d
  by_cases h : d.perimeter = p
  · simp only [codeCoeff, h, ite_true, perimeterWeight, normalizedCodeWeight_eq]
    ring
  · simp [codeCoeff, perimeterWeight, h]

theorem codeCoeff_pointed_finite (p : ℕ) :
    (∑' d, codeCoeff p d * (d.nodes + 1 : ℕ)) ≠ ⊤ := by
  rw [codeCoeff_pointed_sum]
  exact ENNReal.mul_ne_top (by finiteness)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (pointedPartition_bound p))

theorem codeCoeff_pointed_summable (p : ℕ) :
    Summable (fun d => (codeCoeff p d).toReal * (d.nodes + 1 : ℕ)) := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.summable_toReal (codeCoeff_pointed_finite p)

theorem codeCoeff_sum (p : ℕ) : (∑' d, codeCoeff p d) = normalizedPartition p :=
  (normalizedPartition_as_codes p).symm

theorem codeCoeff_finite (p : ℕ) (d : DiskCode) : codeCoeff p d ≠ ⊤ := by
  have h : (∑' d, codeCoeff p d) ≠ ⊤ := by rw [codeCoeff_sum, normalizedPartition]; finiteness
  exact ne_top_of_le_ne_top h (ENNReal.le_tsum d)

theorem codeCoeff_summable (p : ℕ) : Summable (fun d => (codeCoeff p d).toReal) := by
  apply ENNReal.summable_toReal
  rw [codeCoeff_sum, normalizedPartition]
  finiteness

theorem activitySeries_eq {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    activitySeries p t = activityReal t p := by
  unfold activitySeries activityReal activityCoeff codeAggregate
  have he (d : DiskCode) : (if d.perimeter = p then codeActivity (ENNReal.ofReal t) d else 0) =
      codeCoeff p d * ENNReal.ofReal t ^ d.nodes := by
    by_cases h : d.perimeter = p <;> simp [h, codeCoeff, codeActivity, mul_comm]
  simp_rw [he]
  rw [ENNReal.tsum_toReal_eq (fun d => ENNReal.mul_ne_top (codeCoeff_finite p d) (by finiteness))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht]

theorem activityDerivative_bound (p : ℕ) (d : DiskCode) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖(codeCoeff p d).toReal * (d.nodes : ℝ) * t ^ (d.nodes - 1)‖ ≤
      (codeCoeff p d).toReal * (d.nodes + 1 : ℕ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
    (pow_nonneg ht.1 _))]
  calc
    _ ≤ (codeCoeff p d).toReal * (d.nodes : ℝ) :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.1 ht.2)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ d.nodes) ENNReal.toReal_nonneg

theorem activitySeries_hasDerivAt (p : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (activitySeries p) (activityDerivative p t) t := by
  apply hasDerivAt_tsum_of_isPreconnected (codeCoeff_pointed_summable p)
    isOpen_Ioo (convex_Ioo (0 : ℝ) 1).isPreconnected
    (fun d y _ => by
      simpa only [← mul_assoc] using
        (hasDerivAt_pow d.nodes y).const_mul (codeCoeff p d).toReal)
    (fun d y hy => activityDerivative_bound p d ⟨hy.1.le, hy.2.le⟩)
    ht
  · exact (codeCoeff_summable p).of_nonneg_of_le (fun d => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg ht.1.le _))
      (fun d => mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ ht.1.le ht.2.le))
  · exact ht

theorem activityDerivative_tendsto (p : ℕ) {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 1)) (hb : ∀ᶠ i in l, t i ∈ Icc 0 1) :
    Tendsto (fun i => activityDerivative p (t i)) l
      (𝓝 (∑' d, (codeCoeff p d).toReal * (d.nodes : ℝ))) := by
  apply tendsto_tsum_of_dominated_convergence (codeCoeff_pointed_summable p)
  · intro d
    simpa using tendsto_const_nhds.mul (ht.pow (d.nodes - 1))
  · filter_upwards [hb] with i hi
    exact fun d => activityDerivative_bound p d hi

theorem activitySeries_tendsto (p : ℕ) {α : Type*} {l : Filter α} {t : α → ℝ}
    (ht : Tendsto t l (𝓝 1)) (hb : ∀ᶠ i in l, t i ∈ Icc 0 1) :
    Tendsto (fun i => activitySeries p (t i)) l (𝓝 (criticalF p)) := by
  have hs : (∑' d, (codeCoeff p d).toReal) = criticalF p := by
    rw [← ENNReal.tsum_toReal_eq (codeCoeff_finite p), codeCoeff_sum, normalizedPartition,
      ENNReal.toReal_ofReal (criticalF_pos partition_finite p).le]
  rw [← hs]
  apply tendsto_tsum_of_dominated_convergence (codeCoeff_summable p)
  · intro d
    simpa using tendsto_const_nhds.mul (ht.pow d.nodes)
  · filter_upwards [hb] with i hi d
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hi.1 _))]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hi.1 hi.2)

theorem codeCoeff_nodes_summable (p : ℕ) :
    Summable (fun d => (codeCoeff p d).toReal * (d.nodes : ℝ)) :=
  (codeCoeff_pointed_summable p).of_nonneg_of_le (fun d => by positivity)
    (fun d => mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ d.nodes) ENNReal.toReal_nonneg)

theorem codeCoeff_pointed_toReal (p : ℕ) :
    (∑' d, codeCoeff p d * (d.nodes + 1 : ℕ)).toReal =
      criticalF p + ∑' d, (codeCoeff p d).toReal * (d.nodes : ℝ) := by
  rw [ENNReal.tsum_toReal_eq (fun d => ENNReal.mul_ne_top (codeCoeff_finite p d) (by finiteness))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  rw [(codeCoeff_nodes_summable p).tsum_add (codeCoeff_summable p), add_comm,
    ← ENNReal.tsum_toReal_eq (codeCoeff_finite p), codeCoeff_sum, normalizedPartition,
    ENNReal.toReal_ofReal (criticalF_pos partition_finite p).le]

end CriticalFK.F14

import CriticalFK.P541Mobius
import CriticalFK.P350Budget
import CriticalFK.P30Rect

/-! P541: density budgets of charts which converge to a Möbius map (pp. 147--148, read backwards: the budgets
follow from the convergence). The constant of a ring depends on the ratio only, since Möbius maps keep the extremal length. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541
open CriticalFK.S15 CriticalFK.P30

section
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- A positive lower bound of the extremal length gives a normalized density. -/
theorem budget_of_le {Γ : Set (Curve ST2.Sphere)} {c : ℝ≥0∞} (hc : 0 < c) (hc' : c ≠ ∞)
    (h : c ≤ extremalLength roundArea Γ) : S16.ELBudget Γ 1 (2 / c) := by
  have h2 : c / 2 < extremalLength roundArea Γ := (ENNReal.half_lt_self hc.ne' hc').trans_le h
  rw [extremalLength] at h2
  obtain ⟨ρ, h2⟩ := lt_iSup_iff.1 h2
  obtain ⟨hρ, h2⟩ := lt_iSup_iff.1 h2
  set m := ⨅ γ ∈ Γ, lineIntegral ρ γ
  set E := S15.energy roundArea ρ
  have hE0 : E ≠ 0 := hρ.2.1.ne'
  have hEt : E ≠ ∞ := hρ.2.2.ne
  have h3 : c / 2 * E ≤ m ^ 2 := by
    have := (ENNReal.lt_div_iff_mul_lt (Or.inl hE0) (Or.inl hEt)).1 h2
    exact this.le
  have ht : c / 2 * E ≠ ∞ := ENNReal.mul_ne_top (ENNReal.div_ne_top hc' (by norm_num)) hEt
  have ht0 : c / 2 * E ≠ 0 := mul_ne_zero (ENNReal.div_pos hc.ne' (by norm_num)).ne' hE0
  obtain ⟨k, hk0, hkt, hkm, hk⟩ : ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ∞ ∧ k ≤ m ∧ c / 2 * E ≤ k ^ 2 := by
    by_cases hm : m = ∞
    · refine ⟨c / 2 * E + 1, by simp, ENNReal.add_ne_top.2 ⟨ht, by simp⟩, by rw [hm]; exact le_top, ?_⟩
      rw [sq]
      calc c / 2 * E ≤ c / 2 * E + 1 := le_self_add
        _ = 1 * (c / 2 * E + 1) := (one_mul _).symm
        _ ≤ _ := by gcongr; exact le_add_self
    · refine ⟨m, fun h0 => ht0 ?_, hm, le_rfl, h3⟩
      rw [h0] at h3; simpa using h3
  have hen : S15.energy roundArea (fun x => k⁻¹ * ρ x) = (k ^ 2)⁻¹ * E := by
    simp only [S15.energy, mul_pow]
    rw [lintegral_const_mul _ (hρ.1.pow_const 2), ENNReal.inv_pow]; rfl
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  have hk3 : k ^ 2 ≠ ∞ := ENNReal.pow_ne_top hkt
  refine ⟨fun x => k⁻¹ * ρ x, ⟨hρ.1.const_mul _, ?_, ?_⟩, ?_, fun γ hγ => ?_⟩
  · rw [hen]; exact pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.inv_ne_zero.2 hk3) hE0)
  · rw [hen]; exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hk2)) hρ.2.2
  · rw [hen, mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff hk2 hk3]
    calc E = 2 / c * (c / 2 * E) := by
          have e : 2 / c * (c / 2) = 1 := by
            rw [← ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))]
            exact ENNReal.inv_mul_cancel (ENNReal.div_pos hc.ne' (by norm_num)).ne' (ENNReal.div_ne_top hc' (by norm_num))
          rw [← mul_assoc, e, one_mul]
      _ ≤ _ := by gcongr
  · have e : lineIntegral (fun x => k⁻¹ * ρ x) γ = k⁻¹ * lineIntegral ρ γ :=
      lintegral_const_mul _ hρ.1
    rw [e]
    calc (1 : ℝ≥0∞) = k⁻¹ * k := (ENNReal.inv_mul_cancel hk0 hkt).symm
      _ ≤ _ := by gcongr; exact hkm.trans (iInf₂_le γ hγ)

end

/-- Curves in a disc which move at least d. -/
def runs (x : ℂ) (R d : ℝ) : Set (Curve ℂ) :=
  {γ | (∀ t, γ t ∈ Metric.closedBall x R) ∧ d ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)}

theorem le_EL_runs (x : ℂ) {R d : ℝ} (hR : 0 < R) (hd : 0 ≤ d) :
    ENNReal.ofReal (d ^ 2 / (Real.pi * R ^ 2)) ≤ extremalLength volume (runs x R d) := by
  have hpos : 0 < Real.pi * R ^ 2 := mul_pos Real.pi_pos (by positivity)
  rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_pow hd]
  refine P30.le_extremalLength_const Metric.isClosed_closedBall.measurableSet (fun γ hγ t _ _ => hγ.1 t)
    (fun γ hγ => ?_) (ENNReal.ofReal_pos.2 hpos).ne' ENNReal.ofReal_ne_top (le_of_eq ?_) exists_density_univ
  · rw [edist_dist, dist_comm]
    exact ENNReal.ofReal_le_ofReal hγ.2
  · rw [Complex.volume_closedBall, mul_comm Real.pi, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hR.le,
      ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

end CriticalFK.P541

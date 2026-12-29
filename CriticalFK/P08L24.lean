import CriticalFK.P08L24Tightness
import CriticalFK.P08L24Tails
import CriticalFK.P08L24Identification

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CriticalFK.P08

/-- The named near-critical convergence statement supplies the bootstrap input. -/
theorem local_tails_of_E2_1 (h1 : S01.E2_1) : F12.UniformLocalAreaTails :=
  local_tails_of_disk_tails (disk_tails_of_half_bound (disk_half_bound_of_E2_1 h1))

/-- Lemma 2.4 from the single earlier near-critical chaos statement. -/
theorem L2_4_of (h1 : CriticalFK.S01.E2_1) : CriticalFK.S01.L2_4 := by
  obtain ⟨s, γ₀, hs, hγ₀, C, hC, hm⟩ :=
    F12.uniform_positive_fractional_moment_of_tails (local_tails_of_E2_1 h1)
  have hsq : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg (2 : ℝ)]
  let γ₁ := max γ₀ ((Real.sqrt 2 + 2) / 2)
  have hγ₁ : γ₁ ∈ Ioo (Real.sqrt 2) 2 := by
    constructor
    · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    · exact max_lt hγ₀.2 (by linarith)
  have hbound : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    calc
      C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC.ne).symm
      _ ≤ ENNReal.ofReal (C.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨γ₁, hγ₁, s, hs, C.toReal + 1, by positivity, fun γ hγ => ?_⟩
  have hγ' : γ ∈ Ioo γ₀ 2 := ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩
  constructor
  · change (∫⁻ h : DiskField,
      S01.normalizedChaos γ h (Metric.ball 0 (1 / 2 : ℝ)) ^ s ∂diskLaw) ≤ _
    simp_rw [normalized_disk_eq]
    exact (hm γ hγ').1.trans hbound
  · intro k
    rw [cylinder_moment_eq]
    exact ((hm γ hγ').2 k).trans hbound

end CriticalFK.P08

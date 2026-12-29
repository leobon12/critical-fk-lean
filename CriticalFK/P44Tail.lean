import CriticalFK.P44TailSubcritical
import CriticalFK.P44TailCritical

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44
open S01

theorem drift_mem_unit {γ : ℝ} (hγ : γ ∈ Ioo (3 / 2 : ℝ) 2) : drift γ ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 < γ := by linarith [hγ.1]
  have he : drift γ * (2 * γ) = 4 - γ ^ 2 := by
    unfold drift
    field_simp
    ring
  have hden : 0 < 2 * γ := by positivity
  constructor
  · apply (mul_le_mul_iff_of_pos_right hden).mp
    rw [zero_mul, he]
    nlinarith [hγ.2]
  · apply (mul_le_mul_iff_of_pos_right hden).mp
    rw [one_mul, he]
    nlinarith [hγ.1]

/-- The only input needed for the uniform fractional tail bound is L2.4. -/
theorem U2_3_Tail_of (hL : S01.L2_4) : S01.U2_3_Tail := by
  obtain ⟨γ₀, hγ₀, s, hs, C, hC, H⟩ := hL
  have hp : 0 < γ₀ := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).trans hγ₀.1
  obtain ⟨D, hD, htail⟩ := subcritical_tail hp hs hC (fun γ hγ => (H γ hγ).2)
  refine ⟨max γ₀ (3 / 2), ⟨hγ₀.1.trans_le (le_max_left _ _),
    max_lt hγ₀.2 (by norm_num)⟩, s, hs, D, hD, ?_⟩
  intro K hK
  constructor
  · intro γ hγ
    have hγ' : γ ∈ Ioo γ₀ 2 := ⟨(le_max_left _ _).trans_lt hγ.1, hγ.2⟩
    exact ⟨htail γ hγ' (drift γ) (drift_mem_unit ⟨(le_max_right _ _).trans_lt hγ.1, hγ.2⟩) K hK,
      htail γ hγ' 0 ⟨le_rfl, zero_le_one⟩ K hK⟩
  · exact critical_tail_from_subcritical hγ₀.2 hs.1
      (fun γ hγ => htail γ hγ 0 ⟨le_rfl, zero_le_one⟩ K hK)

end CriticalFK.P44

import CriticalFK.P1298Plan
import CriticalFK.P33PrefixLaw
import CriticalFK.P393
import CriticalFK.P73Proofs

/-! `P1298.Gap2`: the endpoint law of at least δ·T_P raw steps has all atoms at most C/P².
The Fourier inversion with a majorant for every duration at least δ is
`P33.LogTail.joint_mass_le_all`; no convolution step and no large P is needed. -/
noncomputable section
open MeasureTheory
namespace CriticalFK.P1427

/-- The bound for every P > 1, with a positive constant. -/
theorem endpointLaw_le {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 < P →
    ∀ n : ℕ, δ * F05.peelingTime P ≤ n → ∀ z : ℤ × ℤ,
      S12.endpointLaw n {z} ≤ ENNReal.ofReal (C / P ^ 2) := by
  have h := P393.logTail_of P73.E3_3_of
  obtain ⟨C, hC, H⟩ := h.joint_mass_le_all hδ
  refine ⟨C, hC, fun P hP n hn z => ?_⟩
  have hd : δ ≤ P33.duration P n := (le_div_iff₀ (P33.peelingTime_pos hP)).2 hn
  have e : S12.endpointLaw n {z} = ENNReal.ofReal (P33.endMass P33.rawWeight n z) := by
    rw [P33.ofReal_endMass h]
    unfold S12.endpointLaw
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
    rfl
  rw [e]
  exact ENNReal.ofReal_le_ofReal (H P hP n hd z)

theorem Gap2_of : CriticalFK.P1298.Gap2 := fun _ hδ => by
  obtain ⟨C, _, H⟩ := endpointLaw_le hδ
  exact ⟨C, 0, fun P _ hP => H P hP⟩

end CriticalFK.P1427
